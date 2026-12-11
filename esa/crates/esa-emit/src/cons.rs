//! Runtime list cons (G11 Item 3) — split out of expr.rs (700-line file cap).
use crate::expr::VEnv;
use crate::nest_pair::{lens_array_ty, shape_lens_at, shape_of_ty, zero_array};
use crate::{Translator, Writer};
use esa_ast::{Code, Node, Refusal, RuntimeShape, Ty, Val};
use esa_ast::ty::join_types;

impl Translator {

    /// Runtime list cons (G11 Item 3): `[H1, .., Hk | Tail]` where
    /// the tail is not statically known. Allocate a zero-filled array
    /// of the wanted size (or heads + tail static size when there is
    /// no want), write the heads, then while-copy the tail elements
    /// in — the same array-index-assignment pattern the lists.rs
    /// map/filter driver uses. The result is a (array, length) pair
    /// whose length is `k + tail_len` at runtime. The wanted size
    /// always suffices: it is the trace's max observed size for this
    /// value, so the true runtime length never exceeds it.
    ///
    /// G36: list elements are admitted too (nested cons). A list
    /// element needs an array zero (`zero_array`, not `zero_lit`,
    /// which renders "0" for a List) and its array form on write
    /// (`elem_code`, not `as_str`, which panics on a Pair code).
    /// A struct/tuple element still has no array representation
    /// and refuses 4012 loudly, as before. A list/scalar mix
    /// among the heads and the tail refuses 4012 here (join_types
    /// would report the same mix as a 4011 type conflict, but the
    /// mixed cons itself is the capability gap). The nested result
    /// carries a threaded runtime shape (see `cons_nested_shape`);
    /// when the shape cannot be established exactly, no shape is
    /// recorded and the comparison refuses 4012 at its own site.
    /// G39: a fixed-length hetero element (every position Atom |
    /// I64) is admitted the same way: `zero_array` renders
    /// per-position zeros, heads write as arrays, and the result
    /// carries the type-derived shape (no lens array exists).
    pub(crate) fn lower_runtime_cons(
        &mut self,
        items: &[Node],
        tail_node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        want: Option<&Ty>,
    ) -> Result<Val, Refusal> {
        let tv = self.lower_expr(tail_node, env, w, atoms, None)?;
        let (tail_arr, tail_len) = match &tv.code {
            Code::Pair(a, l) => (a.clone(), l.clone()),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "cons onto non-list value".to_string(),
                ))
            }
        };
        let (tail_et, tail_n) = match &tv.ty {
            Ty::List(e, n) => ((**e).clone(), *n),
            _ => {
                return Err(Refusal::new(
                    "4012",
                    "cons onto non-list value".to_string(),
                ))
            }
        };
        let mut head: Vec<Val> = Vec::new();
        for x in items {
            head.push(self.lower_expr(x, env, w, atoms, None)?);
        }
        // G36: a list/scalar mix among the heads and the tail
        // refuses 4012 here (see the doc comment above).
        let tail_is_list = matches!(tail_et, Ty::List(..));
        if !head.is_empty() {
            let first_is_list = matches!(head[0].ty, Ty::List(..));
            if head.iter().any(|h| matches!(h.ty, Ty::List(..)) != first_is_list)
                || first_is_list != tail_is_list
            {
                return Err(Refusal::new(
                    "4012",
                    "runtime cons with mixed element types".to_string(),
                ));
            }
        }
        let mut et = Ty::Unknown;
        for h in &head {
            et = join_types(&et, &h.ty)?;
        }
        et = join_types(&et, &tail_et)?;
        // G36: the nested branch admits a List element type whose
        // inner type has an array representation (scalar, Bytes,
        // or a deeper List). Anything else keeps the old scalar
        // check and its 4012 wording.
        let nested = matches!(&et, Ty::List(inner, _)
            if matches!(&**inner, Ty::I64 | Ty::F64 | Ty::Bool | Ty::Atom | Ty::Bytes | Ty::List(..)));
        // G39: a fixed-length hetero element type whose every
        // position is an i64-width scalar (Atom | I64, the same
        // set listlit and sla_type render as a flat i64 array)
        // admits the same array treatment. Any other hetero
        // element (a list position, F64/Bool/Bytes position)
        // still refuses loudly below.
        let hetero = matches!(&et, Ty::HeteroList(tys)
            if tys.iter().all(|t| matches!(t, Ty::Atom | Ty::I64)));
        if !nested && !hetero && !matches!(et, Ty::I64 | Ty::F64 | Ty::Bool | Ty::Atom) {
            return Err(Refusal::new(
                "4012",
                "runtime cons with non-scalar element type".to_string(),
            ));
        }
        let h = head.len();
        let wsize: usize = match want {
            Some(Ty::List(_, wn)) => *wn,
            _ => h + tail_n,
        };
        if wsize < h {
            return Err(Refusal::new(
                "4012",
                "cons target smaller than head".to_string(),
            ));
        }
        let out = self.tmp();
        let zero = if nested || hetero {
            zero_array(&et)
        } else {
            self.zero_lit(&et)
        };
        w.w(&format!(
            "let {} = {};",
            out,
            crate::nest_pair::repeat_array(&zero, wsize)
        ));
        // G40 (item 2): a non-literal list head is moved by the
        // first cons that writes it whole, so a second cons reusing
        // the same head fails UseAfterMove at build-exe. Clone each
        // such head into a fresh temp array before the write loop;
        // this cons reads (and moves) the clone, the original is
        // never moved. The clone reads the original only through
        // indexed elements (a copy, like the tail loop below), so
        // the original stays usable. Literal heads are fresh values
        // on every write and scalar heads are Copy, so neither
        // needs a clone. The clone keeps the head's type, statik
        // and shape (same elements, same lengths).
        for hv in head.iter_mut() {
            if !matches!(hv.ty, Ty::List(..) | Ty::HeteroList(..)) {
                continue;
            }
            let (arr, len) = match &hv.code {
                Code::Pair(a, l) => (a.clone(), l.clone()),
                _ => continue,
            };
            if crate::coerce::strip_array_literal(&arr).is_some() {
                continue;
            }
            let head_copy = self.tmp();
            w.w(&format!(
                "let {} = {};",
                head_copy,
                zero_array(&hv.ty)
            ));
            let idx = self.tmp();
            w.w(&format!("let {} = 0;", idx));
            w.open(&format!("while {} < {}", idx, len));
            w.w(&format!(
                "{}[{}] = {}[{}];",
                head_copy, idx, arr, idx
            ));
            w.w(&format!("{} = {} + 1;", idx, idx));
            w.close_nosemi();
            let shape = hv.shape.clone();
            let mut nv = Val::new(
                Code::Pair(head_copy, len),
                hv.ty.clone(),
                hv.statik.clone(),
            );
            if let Some(s) = shape {
                nv = nv.with_shape(s);
            }
            *hv = nv;
        }
        for (i, hv) in head.iter().enumerate() {
            // G40 (item 1): the head coercion takes the Writer
            // fallback for non-literal lists (copy loop).
            let hv = self.coerce_w(hv, &et, w)?;
            let hc = crate::expr::elem_code(&hv)?;
            w.w(&format!("{}[{}] = {};", out, i, hc));
        }
        // G42 (B2): tail elements coerce to the joined element
        // type (an I64 tail under an F64 head is stored as f64; a
        // plain copy made build-exe reject the .sla with
        // TypeMismatch). Trial-run the coercion on a probe into a
        // scratch Writer before emitting the loop, so an
        // uncoercible tail refuses loudly with no partial loop.
        let tail_probe = Val::new(
            Code::Str(format!("{}[0]", tail_arr)),
            tail_et.clone(),
            None,
        );
        {
            let mut scratch = Writer::new();
            self.coerce_w(&tail_probe, &et, &mut scratch)?;
        }
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, tail_len));
        let tail_elem = Val::new(
            Code::Str(format!("{}[{}]", tail_arr, idx)),
            tail_et.clone(),
            None,
        );
        let tail_cv = self.coerce_w(&tail_elem, &et, w)?;
        let tail_code = crate::expr::elem_code(&tail_cv)?;
        w.w(&format!("{}[{} + {}] = {};", out, h, idx, tail_code));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        let len_code = if h == 0 {
            tail_len.clone()
        } else {
            format!("({} + {})", h, tail_len)
        };
        // G36: thread the runtime shape for the nested branch.
        // G39: a hetero-element cons result carries the
        // type-derived shape (fixed inner lengths live in the
        // type, no lens array exists) -- the same shape a hetero
        // mk return carries (see call.rs out_shape). Without it
        // the comparison refuses 4012 at its own site.
        let shape = if hetero {
            Some(crate::nest_pair::shape_of_ty(&Ty::List(
                Box::new(et.clone()),
                wsize,
            )))
        } else if nested {
            self.cons_nested_shape(&head, &tv, &tail_len, &et, wsize, w)
        } else {
            None
        };
        let mut v = Val::new(
            Code::Pair(out, len_code),
            Ty::List(Box::new(et), wsize),
            None,
        );
        if let Some(shape) = shape {
            v = v.with_shape(shape);
        }
        Ok(v)
    }

    /// G36: runtime shape of a nested-list runtime cons result,
    /// built like `literal_shape` but with the lens arrays
    /// constructed at runtime (the tail length is a runtime value,
    /// so a literal lens expression cannot hold the tail part).
    /// Returns `None` when the shape cannot be established
    /// exactly: the caller then records no shape and the
    /// comparison refuses 4012 unless the static arm derives it.
    /// The top-level lens array is a fresh temp (zero-filled to
    /// `wsize`, the heads' Pair len codes in front, the tail's
    /// level-1 lens array while-copied behind — never an alias of
    /// the tail's array, per the #33837 lesson). The representative
    /// element's lens is the nested array of every element's own
    /// lens array, built the same way; it is `None` when every
    /// element is a flat list, and a Some/None mix refuses the
    /// shape outright (the `literal_shape` `?` semantics).
    fn cons_nested_shape(
        &mut self,
        heads: &[Val],
        tail: &Val,
        tail_len: &str,
        et: &Ty,
        wsize: usize,
        w: &mut Writer,
    ) -> Option<RuntimeShape> {
        let result_ty = Ty::List(Box::new(et.clone()), wsize);
        let tail_n = match &tail.ty {
            Ty::List(_, n) => *n,
            _ => return None,
        };
        // Per-head data: Pair len codes, element shapes, types.
        let mut head_lens: Vec<String> = Vec::new();
        let mut head_elem_lens: Vec<Option<String>> = Vec::new();
        let mut head_tys: Vec<Ty> = Vec::new();
        let mut rep: Option<RuntimeShape> = None;
        for h in heads {
            let len = match &h.code {
                Code::Pair(_, l) => l.clone(),
                _ => return None,
            };
            head_lens.push(len);
            // A flat-list head carries no threaded shape (it has
            // no inner lengths); derive it from its type. A
            // nested-list head without a shape cannot be measured.
            let es = match h.shape.clone() {
                Some(s) => s,
                None => match &h.ty {
                    Ty::List(inner, _) if !matches!(&**inner, Ty::List(..)) => {
                        shape_of_ty(&h.ty)
                    }
                    _ => return None,
                },
            };
            if !matches!(es, RuntimeShape::List { .. }) {
                return None;
            }
            if rep.is_none() {
                rep = Some(es.clone());
            }
            head_elem_lens.push(match &es {
                RuntimeShape::List { lens, .. } => lens.clone(),
                RuntimeShape::Scalar => None,
            });
            head_tys.push(h.ty.clone());
        }
        // Tail data: its threaded shape and both lens levels.
        let tail_shape = tail.shape.clone()?;
        if !matches!(tail_shape, RuntimeShape::List { .. }) {
            return None;
        }
        let tail_lens1 = shape_lens_at(&tail_shape, 1)?;
        let tail_lens2 = shape_lens_at(&tail_shape, 2);
        // Representative element shape: the first head's shape,
        // else the tail's element shape (h == 0; `[|T]` is not
        // legal syntax, but stay total).
        let rep = match rep {
            Some(r) => r,
            None => match &tail_shape {
                RuntimeShape::List { elem, .. } => (**elem).clone(),
                _ => return None,
            },
        };
        let rep_elem = match rep {
            RuntimeShape::List { elem, .. } => elem,
            _ => return None,
        };
        // The representative's lens: all-None when every element
        // is a flat list; a Some/None mix refuses the shape.
        let all_elem_none =
            head_elem_lens.iter().all(|l| l.is_none()) && tail_lens2.is_none();
        let any_elem_none =
            head_elem_lens.iter().any(|l| l.is_none()) || tail_lens2.is_none();
        let rep_lens = if all_elem_none {
            None
        } else if any_elem_none {
            return None;
        } else {
            let rep_ty = lens_array_ty(&result_ty, 2)?;
            let slot_ty = match &rep_ty {
                Ty::List(s, _) => (**s).clone(),
                _ => return None,
            };
            let rep_tmp = self.tmp();
            w.w(&format!("let {} = {};", rep_tmp, zero_array(&rep_ty)));
            for (i, elem_lens) in head_elem_lens.iter().enumerate() {
                let src_ty = lens_array_ty(&head_tys[i], 1)?;
                let arg = self.rebuild_lens_array(
                    elem_lens.as_ref().unwrap(),
                    &src_ty,
                    &slot_ty,
                    w,
                );
                w.w(&format!("{}[{}] = {};", rep_tmp, i, arg));
            }
            // Tail part: rebuild the whole level-2 array to the
            // slot type once, then plain while-copy (no nested
            // loop inside the copy loop).
            let tail_lens2_ty = lens_array_ty(&tail.ty, 2)?;
            let tail_dst_ty = Ty::List(Box::new(slot_ty), tail_n);
            let tail_lens2_m =
                self.materialize(tail_lens2.as_ref().unwrap(), w);
            let tail_lens2_r =
                self.rebuild_lens_array(&tail_lens2_m, &tail_lens2_ty, &tail_dst_ty, w);
            let idx = self.tmp();
            w.w(&format!("let {} = 0;", idx));
            w.open(&format!("while {} < {}", idx, tail_len));
            w.w(&format!(
                "{}[{} + {}] = {}[{}];",
                rep_tmp, heads.len(), idx, tail_lens2_r, idx
            ));
            w.w(&format!("{} = {} + 1;", idx, idx));
            w.close_nosemi();
            Some(rep_tmp)
        };
        // Top-level lens array: fresh temp, heads' len codes in
        // front, the tail's level-1 lens array while-copied behind.
        let lens_ty = lens_array_ty(&result_ty, 1)?;
        let lens_tmp = self.tmp();
        w.w(&format!("let {} = {};", lens_tmp, zero_array(&lens_ty)));
        for (i, len_code) in head_lens.iter().enumerate() {
            w.w(&format!("{}[{}] = {};", lens_tmp, i, len_code));
        }
        let tail_lens1_m = self.materialize(&tail_lens1, w);
        let idx = self.tmp();
        w.w(&format!("let {} = 0;", idx));
        w.open(&format!("while {} < {}", idx, tail_len));
        w.w(&format!(
            "{}[{} + {}] = {}[{}];",
            lens_tmp, heads.len(), idx, tail_lens1_m, idx
        ));
        w.w(&format!("{} = {} + 1;", idx, idx));
        w.close_nosemi();
        Some(RuntimeShape::List {
            elem: Box::new(RuntimeShape::List {
                elem: rep_elem,
                lens: rep_lens,
            }),
            lens: Some(lens_tmp),
        })
    }

}
