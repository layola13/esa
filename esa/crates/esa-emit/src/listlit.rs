//! List-literal lowering (G38: split out of expr.rs -- 700-line file cap).
use crate::expr::{elem_code, py_str_value, VEnv};
use crate::{Translator, Writer};
use esa_ast::value::{type_of_value, Env};
use esa_ast::ty::join_types;
use esa_ast::{Code, Node, Refusal, Ty, Val, Value};

impl Translator {
    pub(crate) fn lower_list(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
        want: Option<&Ty>,
    ) -> Result<Val, Refusal> {
        let (items, tail) = match node {
            Node::List { items, tail } => (items, tail),
            _ => unreachable!(),
        };
        if let Some(tail_node) = tail {
            // G11 Item 3: a tail that is not statically evaluable is
            // built at runtime (allocate, write the heads, while-copy
            // the tail) instead of refusing 4012.
            let tv = match self.ev.ev(tail_node, &mut Env::new()) {
                Ok(tv) => tv,
                Err(_) => {
                    return self.lower_runtime_cons(items, tail_node, env, w, atoms, want);
                }
            };
            let mut head: Vec<Val> = Vec::new();
            for x in items {
                head.push(self.lower_expr(x, env, w, atoms, None)?);
            }
            let mut et = Ty::Unknown;
            for h in &head {
                et = join_types(&et, &h.ty)?;
            }
            let tail_ty = match &tv {
                Value::List(items) if !items.is_empty() => type_of_value(&tv)?,
                _ => Ty::I64,
            };
            et = join_types(&et, &tail_ty)?;
            // G19 (Item 6): a head element with a Pair code (a
            // nested list, a string, a static binary) renders as
            // its array literal; as_str() on it panicked.
            let mut parts: Vec<String> = Vec::new();
            for h in &head {
                parts.push(elem_code(h)?);
            }
            let n = head.len()
                + match &tv {
                    Value::List(tv_items) => {
                        for x in tv_items {
                            parts.push(py_str_value(x)?);
                        }
                        tv_items.len()
                    }
                    _ => {
                        return Err(Refusal::new(
                            "4012",
                            "cons onto non-list".to_string(),
                        ))
                    }
                };
            // D2 (G8): pad a list literal passed to a list parameter
            // up to the wanted size (build-exe requires the array
            // argument to be exactly the declared size). The length
            // stays the true length; the padded slots are dead.
            if let Some(Ty::List(wet, wn)) = want {
                if *wn > n {
                    let zero = match **wet {
                        Ty::F64 => "0.0",
                        Ty::Bool => "false",
                        _ => "0",
                    };
                    for _ in n..*wn {
                        parts.push(zero.to_string());
                    }
                }
            }
            let arr = format!("[{}]", parts.join(", "));
            return Ok(Val::new(
                Code::Pair(arr, n.to_string()),
                Ty::List(Box::new(et), n),
                None,
            ));
        }
        let mut elems: Vec<Val> = Vec::new();
        for x in items {
            elems.push(self.lower_expr(x, env, w, atoms, None)?);
        }
        let mut et = Ty::Unknown;
        // G38 (B1): a fixed-length heterogeneous list of i64-width
        // scalars keeps per-position types (HeteroList) instead of
        // failing the join with 4011.
        let mut hetero: Option<Vec<Ty>> = None;
        for e in &elems {
            match join_types(&et, &e.ty) {
                Ok(j) => et = j,
                Err(err) => {
                    let tys: Vec<Ty> =
                        elems.iter().map(|e| e.ty.clone()).collect();
                    if tys.iter().all(|t| matches!(t, Ty::Atom | Ty::I64)) {
                        hetero = Some(tys);
                        break;
                    }
                    return Err(err);
                }
            }
        }
        if let Some(tys) = hetero {
            // Per-position i64 codes (atoms are i64 codes, ints are
            // i64); the value is a flat i64 array, typed HeteroList.
            // No D2 padding: a hetero list has an exact length.
            let parts = self.list_elem_codes(&elems, &Ty::I64)?;
            let arr = format!("[{}]", parts.join(", "));
            let static_v = self.ev.ev(node, &mut Env::new()).ok();
            let mut v = Val::new(
                Code::Pair(arr, elems.len().to_string()),
                Ty::HeteroList(tys),
                static_v,
            );
            if let Some(shape) = crate::nest_pair::literal_shape(&elems, &Ty::I64) {
                v = v.with_shape(shape);
            }
            return Ok(v);
        }
        if et == Ty::Unknown {
            et = Ty::I64;
            if let Some(Ty::List(wet, _)) = want {
                et = (**wet).clone();
            }
        }
        // G19 (Item 6): Pair-coded elements render as their array
        // literal (see elem_code); as_str() on them panicked.
        // G29: elements are coerced to the joined type (see
        // coerce::list_elem_codes); [1, 2.5] joins to F64.
        let parts = self.list_elem_codes(&elems, &et)?;
        // G49 (A): an empty list literal must not emit `[]` -- the
        // sa type checker cannot infer an empty array literal's
        // element type. Emit the repeat form for the element type.
        let arr = if elems.is_empty() {
            match et {
                Ty::F64 => "[0.0; 0]".to_string(),
                Ty::Bytes => "[0u8; 0]".to_string(),
                Ty::Bool => "[false; 0]".to_string(),
                _ => "[0; 0]".to_string(),
            }
        } else {
            format!("[{}]", parts.join(", "))
        };
        // D2 (G8): pad a list literal passed to a list parameter up
        // to the wanted size (build-exe requires the array argument
        // to be exactly the declared size). The length string stays
        // the true length; the padded slots are dead.
        let arr = if let Some(Ty::List(wet, wn)) = want {
            if *wn > elems.len() {
                let zero = match **wet {
                    Ty::F64 => "0.0",
                    Ty::Bool => "false",
                    _ => "0",
                };
                let mut parts = parts.clone();
                for _ in elems.len()..*wn {
                    parts.push(zero.to_string());
                }
                format!("[{}]", parts.join(", "))
            } else {
                arr
            }
        } else {
            arr
        };
        let static_v = self.ev.ev(node, &mut Env::new()).ok();
        let mut v = Val::new(
            Code::Pair(arr, elems.len().to_string()),
            Ty::List(Box::new(et.clone()), elems.len()),
            static_v,
        );
        // G34: record the runtime shape (true inner lengths) when
        // it is exact; a missing shape leaves the comparison to the
        // static arm or a loud 4012 (see nest_pair::literal_shape).
        if let Some(shape) = crate::nest_pair::literal_shape(&elems, &et) {
            v = v.with_shape(shape);
        }
        Ok(v)
    }
}
