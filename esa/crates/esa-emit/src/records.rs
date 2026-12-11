//! G14 (C3): record tuples — construction lowers to a `Rec_<name>`
//! struct literal (fields f0 = tag, f1.. = fields in definition
//! order); field access goes through the existing element/2 struct
//! arm; patterns through the existing bind_pattern tuple arm.
//! The parser desugars record forms to tuples and element/2 calls
//! (see esa-parser), so this file only sees plain tuples.

use crate::expr::VEnv;
use crate::{Translator, Writer};
use esa_ast::{Code, Node, RecordDef, Refusal, Ty, Val, Value};

impl Translator {
    /// The record definition for a construction tuple, if `node`
    /// is one: first element an atom naming a known record, arity
    /// fields + 1. Anything else is not a record tuple (a plain
    /// tuple that happens to start with a record's name but has
    /// the wrong arity stays a plain tuple and is refused by the
    /// ordinary tuple arm).
    pub(crate) fn record_tuple_def(&self, node: &Node) -> Option<RecordDef> {
        if let Node::Tuple(items) = node {
            if let Some(Node::Atom(name)) = items.first() {
                if let Some(def) = self.module.get_record(name) {
                    if items.len() == def.fields.len() + 1 {
                        return Some(def.clone());
                    }
                }
            }
        }
        None
    }

    /// Lower a record construction tuple to a `Rec_<name>` struct
    /// literal, emitted directly (not via build_struct, which
    /// needs static tuples — field values here may be dynamic,
    /// e.g. element/2 results from an update). The struct is
    /// registered lazily; the first construction site fixes the
    /// field types, and a later site whose field type is
    /// incompatible (float vs int, bytes vs int) is refused 4012.
    /// I64/Atom/Bool fields are mutually compatible (all i64).
    pub(crate) fn lower_record_tuple(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<Val, Refusal> {
        let def = self.record_tuple_def(node).unwrap();
        let items = match node {
            Node::Tuple(items) => items,
            _ => unreachable!(),
        };
        let sname = format!("Rec_{}", def.name);
        let mut codes: Vec<String> = Vec::new();
        let mut tys: Vec<Ty> = Vec::new();
        let mut statiks: Vec<Option<Value>> = Vec::new();
        for fnode in items.iter().skip(1) {
            let (ty, code, statik) = self.lower_record_field(fnode, env, w, atoms)?;
            tys.push(ty);
            codes.push(code);
            statiks.push(statik);
        }
        // Field types from the lowered values; the tag field f0 is
        // the record name atom (stored as its global code).
        let tag = self.atom_code_global(&def.name);
        let mut fields: Vec<(String, Ty)> = vec![("f0".to_string(), Ty::Atom)];
        for (i, ty) in tys.iter().enumerate() {
            fields.push((format!("f{}", i + 1), ty.clone()));
        }
        if let Ok(existing) = self.struct_fields(&sname) {
            if existing.len() != fields.len() {
                return Err(Refusal::new(
                    "4012",
                    format!("record {} arity changed", def.name),
                ));
            }
            for (j, (_, et)) in existing.iter().enumerate() {
                let nt = &fields[j].1;
                if !Self::record_field_compat(et, nt) {
                    return Err(Refusal::new(
                        "4012",
                        format!(
                            "record {} field {} type differs between construction sites",
                            def.name, j
                        ),
                    ));
                }
            }
            // First site wins: the registered field types stand.
        } else {
            self.add_struct(&sname, fields.clone())?;
        }
        let mut lit = format!("{} {{ f0: {}", sname, tag);
        for (i, code) in codes.iter().enumerate() {
            lit.push_str(&format!(", f{}: {}", i + 1, code));
        }
        lit.push_str(" }");
        // Spill the literal into a temp at once: the Val's code
        // must be a simple path. Returning the literal text would
        // re-emit it at every use (bind/element/print spill it
        // again), moving the Bytes temps twice (UseAfterMove).
        let tmp = self.tmp();
        w.w(&format!("let {} = {};", tmp, lit));
        // Static tuple for downstream binding (bind_pattern derives
        // field types from it). Only when every field is static.
        let statik = {
            let mut vs: Vec<Value> = vec![Value::Atom(def.name.clone())];
            let mut ok = true;
            for s in &statiks {
                match s {
                    Some(v) => vs.push(v.clone()),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                Some(Value::Tuple(vs))
            } else {
                None
            }
        };
        Ok(Val::new(Code::Str(tmp), Ty::Struct(sname), statik))
    }

    /// Two field types are compatible in one record struct when
    /// they are equal, or both i64-backed (I64/Atom/Bool — an atom
    /// code and an integer share the i64 slot). Float and Bytes
    /// must match exactly.
    fn record_field_compat(a: &Ty, b: &Ty) -> bool {
        if a == b {
            return true;
        }
        matches!(
            (a, b),
            (Ty::I64, Ty::Atom)
                | (Ty::Atom, Ty::I64)
                | (Ty::I64, Ty::Bool)
                | (Ty::Bool, Ty::I64)
                | (Ty::Atom, Ty::Bool)
                | (Ty::Bool, Ty::Atom)
        )
    }

    /// Lower one record field value to (type, code, static value). A
    /// string literal (or a variable holding a static string) and
    /// a static binary (literal or bound, any bytes) become Bytes
    /// via bytes_from_static, like map values — a char list's
    /// length is part of its type, so it cannot be a struct field.
    /// Atoms (including the `undefined` default) are stored with
    /// the module-global code. Tuple/list/map values are refused
    /// 4012; a dynamic (non-static) string is refused 4012 too.
    fn lower_record_field(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        atoms: Option<&[(String, i64)]>,
    ) -> Result<(Ty, String, Option<Value>), Refusal> {
        if let Node::Str(s) = node {
            let sv = Value::List(s.chars().map(|c| Value::Int(c as i64)).collect());
            let code = self.bytes_from_static(&sv, w)?;
            return Ok((
                Ty::Bytes,
                code,
                Some(Value::Bytes(s.as_bytes().to_vec())),
            ));
        }
        if let Node::BinStr(s) = node {
            let sv = Value::Bytes(s.as_bytes().to_vec());
            let code = self.bytes_from_static(&sv, w)?;
            return Ok((Ty::Bytes, code, Some(sv)));
        }
        if let Node::Atom(a) = node {
            if a != "true" && a != "false" {
                // Atom field values use the global code (the same
                // code case patterns on mailbox values and receive
                // patterns use).
                let c = self.atom_code_global(a);
                return Ok((Ty::Atom, c.to_string(), Some(Value::Atom(a.clone()))));
            }
        }
        let v = self.lower_expr(node, env, w, atoms, None)?;
        // A string held in a variable (or built by an expression)
        // is a char list statically: store it as Bytes.
        if matches!(v.ty, Ty::List(..)) {
            // A binary literal (direct or bound) keeps its Erlang
            // binary tag in the static value (Value::Bytes) while
            // its layout type stays List(I64, n); store it as Bytes
            // like a string field (q_g52_t18b).
            if let Some(Value::Bytes(bs)) = &v.statik {
                let code = self.bytes_from_static(&Value::Bytes(bs.clone()), w)?;
                return Ok((Ty::Bytes, code, Some(Value::Bytes(bs.clone()))));
            }
            if let Some(Value::List(items)) = &v.statik {
                if items.iter().all(|x| {
                    matches!(x, Value::Int(n) if (32..=126).contains(&(*n as u32)))
                }) {
                    let code = self.bytes_from_static(&Value::List(items.clone()), w)?;
                    let bs: Vec<u8> = items
                        .iter()
                        .map(|x| match x {
                            Value::Int(n) => *n as u8,
                            _ => 0,
                        })
                        .collect();
                    return Ok((Ty::Bytes, code, Some(Value::Bytes(bs))));
                }
            }
            return Err(Refusal::new(
                "4012",
                "record field list value not supported                  (only static strings and binaries)"
                    .to_string(),
            ));
        }
        match v.ty {
            Ty::TupleVal(_)
            | Ty::Res
            | Ty::Dual
            | Ty::Struct(_)
            | Ty::List(_, _)
            | Ty::HeteroList(_) => {
                return Err(Refusal::new(
                    "4012",
                    "record field tuple/list/map value not supported".to_string(),
                ));
            }
            _ => {}
        }
        Ok((v.ty.clone(), v.code.as_str().to_string(), v.statik.clone()))
    }
}
