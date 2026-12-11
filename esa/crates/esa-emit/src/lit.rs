//! SLA literal rendering — split out of call.rs (700-line file cap).
use crate::expr::py_str_value;
use crate::Translator;
use esa_ast::ty::float_lit;
use esa_ast::{Refusal, Ty, Value};

impl Translator {
    pub fn zero_expr(&mut self, ftype: &Ty) -> String {
        if *ftype == Ty::Bytes {
            return "bytes_new()".to_string();
        }
        if let Ty::Struct(sname) = ftype {
            let fields = self.struct_fields(sname).unwrap_or_default();
            let inits: Vec<String> = fields
                .iter()
                .map(|(fn_, ft)| format!("{}: {}", fn_, self.zero_expr(ft)))
                .collect();
            return format!("{} {{ {} }}", sname, inits.join(", "));
        }
        let dv = self.default_value(ftype);
        self.sla_literal(&dv, ftype).unwrap_or_else(|_| "0".to_string())
    }

    pub fn default_value(&self, ftype: &Ty) -> Value {
        if let Ty::List(_, size) = ftype {
            if *size != 0 {
                return Value::List(vec![Value::Int(0); *size]);
            }
            return Value::List(Vec::new());
        }
        if *ftype == Ty::F64 {
            return Value::Float(0.0);
        }
        if *ftype == Ty::Bool {
            return Value::Atom("false".to_string());
        }
        Value::Int(0)
    }

    pub fn sla_literal(&mut self, v: &Value, typ: &Ty) -> Result<String, Refusal> {
        match v {
            // A bool value is stored as Atom("true"/"false") (there is no
            // Bool variant); only when the target type is BOOL does it
            // render as true/false. A real atom renders as its global
            // code (mirrors Python _sla_literal's isinstance bool check).
            Value::Atom(name) => {
                if *typ == Ty::Bool {
                    Ok(name.clone())
                } else {
                    Ok(self.atom_code_global(name).to_string())
                }
            }
            Value::Int(n) => {
                if *typ == Ty::F64 {
                    Ok(float_lit(*n as f64))
                } else {
                    Ok(n.to_string())
                }
            }
            Value::Float(f) => Ok(float_lit(*f)),
            Value::List(items) => {
                if let Ty::List(_, n) = typ {
                    let et = match typ {
                        Ty::List(e, _) => (**e).clone(),
                        _ => unreachable!(),
                    };
                    // Empty list literal of size 0: the sa checker cannot
                    // infer the element type of `[]`, so emit the repeat
                    // form for the element types the G48 probes verified
                    // (Q3 `[0u8; 0]`, Q4-i64 `[0; 0]`). G52 (B): F64,
                    // Bool and Atom join them (the same arms as
                    // listlit.rs G49; an Atom renders as an i64 code,
                    // so `[0; 0]` is its repeat form) — a static empty
                    // F64 list rendered through here used to emit bare
                    // `[]`, which the sa checker rejects.
                    if items.is_empty() && *n == 0 {
                        if et == Ty::Bytes {
                            return Ok("[0u8; 0]".to_string());
                        }
                        if et == Ty::I64 {
                            return Ok("[0; 0]".to_string());
                        }
                        if et == Ty::F64 {
                            return Ok("[0.0; 0]".to_string());
                        }
                        if et == Ty::Bool {
                            return Ok("[false; 0]".to_string());
                        }
                        if et == Ty::Atom {
                            return Ok("[0; 0]".to_string());
                        }
                    }
                    let mut rendered: Vec<String> = items
                        .iter()
                        .map(|x| self.sla_literal(x, &et))
                        .collect::<Result<_, _>>()?;
                    let zero = if et == Ty::I64 { "0" } else { "0.0" };
                    for _ in items.len()..*n {
                        rendered.push(zero.to_string());
                    }
                    Ok(format!("[{}]", rendered.join(", ")))
                } else {
                    let rendered: Vec<String> =
                        items.iter().map(py_str_value).collect::<Result<_, _>>()?;
                    Ok(format!("[{}]", rendered.join(", ")))
                }
            }
            Value::Bytes(bs) => {
                // Empty bytes literal (`""`): the sa checker cannot infer
                // the element type of `[]`, so emit the repeat form
                // `[0u8; 0]` (G48 q_str_empty; Q3 probe-verified).
                if bs.is_empty() {
                    return Ok("[0u8; 0]".to_string());
                }
                let rendered: Vec<String> = bs.iter().map(|b| b.to_string()).collect();
                Ok(format!("[{}]", rendered.join(", ")))
            }
            Value::Tuple(items) => {
                let rendered: Vec<String> = items
                    .iter()
                    .map(|x| self.sla_literal(x, &Ty::I64))
                    .collect::<Result<_, _>>()?;
                Ok(format!("{{{}}}", rendered.join(", ")))
            }
            Value::Map(_) => Err(Refusal::new(
                "4012",
                "map literal requires a MapOut layout".to_string(),
            )),
            Value::Fun(_, _, _) => Err(Refusal::new(
                "4012",
                "cannot render literal fun".to_string(),
            )),
        }
    }

}
