//! Case in value position (moved out of case.rs in G30 so case.rs
//! stays under the 700-line cap; the G14 (C6) form is unchanged).
use crate::expr::VEnv;
use crate::{Translator, Writer};
use esa_ast::ty::join_types;
use esa_ast::value::{type_of_value, Env};
use esa_ast::{CaseClause, Code, FnInfo, Node, Refusal, Ty, Val, Value};
use std::collections::HashMap;

impl Translator {
    /// G14 (C6): a case in value position (`X = case ... end`).
    /// Lowers like lower_case_return (same else-if chain, same
    /// mid-catch-all `else if true` rule) but assigns each clause
    /// body's value to a fresh temp instead of returning it. The
    /// body value is taken like the receive-value form
    /// (lower_body_value, coerced to i64 — atom bodies coerce via
    /// their code). A non-exhaustive chain (no catch-all anywhere)
    /// keeps a panic(500) fallback; with a catch-all the chain is
    /// exhaustive and the fallback is skipped (same sa
    /// FallthroughForbidden reason as lower_case_return).
    /// Only reachable from match right-hand sides (see the hooks in
    /// lower_main_stmt / lower_stmt / lower_return / lower_tests);
    /// a case nested deeper in an expression still refuses 4012
    /// from lower_expr.
    /// G30: when every clause body is a static non-empty list, the
    /// case value is a list (pair mode, see lower_case_value_list);
    /// mixed/empty/non-static list arms refuse 4012 loudly.
    pub(crate) fn lower_case_value(
        &mut self,
        node: &Node,
        env: &mut VEnv,
        w: &mut Writer,
        info: &FnInfo,
        dual: &HashMap<String, String>,
    ) -> Result<Val, Refusal> {
        let (expr, clauses) = match node {
            Node::Case { expr, clauses } => (expr, clauses),
            _ => unreachable!(),
        };

        // G30: decide the result mode before emitting anything. If
        // every clause body statically evaluates to a non-empty list
        // with a joinable scalar element type, the case value is a
        // list (pair mode, lowered by lower_case_value_list). If any
        // clause body is a list but the arms cannot join (mixed
        // types, empty lists, non-static bodies), refuse 4012 loudly.
        // Otherwise (no list arms) the original I64 path below runs
        // unchanged.
        let mut mode: Option<(Ty, usize)> = None;
        let mut list_arms = 0usize;
        for cl in clauses {
            let last = match cl.body.last() {
                Some(n) => n,
                None => continue,
            };
            if matches!(last, Node::Match { .. }) {
                continue;
            }
            if let Ok(Value::List(items)) = self.ev.ev(last, &mut Env::new()) {
                list_arms += 1;
                if items.is_empty() {
                    return Err(Refusal::new(
                        "4012",
                        "case arms returning empty lists not supported".to_string(),
                    ));
                }
                let t = type_of_value(&Value::List(items.clone()))?;
                let (et, n) = match t {
                    Ty::List(e, n) => (*e, n),
                    _ => unreachable!(),
                };
                if !matches!(et, Ty::I64 | Ty::F64 | Ty::Bool | Ty::Atom) {
                    return Err(Refusal::new(
                        "4012",
                        "case arms returning lists of lists not supported".to_string(),
                    ));
                }
                mode = Some(match mode {
                    None => (et, n),
                    Some((oe, on)) => (join_types(&oe, &et)?, on.max(n)),
                });
            }
        }
        if list_arms > 0 && list_arms != clauses.len() {
            return Err(Refusal::new(
                "4012",
                "case arms return mixed types".to_string(),
            ));
        }
        if let Some((et, maxn)) = mode {
            return self.lower_case_value_list(
                expr, clauses, env, w, info, dual, &et, maxn,
            );
        }
        let atoms = info.atom_codes.clone();
        let mut scr = self.lower_expr(expr, env, w, Some(&atoms), None)?;
        if matches!(scr.ty, Ty::Res | Ty::Struct(_))
            && !crate::is_simple_path(scr.code.as_str())
        {
            let tmp = self.tmp();
            w.w(&format!("let {} = {};", tmp, scr.code.as_str()));
            scr = Val::new(Code::Str(tmp), scr.ty, scr.statik);
        }
        let tv = self.tmp();
        let fq = self.tmp();
        w.w(&format!("let {} = 0;", tv));
        // A clause body assigns to tv (it does not return, unlike
        // lower_case_return), so control falls through to the code
        // after the chain: a matched flag is needed, or the
        // no-match panic below would fire on every run.
        w.w(&format!("let {} = false;", fq));
        let mut first = true;
        let mut has_catch_all = false;
        for (ci, cl) in clauses.iter().enumerate() {
            let (conds, mut env2) = self.case_clause(cl, &scr, env, info, dual)?;
            let cond = if conds.is_empty() {
                "true".to_string()
            } else {
                conds.join(" && ")
            };
            if conds.is_empty() {
                has_catch_all = true;
            }
            if first {
                w.open(&format!("if {}", cond));
                first = false;
            } else if conds.is_empty() {
                if ci + 1 == clauses.len() {
                    w.else_();
                } else {
                    w.else_if("true");
                }
            } else {
                w.else_if(&cond);
            }
            let vcode = self.lower_body_value(&cl.body, &mut env2, w, info, dual)?;
            w.w(&format!("{} = {};", tv, vcode));
            w.w(&format!("{} = true;", fq));
        }
        if !first {
            w.close();
        }
        if !has_catch_all {
            w.open(&format!("if !{}", fq));
            let p = self.panic();
            w.w(&format!("panic({});", p));
            w.close();
        }
        Ok(Val::new(Code::Str(tv), Ty::I64, None))
    }

    /// G30: list-valued case in value position. The caller has
    /// established that every clause body is a static non-empty list
    /// with a joinable scalar element type; `et`/`maxn` are the
    /// joined element type and the longest arm. Each body is lowered
    /// with `want` set to the joined list type so literals pad to
    /// the shared capacity (D2 G8 precedent). Returns a Pair code
    /// (array temp + length temp) typed List(et, maxn).
    fn lower_case_value_list(
        &mut self,
        expr: &Node,
        clauses: &[CaseClause],
        env: &mut VEnv,
        w: &mut Writer,
        info: &FnInfo,
        dual: &HashMap<String, String>,
        et: &Ty,
        maxn: usize,
    ) -> Result<Val, Refusal> {
        let atoms = info.atom_codes.clone();
        let mut scr = self.lower_expr(expr, env, w, Some(&atoms), None)?;
        if matches!(scr.ty, Ty::Res | Ty::Struct(_))
            && !crate::is_simple_path(scr.code.as_str())
        {
            let tmp = self.tmp();
            w.w(&format!("let {} = {};", tmp, scr.code.as_str()));
            scr = Val::new(Code::Str(tmp), scr.ty, scr.statik);
        }
        let zero = match et {
            Ty::F64 => "0.0",
            Ty::Bool => "false",
            _ => "0",
        };
        let tv_arr = self.tmp();
        let tv_len = self.tmp();
        let fq = self.tmp();
        w.w(&format!(
            "let {} = {};",
            tv_arr,
            crate::nest_pair::repeat_array(zero, maxn)
        ));
        w.w(&format!("let {} = 0;", tv_len));
        // A clause body assigns to the pair temps (it does not
        // return, unlike lower_case_return), so control falls through
        // to the code after the chain: a matched flag is needed, or
        // the no-match panic below would fire on every run.
        w.w(&format!("let {} = false;", fq));
        let want = Ty::List(Box::new(et.clone()), maxn);
        let mut first = true;
        let mut has_catch_all = false;
        for (ci, cl) in clauses.iter().enumerate() {
            let (conds, mut env2) = self.case_clause(cl, &scr, env, info, dual)?;
            let cond = if conds.is_empty() {
                "true".to_string()
            } else {
                conds.join(" && ")
            };
            if conds.is_empty() {
                has_catch_all = true;
            }
            if first {
                w.open(&format!("if {}", cond));
                first = false;
            } else if conds.is_empty() {
                if ci + 1 == clauses.len() {
                    w.else_();
                } else {
                    w.else_if("true");
                }
            } else {
                w.else_if(&cond);
            }
            let (arr, ln) =
                self.lower_case_body_list(&cl.body, &mut env2, w, info, dual, &want)?;
            w.w(&format!("{} = {};", tv_arr, arr));
            w.w(&format!("{} = {};", tv_len, ln));
            w.w(&format!("{} = true;", fq));
        }
        if !first {
            w.close();
        }
        if !has_catch_all {
            w.open(&format!("if !{}", fq));
            let p = self.panic();
            w.w(&format!("panic({});", p));
            w.close();
        }
        Ok(Val::new(
            Code::Pair(tv_arr, tv_len),
            Ty::List(Box::new(et.clone()), maxn),
            None,
        ))
    }

    /// Lower a clause body whose value is a list: all but the last
    /// statement lower as statements; the last lowers with `want`
    /// (so literals pad to the shared capacity). Returns the Pair
    /// (array, length) codes. A non-Pair result refuses 4012.
    fn lower_case_body_list(
        &mut self,
        body: &[Node],
        env: &mut VEnv,
        w: &mut Writer,
        info: &FnInfo,
        dual: &HashMap<String, String>,
        want: &Ty,
    ) -> Result<(String, String), Refusal> {
        if body.is_empty() {
            return Err(Refusal::new(
                "4012",
                "receive value clause body must not be empty".to_string(),
            ));
        }
        for stmt in &body[..body.len() - 1] {
            self.lower_stmt(stmt, env, w, info, dual)?;
        }
        let atoms = info.atom_codes.clone();
        let v = self.lower_expr(&body[body.len() - 1], env, w, Some(&atoms), Some(want))?;
        match v.code {
            Code::Pair(a, ln) => Ok((a, ln)),
            _ => Err(Refusal::new(
                "4012",
                "case arm does not return a list".to_string(),
            )),
        }
    }
}
