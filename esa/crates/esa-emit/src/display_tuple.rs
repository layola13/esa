//! A source-literal tuple can be kept as display data when a local,
//! straight-line main proves it never becomes a runtime tuple value.
use crate::Translator;
use esa_ast::{FnClause, Node};

impl Translator {
    pub(crate) fn literal_tuple_display_body(&self, main: &[FnClause]) -> Option<Vec<Node>> {
        let [clause] = main else { return None; };
        if clause.guard.is_some() || self.mb_uses || !self.spawn_map.is_empty()
            || !self.module.records.is_empty()
            || self.module.funcs.iter().any(|((name, _), _)|
                matches!(name.as_str(), "format" | "sa_print_bytes"))
        {
            return None;
        }
        let (initial, prints) = clause.body.split_first()?;
        let Node::Match { pat, expr } = initial else { return None; };
        let Node::Var(bound) = &**pat else { return None; };
        if bound == "_" || !matches!(&**expr, Node::Tuple(_)) || !closed_literal(expr) {
            return None;
        }

        let mut used = false;
        let mut body = Vec::with_capacity(prints.len());
        for stmt in prints {
            let Node::Call { module, name, args } = stmt else { return None; };
            if module.as_deref() != Some("io") || name != "format" {
                return None;
            }
            let [Node::Str(fmt), Node::List { items, tail: None }] = args.as_slice()
                else { return None; };
            let modes = literal_format_modes(fmt)?;
            if modes.len() != items.len() {
                return None;
            }
            let mut operands = Vec::with_capacity(items.len());
            for (item, mode) in items.iter().zip(modes) {
                if matches!(item, Node::Var(name) if name == bound) {
                    if !matches!(mode, 'p' | 'w') {
                        return None;
                    }
                    // Copy the closed *description*, not a computation
                    // from the RHS. No calls, reads, or matches can be
                    // replayed by expanding it at a display site.
                    operands.push((**expr).clone());
                    used = true;
                } else if closed_literal(item) || matches!(
                    item, Node::Call { module: None, name, args }
                        if name != bound && self.module.has_func(&(name.clone(), args.len()))
                            && args.iter().all(closed_literal)
                ) {
                    // This operand cannot reference or bind the tuple
                    // name. Keep it intact, at its original position.
                    operands.push(item.clone());
                } else {
                    return None;
                }
            }
            body.push(Node::Call {
                module: module.clone(),
                name: name.clone(),
                args: vec![Node::Str(fmt.clone()), Node::List { items: operands, tail: None }],
            });
        }
        used.then_some(body)
    }
}

fn literal_format_modes(fmt: &str) -> Option<Vec<char>> {
    if !fmt.bytes().all(|c| (32..=126).contains(&c)) {
        return None;
    }
    let mut chars = fmt.chars();
    let mut modes = Vec::new();
    while let Some(c) = chars.next() {
        if c == '~' {
            match chars.next()? {
                'n' | '~' => {}
                mode @ ('p' | 'w' | 's') => modes.push(mode),
                _ => return None,
            }
        }
    }
    Some(modes)
}

fn closed_literal(node: &Node) -> bool {
    match node {
        Node::Int(_) => true,
        Node::Atom(name) => ordinary_atom(name),
        Node::Str(s) => s.bytes().all(|c| (32..=126).contains(&c)),
        Node::List { items, tail: None } =>
            items.iter().all(|v| matches!(v, Node::Int(c) if (32..=126).contains(c))),
        Node::Tuple(items) => items.iter().all(closed_literal),
        _ => false,
    }
}

// The existing inline formatter prints simple atoms as bare text. Do
// not admit quoted/special atom spellings that need a different writer.
pub(crate) fn ordinary_atom(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes.next().is_some_and(|c| c.is_ascii_lowercase())
        && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
        && !matches!(name,
            "after" | "begin" | "case" | "try" | "cond" | "catch"
            | "andalso" | "orelse" | "end" | "fun" | "if" | "let"
            | "of" | "receive" | "when" | "bnot" | "not" | "div"
            | "rem" | "band" | "and" | "bor" | "bxor" | "bsl"
            | "bsr" | "or" | "xor" | "maybe" | "else")
}
