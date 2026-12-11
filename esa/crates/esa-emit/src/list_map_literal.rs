//! An exact, finite lists:map specialization for closed source literals.
//! The proof is syntactic, not an observation from the evaluator's trace.
use crate::Translator;
use esa_ast::Node;

const MAX_LITERAL_ITEMS: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scalar {
    Integer,
    Atom,
}

fn scalar(node: &Node) -> Option<Scalar> {
    match node {
        Node::Int(_) => Some(Scalar::Integer),
        Node::Atom(name) if name != "true" && name != "false"
            && crate::display_tuple::ordinary_atom(name) => Some(Scalar::Atom),
        _ => None,
    }
}

enum Leaf<'a> {
    Literal(&'a Node),
    Element,
}

impl Leaf<'_> {
    fn instantiate(&self, element: &Node) -> Node {
        match self {
            Self::Literal(node) => (*node).clone(),
            Self::Element => element.clone(),
        }
    }
}

fn leaf<'a>(node: &'a Node, param: &str) -> Option<Leaf<'a>> {
    if scalar(node).is_some() {
        Some(Leaf::Literal(node))
    } else if param != "_" && matches!(node, Node::Var(name) if name == param) {
        Some(Leaf::Element)
    } else {
        None
    }
}

impl Translator {
    pub(crate) fn exact_literal_list_map(&self, node: &Node) -> Option<Node> {
        if !self.mb_in_main || self.mb_uses
            || !self.spawn_pids.is_empty() || !self.spawn_map.is_empty()
        {
            return None;
        }
        let Node::Call { args, .. } = node else { return None; };
        let [fun, Node::List { items, tail: None }] = args.as_slice() else {
            return None;
        };
        let input_type = scalar(items.first()?)?;
        if items.len() > MAX_LITERAL_ITEMS || !items.iter().all(|item| scalar(item) == Some(input_type)) {
            return None;
        }

        let (params, body) = match fun {
            Node::Fun { params, body } => (params, body),
            Node::FunRef { name, arity: 1 } => {
                let clauses = self.module.get_func(&(name.clone(), 1))?;
                let [clause] = clauses.as_slice() else { return None; };
                if clause.guard.is_some() {
                    return None;
                }
                (&clause.args, &clause.body)
            }
            _ => return None,
        };
        let ([Node::Var(param)], [body]) = (params.as_slice(), body.as_slice()) else {
            return None;
        };

        let mut mapped = Vec::with_capacity(items.len());
        if let Node::Case { expr, clauses } = body {
            if param == "_" || !matches!(&**expr, Node::Var(name) if name == param) {
                return None;
            }
            // Check the entire mapper for a closed expression, not just
            // the branches selected on this list. Nothing effectful is
            // dropped and no captures, calls or guards are evaluated here.
            let mut arms = Vec::with_capacity(clauses.len());
            for clause in clauses {
                let [answer] = clause.body.as_slice() else { return None; };
                if clause.guard.is_some() || !(scalar(&clause.pat).is_some()
                    || matches!(&clause.pat, Node::Var(name) if name == "_"))
                {
                    return None;
                }
                arms.push((&clause.pat, leaf(answer, param)?));
            }
            for item in items {
                let (_, arm) = arms.iter().find(|(pat, _)| *pat == item
                    || matches!(pat, Node::Var(name) if name == "_"))?;
                mapped.push(arm.instantiate(item));
            }
        } else {
            let answer = leaf(body, param)?;
            mapped.extend(items.iter().map(|item| answer.instantiate(item)));
        }

        // Keep the legacy implementation for same-type maps. The normal
        // literal lowering preserves the actual result tag, including a
        // position-by-position HeteroList for a mixture of atoms and ints.
        if !mapped.iter().any(|item| scalar(item) != Some(input_type)) {
            return None;
        }
        Some(Node::List { items: mapped, tail: None })
    }
}
