//! The width rule, for IR no term built: each closure call dispatches over every `Pointer` record of its width.
//!
//! `lower` takes the class of each closure call from the gate's reading of a term (`gate::reach`). IR that came from no
//! term (the fuzzer's, the hand-built modules) has no reading, so a test supplies one here: the old rule, kept out of
//! production. Valid only for a module whose calls and closures agree on widths (one whose closure values all take one argument,
//! or a module the test built to).

use tatic_wasm::machine::Dispatch;

use crate::jit::ir::{Module, Node};

/// The classes of `m`'s closure calls by module position (the combinators, then the entry), each owner's in emission
/// order (the callee, then the arguments, then the call): width `args + 1`, members the positions of the combinators
/// packed into a closure value whose record has that width (`1 + arity`: the environment pointer, then the parameters).
pub(crate) fn by_width(m: &Module) -> Vec<Vec<Dispatch>> {
    let bare = m.used_as_bare_value();
    let members = |width: usize| -> Vec<usize> {
        (0..m.combinators.len()).filter(|p| bare.contains(p) && 1 + m.combinators[*p].arity == width).collect()
    };
    fn widths(n: &Node, out: &mut Vec<usize>) {
        for c in n.children() {
            widths(c, out);
        }
        if let Node::CallUnknown { args, .. } = n {
            out.push(args.len() + 1);
        }
    }
    m.combinators
        .iter()
        .chain([&m.entry])
        .map(|f| {
            let mut ws = Vec::new();
            widths(&f.body, &mut ws);
            ws.into_iter().map(|width| Dispatch { width, members: members(width) }).collect()
        })
        .collect()
}
