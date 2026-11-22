use super::*;
use std::{cmp::Reverse, collections::BinaryHeap, rc::Rc};


mod term;
mod values;
mod plan;
mod rules;
mod rewriter;
mod join;
mod laws;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod every_input_tests;
#[cfg(test)]
mod lt_word_tests;

pub use term::*;
pub use values::*;
pub use plan::*;
pub use rules::*;
pub use rewriter::*;
pub use join::*;
pub use laws::*;
pub use term::Node;
