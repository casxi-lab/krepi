//! What is of krepi alone: the names, constants and lists that the proof gate
//! takes from its caller.

use crate::formal::Project;

pub mod workspace;

/// What the proof gate takes from krepi.
pub const PROJECT: Project = Project {
    edges: workspace::edge_problems,
};
