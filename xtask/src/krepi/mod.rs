//! What is of krepi alone: the names, constants and lists that the proof gate
//! takes from its caller, and the subcommands that krepi adds to it.

use crate::common::command::Command;
use crate::formal::{self, Project, Subcommand};

#[cfg(test)]
mod cases;
mod drt;
pub mod layout;
pub mod workspace;

/// The differential random tests, `cargo xtask formal drt`.
const DRT: Subcommand = Subcommand {
    command: Command {
        name: "drt",
        about: "Run the differential random tests of the object table: --sequences N, 200 by default, random sequences from the seed --seed S, 0 by default, made with the answers of the driver of its specification, answered by the host build of the kernel library, compared step by step, with an implementation and a specification mutant that must show; --image runs them in a container of the pinned image on the test executables built here",
        subcommands: &[],
    },
    cli: drt::cli,
    run: drt::command,
};

/// What the proof gate takes from krepi.
pub const PROJECT: Project = Project {
    production: layout::PRODUCTION,
    calibration: layout::CALIBRATION,
    edges: workspace::edge_problems,
    commands: &[DRT],
};

/// The subcommands of `cargo xtask formal` with those of [`PROJECT`], in the
/// order of its help.
pub const COMMANDS: &[Command] = &{
    let [
        run,
        guard,
        tools,
        check,
        mutants,
        impact,
        merge,
        receipt,
        vectors,
        canary,
    ] = formal::COMMANDS;
    let own = DRT.command;
    [
        run, guard, tools, check, mutants, impact, merge, receipt, vectors, own, canary,
    ]
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_command_table_is_that_of_the_command_line() {
        let cli = formal::cli(&PROJECT);
        let line = Vec::from_iter(cli.get_subcommands().map(|c| {
            let about = c.get_about().map(ToString::to_string);
            (c.get_name(), about.unwrap_or_default())
        }));
        let table = Vec::from_iter(COMMANDS.iter().map(|c| (c.name, c.about.to_string())));
        assert_eq!(line, table);
    }

    #[test]
    fn the_command_line_of_the_random_tests_is_read() {
        let read = |args: &[&str]| {
            let args = std::iter::once("formal").chain(args.iter().copied());
            formal::cli(&PROJECT).try_get_matches_from(args)
        };
        let matches = read(&["drt", "--image"]).expect("a valid command line");
        let (name, matches) = matches.subcommand().expect("a subcommand");
        assert!(name == "drt" && matches.get_flag("image"));
        for args in [
            &["drt", "--kernel", "k"][..],
            &["drt", "--image", "--kernel", "k", "--mutant", "m"],
        ] {
            let error = read(args).expect_err("a usage error");
            assert_eq!(error.exit_code(), 2, "{args:?}: {error}");
        }
    }
}
