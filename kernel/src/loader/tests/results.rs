//! The frozen vectors of the loader: the lines `loader-<n>` of
//! `verification/vectors/runtime-sdk/dispatch.vectors`. Each input is read in
//! the vector notation of the specification, its steps are made on a plan of
//! the image of the fixture, and the output of the last is compared with the
//! expected output of the line. When `KREPI_VECTOR_RESULTS` names a directory,
//! the outputs are written to `runtime-sdk/dispatch.results` below it, in the
//! order of the file.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The other lines of the file need the operations of the dispatch, which are
//! planned; until every line is replayed, the contract names no replay, and
//! nothing compares the results.

use super::*;
use std::format;
use std::string::String;
use std::vec::Vec;

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/runtime-sdk/dispatch.vectors";

/// The cases of the vectors of the loader: 8192 of the first, and 30 of the
/// seven others that have a case.
const CASES: usize = 8222;

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "runtime-sdk/dispatch.results";

/// A value: a decimal number or a name of the contract, or two of these with
/// `+` or `-` between them.
fn value(text: &str) -> Option<u64> {
    let atom = |text: &str| match text {
        "B" => Some(BASE),
        "G" => Some(GUARD),
        "M" => Some(M),
        digits => digits.parse().ok(),
    };
    if let Some((left, right)) = text.split_once('+') {
        return atom(left)?.checked_add(atom(right)?);
    }
    match text.split_once('-') {
        Some((left, right)) => atom(left)?.checked_sub(atom(right)?),
        None => atom(text),
    }
}

/// A step: `seg(o,f,a,m,x)` or `commit(e)`.
fn step(text: &str) -> Option<Step> {
    let (name, arguments) = text.strip_suffix(')')?.split_once('(')?;
    let arguments: Option<Vec<u64>> = arguments.split(',').map(value).collect();
    match (name, &arguments?[..]) {
        ("seg", &[offset, file, address, memory, flags]) => {
            Some(Step::Segment(seg(offset, file, address, memory, flags)))
        }
        ("commit", &[entry]) => Some(Step::Commit(entry)),
        _ => None,
    }
}

/// The output of a step on the plan, which keeps an accepted segment.
fn output(plan: &mut Plan, text: &str) -> Option<String> {
    match validate(Some(*plan), step(text)?, LIMITS) {
        Ok(Accepted::Segment(next)) => {
            *plan = next;
            let shown = |s: &Segment| {
                let (address, memory) = (s.address, s.memory_bytes);
                let (offset, file, flags) = (s.offset, s.file_bytes, s.flags);
                format!("seg({offset},{file},{address},{memory},{flags})")
            };
            let segments: Vec<String> = plan.segments[..plan.count].iter().map(shown).collect();
            Some(format!("ok plan={}", segments.join(";")))
        }
        Ok(Accepted::Commit(pages)) => Some(format!("ok private_pages={pages}")),
        Ok(Accepted::Limits(_)) => None,
        Err(error) => Some(format!("err={error:?}")),
    }
}

/// The output of a case, or none for an input that the notation does not
/// allow.
fn case(input: &str) -> Option<String> {
    let rest = input.strip_prefix("fixture=loader bytes=")?;
    let (bytes, rest) = rest.split_once(" do=")?;
    let (steps, call) = rest.split_once(" call=")?;
    let mut plan = image(bytes.parse().ok()?);
    for step in steps.split(';').filter(|step| *step != "-") {
        output(&mut plan, step)?;
    }
    output(&mut plan, call)
}

#[test]
fn the_vectors_of_the_loader_give_their_expected_outputs() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let file = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let (mut results, mut cases) = (String::new(), 0);
    for line in file.lines().filter(|line| line.starts_with("loader-")) {
        let fields: Vec<&str> = line.split('\t').collect();
        let &[id, input, expected] = &fields[..] else {
            panic!("the form of {line}");
        };
        let output = case(input).unwrap_or_else(|| "malformed".into());
        assert_eq!(output, expected, "{id}");
        results.push_str(&format!("{id}\t{output}\n"));
        cases += 1;
    }
    assert_eq!(cases, CASES);
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}
