//! The frozen vectors of the component that the boot of the root reaches: the
//! first two cases of `cx-12` of
//! `verification/vectors/objects-capabilities/creation.vectors`. Each input is
//! read in the vector notation of the specification, its calls are made on the
//! fixture `start`, and the output is compared with the expected output of the
//! line. When `KREPI_VECTOR_RESULTS` names a directory, the outputs are
//! written to `objects-capabilities/creation.results` below it.
//!
//! Feature: krepi.kernel.root
//!
//! The other lines of the file need the operations that create a child, an
//! endpoint or a notification, which are planned; until every line is
//! replayed, the contract names no replay, and nothing compares the results.

use super::*;
use std::string::ToString;

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/objects-capabilities/creation.vectors";

/// The cases that the boot of the root and its acknowledgements give.
const CASES: [&str; 2] = ["cx-12.1", "cx-12.2"];

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "objects-capabilities/creation.results";

/// The segments of the root of the notation: a page of instructions, and three
/// pages for writing after it with the bytes of one.
const SEGMENTS_OF_START: [[u64; 5]; 2] = [
    [1, 1, 0x1000, 0x1000, ENTRY],
    [3, 2, 0x1000, 0x3000, ENTRY + 0x1000],
];

/// The fixture `start`: the state before the boot, with the budgets, the
/// limits, the bundle of 9 pages and the time that the notation fixes.
fn start() -> Fixture {
    let mut fixture = Fixture::new();
    let parameters = Parameters {
        replenish_period: 100,
        control_cap: 20,
        interactive_cap: 50,
        background_cap: 20,
        kernel_margin: 10,
    };
    fixture.ledger = Ledger::new(parameters, 1_000_000, 1000).expect("the ledger");
    fixture.plan = plan(&SEGMENTS_OF_START, 9);
    (fixture.committed, fixture.root.limits.root_private_pages) = (128, 64);
    fixture.now = 1000;
    fixture
}

/// The output of a step: `boot_root()`, which acknowledges every plan as well,
/// or `context(<thread>)`; none for another one.
fn output(fixture: &mut Fixture, step: &str) -> Option<String> {
    if step == "boot_root()" {
        return match fixture.boots() {
            Ok(_) => {
                fixture.complete();
                Some("ok".into())
            }
            Err(error) => Some(format!("err={error:?}")),
        };
    }
    let thread = step.strip_prefix("context(")?.strip_suffix(')')?;
    let parts: Vec<u64> = thread.split(':').map_while(|n| n.parse().ok()).collect();
    let &[pool, slot, generation] = &parts[..] else {
        return None;
    };
    let slot = slot as u32;
    let thread = ObjectRef {
        pool,
        slot,
        generation,
    };
    let live = fixture.root.objects.resolve(thread, ObjectKind::Thread);
    live.ok()?;
    let context = &fixture.root.slots.contexts[slot as usize];
    let (entry, top) = (context.elr, context.sp);
    let initial = registers(&Context::new(entry, top));
    (registers(context) == initial).then(|| format!("Context::new({entry:#x},{top:#x})"))
}

/// The output of a case, or none for an input that the notation does not
/// allow.
fn case(input: &str) -> Option<String> {
    let rest = input.strip_prefix("fixture=start do=")?;
    let (steps, call) = rest.split_once(" call=")?;
    let mut fixture = start();
    for step in steps.split(';').filter(|step| *step != "-") {
        output(&mut fixture, step)?;
    }
    output(&mut fixture, call)
}

#[test]
fn the_vectors_of_the_boot_give_their_expected_outputs() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let file = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let mut results = String::new();
    for id in CASES {
        let line = file
            .lines()
            .find(|line| line.split('\t').next() == Some(id));
        let fields: Vec<&str> = line.expect("the case").split('\t').collect();
        let &[_, input, expected] = &fields[..] else {
            panic!("the form of {id}");
        };
        let output = case(input).unwrap_or_else(|| "malformed".to_string());
        assert_eq!(output, expected, "{id}");
        results.push_str(&format!("{id}\t{output}\n"));
    }
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}
