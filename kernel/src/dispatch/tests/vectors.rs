//! The frozen vectors of the component, `dispatch.vectors` below
//! `verification/vectors/runtime-sdk/`: the lines `loader-<n>`, whose cases the
//! module `loader` makes, and the others, which are system calls, but for those
//! of [`LEFT`]. The steps and the call of such a line are read in the vector
//! notation of the specification and go through `entry`, on the fixture `abi` of
//! the contract, and the output is compared with the expected one. When
//! `KREPI_VECTOR_RESULTS` names a directory, the outputs of all these lines are
//! written to `runtime-sdk/dispatch.results` below it, in the order of the file,
//! by the one test here, since a second test would write over the first.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The file has 158 lines of system calls, and 78 of them are here: those whose
//! call is one of an operation of the dispatch table, or is refused for its
//! version, after steps that are all calls of these operations. Each of the other
//! 80 makes a call of an operation on processes, which the table does not have yet,
//! and [`LEFT`] names what it lacks: the test fails at a line that is neither
//! replayed nor listed there. Until every line is replayed, the contract names no
//! replay, and nothing compares the results.

use super::bench::{Bench, Given, NOW, handle, svc};
use super::*;
use crate::capabilities::{Handle, TransferMode};
use crate::creation::tests::{Fixture, ROOT};
use crate::ledger::Class;
use crate::loader::tests::results::case as loader_case;
use crate::objects::{ObjectKind, ObjectRef, Pool};
use core::ops::RangeInclusive;
use std::format;
use std::string::String;
use std::vec::Vec;

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/runtime-sdk/dispatch.vectors";

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "runtime-sdk/dispatch.results";

/// The number of the lines of the module `loader`.
const LOADER_CASES: usize = 8222;

/// The number of the lines of system calls that are replayed here.
const CALL_CASES: usize = 78;

/// The lines that are not replayed, in the order of the file: a vector, the
/// numbers of its cases and what each of them lacks, as [`lacks`] gives it.
const LEFT: [(&str, RangeInclusive<usize>, &str); 18] = [
    ("abi-validation-1", 2..=6, "kill"),
    ("abi-validation-2", 1..=24, "query"),
    ("abi-validation-2", 25..=32, "query, kill"),
    ("abi-validation-3", 5..=7, "query"),
    ("abi-validation-3", 8..=24, "query, kill"),
    ("abi-authority-1", 1..=3, "the thread of O, query"),
    ("abi-authority-1", 4..=5, "the thread of O, query, kill"),
    ("abi-authority-2", 3..=6, "query, kill"),
    ("abi-authority-3", 5..=5, "query"),
    ("abi-authority-3", 6..=7, "query, kill"),
    ("abi-authority-4", 4..=4, "query"),
    ("abi-authority-5", 1..=1, "reap, query"),
    ("abi-authority-5", 2..=2, "reap, query, child"),
    ("abi-lifecycle-2", 4..=4, "query"),
    ("abi-lifecycle-2", 6..=7, "query"),
    ("abi-lifecycle-2", 9..=10, "query"),
    ("abi-lifecycle-3", 2..=2, "query"),
    ("abi-lifecycle-3", 5..=6, "query, kill"),
];

/// The fixture `abi` with the thread of C as the current one, and that thread
/// and C: the root R and the processes C, O and P, tables of 8 slots, and in the
/// table of C, in slot 2, a capability to P with every right of a process and, in
/// slot 3, one to its thread with every right of a thread, both derived from
/// capabilities of R. Every other slot of that table is empty.
fn abi() -> (Bench, ObjectRef, ObjectRef) {
    let mut bench = Bench::of(|| Fixture::completed(8));
    let thread = bench.thread(Class::Control, 8);
    let c = bench.process(thread);
    let [_, p] = [(); 2].map(|()| bench.object(Pool::Process));
    let target = bench.object(Pool::Thread);
    bench.fixture.root.slots.processes[target.slot as usize] = Some(p);
    for (slot, kind, object, rights) in [
        (2, ObjectKind::Process, p, 31),
        (3, ObjectKind::Thread, target, 15),
    ] {
        bench.write(|root, cpu| {
            let (tables, objects) = (&mut root.capabilities, &root.objects);
            let buffer = &mut cpu.buffers.buffer;
            let own = tables.install(objects, buffer, ROOT, slot, kind, object, rights, 0);
            let (own, mode) = (own.expect("a capability of R"), TransferMode::Copy);
            let made = tables.reserve(objects, buffer, ROOT, own, rights, mode, c, slot);
            let granted = tables.commit(objects, buffer, made.expect("a grant"));
            assert_eq!(granted, Ok(Handle(handle(slot))));
        });
    }
    assert_eq!(bench.start(NOW), Ok(260));
    let next = bench.call(7, 0x0001, &[], NOW);
    assert_eq!(next, Given::Returns(thread.slot, 258));
    (bench, thread, c)
}

/// The number of an operation of the vectors, or none for one without a row in
/// the inventory.
fn number(name: &str) -> Option<u64> {
    Some(match name {
        "derive" => 0x0011,
        "close" => 0x0012,
        "revoke" => 0x0013,
        "call" => 0x0030,
        "receive" => 0x0031,
        "reply" => 0x0032,
        "signal" => 0x0040,
        "wait" => 0x0041,
        _ => return None,
    })
}

/// A value: a decimal number, a handle, `<slot>@<generation>`, the name of an
/// operation for its number, or the sum of two of these.
fn value(text: &str) -> Option<u64> {
    if let Some((left, right)) = text.split_once('+') {
        return value(left)?.checked_add(value(right)?);
    }
    match text.split_once('@') {
        Some((slot, generation)) => Some(value(generation)? << 16 | value(slot)?),
        None => text.parse().ok().or_else(|| number(text)),
    }
}

/// The registers `x0` to `x8` of a call of C, `<operation>(C,<value>,...)`, whose
/// last values may set other registers, each as `x<i>=<value>`. An operation that
/// the inventory does not hold yet, `kill`, has the number 0, which no operation
/// has: the version is refused before the number.
fn registers(text: &str) -> Option<[u64; 9]> {
    let (name, arguments) = text.strip_suffix(')')?.split_once("(C,")?;
    let number = number(name).or((name == "kill").then_some(0))?;
    let mut registers = call(1, number);
    for (index, argument) in arguments.split(',').enumerate() {
        match argument.split_once('=') {
            Some((register, set)) => {
                let register: usize = register.strip_prefix('x')?.parse().ok()?;
                *registers.get_mut(register)? = value(set)?;
            }
            None => *registers[..6].get_mut(index)? = value(argument)?,
        }
    }
    Some(registers)
}

/// The output of a call of C through `entry`: `ok`, with the handle in `x1` when
/// it is not 0, or the error. A call that `syscall` refuses, for its version, its
/// number or a register that must be 0, has the name of that status. Another
/// refusal comes from the operation, here `derive`; its status may be that of
/// several errors, so its name is that which `derive` gives in the same state, in a
/// write set that is discarded. In both cases `x0` has to hold the status of what is
/// named. A refused call changes nothing but the registers of its result: no field
/// of the kernel and none of its ledger, its queues, its waits and its calls.
fn output(bench: &mut Bench, thread: ObjectRef, c: ObjectRef, text: &str) -> Option<String> {
    let registers = registers(text)?;
    bench.context(thread.slot).x[..9].copy_from_slice(&registers);
    let (mut before, records) = (bench.fixture.state(), bench.records());
    assert_eq!(bench.enter(svc(0), NOW), Given::Returns(thread.slot, 258));
    let results = bench.results(thread.slot);
    if results[0] == 0 {
        return match results {
            [_, 0, 0, 0, 0, 0] => Some("ok".into()),
            [_, made, 0, 0, 0, 0] => Some(format!("ok {}@{}", made & 0xffff, made >> 16)),
            _ => None,
        };
    }
    before.contexts[thread.slot as usize].0[..6].copy_from_slice(&[results[0], 0, 0, 0, 0, 0]);
    assert_eq!(bench.fixture.state(), before, "{text}");
    assert!(bench.records() == records, "{text}");
    let (status, name) = match syscall(0, &registers) {
        Err(status) => {
            let name = match status {
                Status::UnsupportedVersion => "UNSUPPORTED_VERSION",
                Status::UnsupportedOperation => "UNSUPPORTED_OPERATION",
                Status::InvalidArgument => "INVALID_ARGUMENT",
                _ => return None,
            };
            (status, name.into())
        }
        Ok(Call::Derive {
            source,
            rights,
            slot,
            badge,
        }) => {
            let refused = bench.on(|root, cpu| {
                let (tables, buffer) = (&mut root.capabilities, &mut cpu.buffers.buffer);
                let source = Handle(source);
                let derived = tables.derive(&root.objects, buffer, c, source, rights, slot, badge);
                buffer.discard();
                tables.drop_counts();
                derived.err()
            })?;
            (status::of_capabilities(refused), format!("{refused:?}"))
        }
        Ok(_) => return None,
    };
    assert_eq!(status.code(), results[0], "{text}");
    Some(format!("err={name}"))
}

/// The steps of a line of system calls, the call of its case the last, or none
/// for an input of another form.
fn steps(input: &str) -> Option<Vec<&str>> {
    let (steps, call) = input
        .strip_prefix("fixture=abi do=")?
        .split_once(" call=")?;
    let steps = steps.split(';').filter(|step| *step != "-");
    Some(steps.chain([call]).collect())
}

/// What the steps of a line need and this module does not have: an operation
/// without a number, a step of R and a thread of O, each named at its first use.
/// The call of the case needs no number when it sets `x7`, since every version that
/// the lines set is refused before the number.
fn lacks(steps: &[&str]) -> String {
    let mut lacks = Vec::new();
    for (index, step) in steps.iter().enumerate() {
        let (name, arguments) = step.split_once('(').unwrap_or((step, ""));
        let refused = index + 1 == steps.len() && arguments.contains("x7=");
        for (needed, absent) in [
            ("the thread of O", arguments.starts_with("O,")),
            (name, number(name).is_none() && !refused),
        ] {
            if absent && !lacks.contains(&needed) {
                lacks.push(needed);
            }
        }
    }
    lacks.join(", ")
}

/// The output of a case of system calls, or none for a step that these cases do
/// not have.
fn case(steps: &[&str]) -> Option<String> {
    let (mut bench, thread, c) = abi();
    steps
        .iter()
        .try_fold(String::new(), |_, step| output(&mut bench, thread, c, step))
}

#[test]
fn the_vectors_of_the_loader_and_of_calls_give_their_expected_outputs() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let file = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let (mut results, mut loader, mut calls, mut left) = (String::new(), 0, 0, Vec::new());
    for line in file.lines().filter(|line| !line.starts_with('#')) {
        let fields: Vec<&str> = line.split('\t').collect();
        let &[id, input, expected] = &fields[..] else {
            panic!("the form of {line}");
        };
        let output = if id.starts_with("loader-") {
            loader += 1;
            loader_case(input)
        } else {
            let steps = steps(input).unwrap_or_else(|| panic!("the form of {line}"));
            let lacks = lacks(&steps);
            if !lacks.is_empty() {
                left.push((String::from(id), lacks));
                continue;
            }
            calls += 1;
            case(&steps)
        };
        let output = output.unwrap_or_else(|| "malformed".into());
        assert_eq!(output, expected, "{id}");
        results.push_str(&format!("{id}\t{output}\n"));
    }
    let listed = LEFT.into_iter().flat_map(|(vector, cases, lacks)| {
        cases.map(move |case| (format!("{vector}.{case}"), String::from(lacks)))
    });
    assert_eq!(left, listed.collect::<Vec<_>>());
    assert_eq!((loader, calls), (LOADER_CASES, CALL_CASES));
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}
