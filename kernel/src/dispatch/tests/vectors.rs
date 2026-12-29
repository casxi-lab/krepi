//! The frozen vectors of the component, `dispatch.vectors` below
//! `verification/vectors/runtime-sdk/`: the lines `loader-<n>`, whose cases the
//! module `loader` makes, and those of [`CASES`], which are system calls. The
//! steps and the call of such a line are read in the vector notation of the
//! specification and go through `entry`, on the fixture `abi` of the contract,
//! and the output is compared with the expected one. When
//! `KREPI_VECTOR_RESULTS` names a directory, the outputs of all these lines are
//! written to `runtime-sdk/dispatch.results` below it, in the order of the file,
//! by the one test here, since a second test would write over the first.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The file has 158 lines of system calls, and only 20 of them are here: those
//! whose call is one of an operation of the dispatch table, or is refused for its
//! version, after steps that are all calls of these operations. Each of the other
//! 138 makes a call of an operation that is planned, as its call or as a step
//! before it. Until every line is replayed, the contract names no replay, and
//! nothing compares the results.

use super::bench::{Bench, Given, NOW, handle, svc};
use super::*;
use crate::capabilities::{Handle, TransferMode};
use crate::creation::tests::{Fixture, ROOT};
use crate::ledger::Class;
use crate::loader::tests::results::case as loader_case;
use crate::objects::{ObjectKind, ObjectRef, Pool};
use std::format;
use std::string::String;
use std::vec::Vec;

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/runtime-sdk/dispatch.vectors";

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "runtime-sdk/dispatch.results";

/// The number of the lines of the module `loader`.
const LOADER_CASES: usize = 8222;

/// The lines of system calls that are replayed here, in the order of the file.
const CASES: [&str; 20] = [
    "abi-validation-1.1",
    "abi-validation-3.1",
    "abi-validation-3.2",
    "abi-validation-3.3",
    "abi-validation-3.4",
    "abi-authority-2.1",
    "abi-authority-3.1",
    "abi-authority-3.2",
    "abi-authority-3.3",
    "abi-authority-3.4",
    "abi-authority-4.1",
    "abi-authority-4.2",
    "abi-lifecycle-2.1",
    "abi-lifecycle-2.2",
    "abi-lifecycle-2.3",
    "abi-lifecycle-3.1",
    "abi-ipc-validation-1.1",
    "waits-transfers-5.1",
    "abi-notification-3.1",
    "abi-waits-3.1",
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

/// A value: a decimal number or a handle, `<slot>@<generation>`.
fn value(text: &str) -> Option<u64> {
    match text.split_once('@') {
        Some((slot, generation)) => Some(value(generation)? << 16 | value(slot)?),
        None => text.parse().ok(),
    }
}

/// The registers `x0` to `x8` of a call of C, `<operation>(C,<value>,...)`, whose
/// last value may be that of `x7` as `x7=<value>`. An operation that the
/// inventory does not hold yet has the number 0, which no operation has: the
/// version is refused before the number.
fn registers(text: &str) -> Option<[u64; 9]> {
    let (name, arguments) = text.strip_suffix(')')?.split_once("(C,")?;
    let number = match name {
        "derive" => 0x0011,
        "close" => 0x0012,
        "kill" | "call" | "signal" => 0,
        _ => return None,
    };
    let mut registers = call(1, number);
    for (index, argument) in arguments.split(',').enumerate() {
        match argument.strip_prefix("x7=") {
            Some(version) => registers[7] = value(version)?,
            None => *registers[..6].get_mut(index)? = value(argument)?,
        }
    }
    Some(registers)
}

/// The output of a call of C through `entry`: `ok`, with the handle in `x1` when
/// it is not 0, or the error. The refusal for the version has a status that no
/// error of an operation has. Another refusal comes from the operation, here
/// `derive`; its status may be that of several errors, so its name is that which
/// `derive` gives in the same state, in a write set that is discarded, and the
/// status has to be that of this error. A refused call changes nothing but the
/// registers of its result.
fn output(bench: &mut Bench, thread: ObjectRef, c: ObjectRef, text: &str) -> Option<String> {
    let registers = registers(text)?;
    bench.context(thread.slot).x[..9].copy_from_slice(&registers);
    let mut before = bench.fixture.state();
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
    if results[0] == Status::UnsupportedVersion.code() {
        return Some("err=UNSUPPORTED_VERSION".into());
    }
    let [source, rights, slot, badge, ..] = registers;
    let refused = bench.on(|root, cpu| {
        let (tables, buffer) = (&mut root.capabilities, &mut cpu.buffers.buffer);
        let source = Handle(source);
        let derived = tables.derive(&root.objects, buffer, c, source, rights, slot, badge);
        buffer.discard();
        tables.drop_counts();
        derived.err()
    })?;
    assert_eq!(status::of_capabilities(refused).code(), results[0]);
    Some(format!("err={refused:?}"))
}

/// The output of a case of system calls, or none for an input that these cases
/// do not have.
fn case(input: &str) -> Option<String> {
    let (steps, call) = input
        .strip_prefix("fixture=abi do=")?
        .split_once(" call=")?;
    let (mut bench, thread, c) = abi();
    for step in steps.split(';').filter(|step| *step != "-") {
        output(&mut bench, thread, c, step)?;
    }
    output(&mut bench, thread, c, call)
}

#[test]
fn the_vectors_of_the_loader_and_of_calls_give_their_expected_outputs() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let file = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let (mut results, mut loader, mut calls) = (String::new(), 0, Vec::new());
    for line in file.lines().filter(|line| !line.starts_with('#')) {
        let fields: Vec<&str> = line.split('\t').collect();
        let &[id, input, expected] = &fields[..] else {
            panic!("the form of {line}");
        };
        let output = if id.starts_with("loader-") {
            loader += 1;
            loader_case(input)
        } else if CASES.contains(&id) {
            calls.push(id);
            case(input)
        } else {
            continue;
        };
        let output = output.unwrap_or_else(|| "malformed".into());
        assert_eq!(output, expected, "{id}");
        results.push_str(&format!("{id}\t{output}\n"));
    }
    assert_eq!((loader, &calls[..]), (LOADER_CASES, &CASES[..]));
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}
