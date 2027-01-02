//! The frozen vectors of the component, `dispatch.vectors` below
//! `verification/vectors/runtime-sdk/`: the lines `loader-<n>`, whose cases the
//! module `loader` makes, and the others, which are system calls. The steps and the
//! call of such a line are read in the vector notation of the specification and go
//! through `entry`, on the fixture `abi` of the contract, which the vectors of the
//! module `lifecycle` have as well, and the output is compared with the expected one.
//! When `KREPI_VECTOR_RESULTS` names a directory, the outputs of all these lines are
//! written to `runtime-sdk/dispatch.results` below it, in the order of the file,
//! by the one test here, since a second test would write over the first.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The file has 158 lines of system calls, and all of them are here.

use super::*;
use crate::capabilities::Handle;
use crate::creation::tests::results::replays;
use crate::lifecycle::tests::results::Replay;
use crate::loader::tests::results::case as loader_case;
use crate::objects::FaultPoint;
use crate::waits::Party;
use std::format;
use std::string::String;

/// The number of the lines of the module `loader`.
const LOADER_CASES: usize = 8222;

/// The number of the lines of system calls.
const CALL_CASES: usize = 158;

/// The number of an operation of the vectors.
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
        "kill" => 0x0061,
        "query" => 0x0062,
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

/// The caller, C or O, and the registers `x0` to `x8` of its call,
/// `<operation>(<caller>,<value>,...)`, whose last values may set other registers, each as
/// `x<i>=<value>`.
fn registers(text: &str) -> Option<(&str, [u64; 9])> {
    let (name, arguments) = text.strip_suffix(')')?.split_once('(')?;
    let (caller, arguments) = arguments.split_once(',')?;
    let mut registers = call(1, number(name)?);
    for (index, argument) in arguments.split(',').enumerate() {
        match argument.split_once('=') {
            Some((register, set)) => {
                let register: usize = register.strip_prefix('x')?.parse().ok()?;
                *registers.get_mut(register)? = value(set)?;
            }
            None => *registers[..6].get_mut(index)? = value(argument)?,
        }
    }
    ["C", "O"].contains(&caller).then_some((caller, registers))
}

/// The output of a system call, which is made again until its result: `ok`, with the
/// handle in `x1` when it is not 0, `passes` for a `kill` or a `query` whose handle has
/// passed its lookup, or the error. A call that `syscall` refuses, for its version, its
/// number or a register that must be 0, has the name of that status. The name of
/// another refusal is that which the entry gives in the same state, since a status may
/// be that of several errors. In both cases `x0` has to hold the status of what is
/// named. A refused call changes nothing but the registers of its result: no field
/// of the kernel and none of its ledger, its queues, its waits and its calls.
fn output(replay: &mut Replay, text: &str) -> Option<String> {
    let (caller, registers) = registers(text)?;
    let caller = replay.party(caller)?;
    replay.brings(caller);
    let (mut before, records) = (replay.world.fixture.state(), replay.world.fixture.records());
    let results = replay.enters(caller, registers);
    let called = syscall(0, &registers);
    if results[0] == 0 {
        return match (called, results) {
            (Ok(Call::Kill { .. } | Call::Query { .. }), _) => Some("passes".into()),
            (_, [_, 0, 0, 0, 0, 0]) => Some("ok".into()),
            (_, [_, made, 0, 0, 0, 0]) => Some(format!("ok {}@{}", made & 0xffff, made >> 16)),
            _ => None,
        };
    }
    let context = &mut before.contexts[caller.thread.slot as usize].0;
    context[..9].copy_from_slice(&registers);
    context[..6].copy_from_slice(&[results[0], 0, 0, 0, 0, 0]);
    assert_eq!(replay.world.fixture.state(), before, "{text}");
    assert!(replay.world.fixture.records() == records, "{text}");
    let (status, name) = match called {
        Err(status) => {
            let name = match status {
                Status::UnsupportedVersion => "UNSUPPORTED_VERSION",
                Status::UnsupportedOperation => "UNSUPPORTED_OPERATION",
                Status::InvalidArgument => "INVALID_ARGUMENT",
                _ => return None,
            };
            (status, name.into())
        }
        Ok(call) => refusal(replay, caller, call)?,
    };
    assert_eq!(status.code(), results[0], "{text}");
    Some(format!("err={name}"))
}

/// The refusal of the call by its entry, called alone: the status and the name of the
/// error. What it stages is discarded.
fn refusal(replay: &mut Replay, caller: Party, call: Call) -> Option<(Status, String)> {
    let refused = match call {
        Call::Kill { process } => replay.world.kill(caller, process).err(),
        Call::Query { process, selector } => replay.world.query(caller, process, selector).err(),
        _ => {
            let fixture = &mut *replay.world.fixture;
            let (tables, objects) = (&mut fixture.root.capabilities, &fixture.root.objects);
            let (buffer, process) = (&mut fixture.buffers.buffer, caller.process);
            let refused = match call {
                Call::Derive {
                    source,
                    rights,
                    slot,
                    badge,
                } => {
                    let source = Handle(source);
                    let made = tables.derive(objects, buffer, process, source, rights, slot, badge);
                    made.err()
                }
                Call::Close { handle } => {
                    tables.close(objects, buffer, process, Handle(handle)).err()
                }
                Call::Revoke { handle } => tables
                    .revoke(objects, buffer, process, Handle(handle))
                    .err(),
                _ => None,
            };
            assert_eq!(fixture.finish(false, FaultPoint::NONE), Ok(()));
            let error = refused?;
            return Some((status::of_capabilities(error), format!("{error:?}")));
        }
    };
    let error = refused?;
    Some((status::of_lifecycle(error), format!("{error:?}")))
}

/// The output of a step: a call of C or of O, or one of the two steps of R, that it kills and
/// reaps P, and that it creates its next child, which takes the process slot of P. The
/// table of R has a slot for that child once the capabilities to P and to its thread are closed.
fn step(replay: &mut Replay, text: &str) -> Option<String> {
    let steps: &[&str] = match text {
        "reap(P)" => &["kill(R,2@1,0)", "reap(R,2@1,0)"],
        "child()" => &["close(R,2@1)", "close(R,3@1)", "spawn(R,2,3)"],
        _ => return output(replay, text),
    };
    for step in steps {
        assert!(replay.step(step)?.starts_with("ok"), "{step}");
    }
    assert_eq!(replay.party("1:0:2").is_some(), text == "child()");
    Some("ok".into())
}

/// The output of a case of system calls, or none for an input of another form.
fn case(input: &str) -> Option<String> {
    let (steps, call) = input
        .strip_prefix("fixture=abi do=")?
        .split_once(" call=")?;
    let steps = steps.split(';').filter(|step| *step != "-");
    let mut replay = Replay::of("abi")?;
    steps
        .chain([call])
        .try_fold(String::new(), |_, text| step(&mut replay, text))
}

#[test]
fn the_vectors_of_the_loader_and_of_calls_give_their_expected_outputs() {
    let (mut loader, mut calls) = (0, 0);
    let lines = LOADER_CASES + CALL_CASES;
    replays("runtime-sdk/dispatch", lines, |id, input| {
        if id.starts_with("loader-") {
            loader += 1;
            return loader_case(input);
        }
        calls += 1;
        case(input)
    });
    assert_eq!((loader, calls), (LOADER_CASES, CALL_CASES));
}
