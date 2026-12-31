//! The frozen vectors of the component: every line of
//! `verification/vectors/memory/vm.vectors` is read in the vector notation of the
//! contract and of the specification, its steps are made on the fixture of `rig`, and
//! the output is written in the same notation and compared with the expected output of
//! the line. When `KREPI_VECTOR_RESULTS` names a directory, the outputs are written to
//! `memory/vm.results` below it, one line for each case in the order of the vector
//! file, for the comparison with the replay of the specification.
//!
//! Feature: krepi.kernel.private-memory
//!
//! The expected outputs are the literals of the vector file; nothing here computes
//! them. An input that the notation does not have gives `malformed`, which no expected
//! output is, and a step that the state does not allow, such as the execution of a plan
//! when none is in flight, stops the test in the fixture.

use super::rig::*;
use super::*;
use std::format;
use std::string::{String, ToString};

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/memory/vm.vectors";

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "memory/vm.results";

/// The vectors of the file in its order, each with the number of its cases.
const CASES: [(&str, usize); 8] = [
    ("vm-1", 32),
    ("vm-2", 16),
    ("vm-3", 13),
    ("vm-4", 8),
    ("vm-authority-5", 11),
    ("vm-failures-2", 9),
    ("vm-failures-3", 12),
    ("vm-failures-4", 6),
];

/// The most calls that an operation of a vector may take. The longest, the commit of 16
/// pages, takes 17.
const MOST: usize = 200;

/// A count or the number of a frame: decimal digits without a leading zero.
fn count(text: &str) -> Option<u64> {
    let number: u64 = text.parse().ok()?;
    (number.to_string() == text).then_some(number)
}

/// An address or a byte: `0x` and lowercase hexadecimal digits without a leading zero.
fn value(text: &str) -> Option<u64> {
    let number = u64::from_str_radix(text.strip_prefix("0x")?, 16).ok()?;
    (format!("{number:#x}") == text).then_some(number)
}

/// The start and the number of the pages that a test writes or reads.
fn range(start: &str, pages: &str) -> Option<(u64, u64)> {
    let (start, pages) = (value(start)?, count(pages)?);
    let whole = start.is_multiple_of(PAGE) && (1..=512).contains(&pages);
    whole.then_some((start, pages))
}

/// The slot of a process.
fn process(text: &str) -> Option<usize> {
    match text {
        "A" => Some(A),
        "B" => Some(B),
        _ => None,
    }
}

/// The numbers of frames as a list.
fn list(frames: impl Iterator<Item = String>) -> String {
    format!("frames={}", frames.collect::<Vec<_>>().join(","))
}

/// The output of an entry.
fn output(given: Result<Outcome, Error>) -> String {
    match given {
        Ok(Outcome::Start(start)) => format!("ok start={start:#x}"),
        Ok(Outcome::Map(address, frame, kind)) => {
            format!("plan=map({address:#x},{frame},{kind:?})")
        }
        Ok(Outcome::Unmap(address)) => format!("plan=unmap({address:#x})"),
        Ok(Outcome::Zero(frame)) => format!("plan=zero({frame})"),
        Ok(Outcome::Again) => "again".into(),
        Ok(Outcome::Done) => "ok".into(),
        Ok(Outcome::Failed(error)) => format!("failed={error:?}"),
        Err(error) => format!("err={error:?}"),
    }
}

/// The state of a case.
struct Replay {
    rig: Rig,
    /// For A and B, the call that gave the first of the plans that a test holds.
    held: [Option<Call>; 2],
    /// The state before the last of the earlier steps.
    before: Option<Snapshot>,
}

impl Replay {
    /// One call of `release` or of `revoke_step`, whose plan the test holds.
    fn first(&mut self, slot: usize, call: Call) -> String {
        let given = self.rig.call(slot, call);
        if given.is_ok_and(Outcome::is_plan) {
            self.held[slot] = Some(call);
        }
        output(given)
    }

    /// The output of an operation from what its last entry gave: each plan is executed
    /// and acknowledged, and the call made again after each `Again`, up to its result.
    fn end(&mut self, slot: usize, call: Call, mut given: Result<Outcome, Error>) -> String {
        for _ in 0..MOST {
            given = match given {
                Ok(Outcome::Again) => self.rig.call(slot, call),
                Ok(plan) if plan.is_plan() => self.rig.acknowledge(slot),
                end => return output(end),
            };
        }
        "unfinished".into()
    }

    /// The output of a step, or none for one that the notation does not have.
    fn step(&mut self, step: &str) -> Option<String> {
        let (name, inner) = step.strip_suffix(')')?.split_once('(')?;
        let mut arguments: Vec<&str> = inner.split(',').collect();
        arguments.retain(|_| !inner.is_empty());
        let done = "ok".to_string();
        Some(match (name, &arguments[..]) {
            ("reserve", &[x, start, pages]) => {
                let call = Call::Reserve(value(start)?, count(pages)?);
                output(self.rig.call(process(x)?, call))
            }
            ("commit", &[x, start, pages]) => {
                let (slot, call) = (process(x)?, Call::Commit(value(start)?, count(pages)?));
                let given = self.rig.call(slot, call);
                self.end(slot, call, given)
            }
            ("revoke", &[x]) => {
                let slot = process(x)?;
                let given = self.rig.call(slot, Call::Revoke);
                self.end(slot, Call::Revoke, given)
            }
            ("release_first", &[x, start]) => self.first(process(x)?, Call::Release(value(start)?)),
            ("revoke_first", &[x]) => self.first(process(x)?, Call::Revoke),
            ("acknowledge", &[x]) => output(self.rig.acknowledge(process(x)?)),
            ("finish", &[x]) => {
                let slot = process(x)?;
                let call = self.held[slot].filter(|_| self.rig.seen(slot).busy)?;
                let given = self.rig.acknowledge(slot);
                self.end(slot, call, given)
            }
            ("fill", &[x, start, pages, byte]) => {
                let (start, pages) = range(start, pages)?;
                let byte = u8::try_from(value(byte)?).ok()?;
                self.rig.fill(process(x)?, start, pages, byte);
                done
            }
            ("execute", &[x]) => {
                self.rig.execute(process(x)?);
                done
            }
            ("reset", &[x]) => {
                self.rig.reset(process(x)?);
                done
            }
            _ => return self.read(name, &arguments),
        })
    }

    /// The output of a read, or none for one that the notation does not have.
    /// `unchanged()` stops the test at the first field that has changed.
    fn read(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        Some(match (name, arguments) {
            ("free", &[]) => format!("ok {}", self.rig.stack().len()),
            ("usage", &[x]) => format!("usage={}", self.rig.seen(process(x)?).usage[0]),
            ("frames", &[x, start, pages]) => {
                let (start, pages) = range(start, pages)?;
                let mapped = self.rig.seen(process(x)?).pages;
                list((0..pages).map(|page| {
                    let at = start + page * PAGE;
                    let found = mapped.iter().find(|(address, ..)| *address == at);
                    found.map_or("none".into(), |(_, frame, _)| frame.to_string())
                }))
            }
            ("bytes", &[frame]) => {
                let bytes = self.rig.frames.get(usize::try_from(count(frame)?).ok()?)?;
                let same = bytes.iter().all(|byte| *byte == bytes[0]);
                assert!(same, "the bytes of the frame {frame} are not all the same");
                format!("bytes={:#x}", bytes[0])
            }
            ("region", &[x, start]) => {
                let (seen, start) = (self.rig.seen(process(x)?), value(start)?);
                let region = seen.regions.into_iter().find(|region| region.0 == start);
                region.map_or("none".into(), |(_, pages, count, progress)| {
                    let phase = progress.map_or("live", |_| "pending");
                    format!("pages={pages} count={count} phase={phase}")
                })
            }
            ("chain", &[x]) => match &self.rig.seen(process(x)?).chain[..] {
                [] => "frames=-".into(),
                chain => list(chain.iter().map(u32::to_string)),
            },
            ("unchanged", &[]) => {
                self.rig.unchanged(self.before.as_ref()?, "the last step");
                "unchanged".into()
            }
            _ => return None,
        })
    }
}

/// The output of a case, or none for an input that the notation does not have.
fn case(input: &str) -> Option<String> {
    let fields: Vec<&str> = input.split(' ').collect();
    let &[pool, rows, cap, limit, steps, call] = &fields[..] else {
        return None;
    };
    let number = |field: &str, name| u32::try_from(count(field.strip_prefix(name)?)?).ok();
    let (pool, rows) = (number(pool, "pool=")?, number(rows, "vm_regions=")?);
    let (cap, limit) = (number(cap, "cap=")?, number(limit, "limit=")?);
    let mut replay = Replay {
        rig: Rig::new(pool, rows as usize, cap, limit.into()),
        held: [None; 2],
        before: None,
    };
    let steps = steps.strip_prefix("do=")?;
    for step in steps.split(';').filter(|_| steps != "-") {
        replay.before = Some(replay.rig.snapshot());
        replay.step(step)?;
    }
    replay.step(call.strip_prefix("call=")?)
}

/// Every case of the file gives its expected output, the file has the cases of [`CASES`]
/// and no other, in this order, and the outputs are written to the result file when
/// `KREPI_VECTOR_RESULTS` names a directory. A failure shows the ids up to its case.
#[test]
fn results_of_the_frozen_vectors() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let file = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let mut lines = file.lines().filter(|line| !line.starts_with('#'));
    let mut results = String::new();
    for (vector, cases) in CASES {
        for number in 1..=cases {
            let id = format!("{vector}.{number}");
            let line = lines.next().unwrap_or_else(|| panic!("no line for {id}"));
            let fields: Vec<&str> = line.split('\t').collect();
            let &[found, input, expected] = &fields[..] else {
                panic!("the form of {line}");
            };
            assert_eq!(found, id, "a case is missing or in another place");
            std::println!("{id}");
            let output = case(input).unwrap_or_else(|| "malformed".into());
            assert_eq!(output, expected, "{id}");
            results.push_str(&format!("{id}\t{output}\n"));
        }
    }
    assert_eq!(lines.next(), None, "a line of no case");
    assert_eq!(results.lines().count(), 107);
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}

/// A field that is unknown, missing, twice or in another place, a number in another form,
/// an unknown step or process, a wrong number of arguments and a read without its object
/// are refused; the input that they change is read.
#[test]
fn an_input_of_another_form_is_malformed() {
    let numbers = "pool=8 vm_regions=8 cap=8 limit=3";
    let read = case(&format!("{numbers} do=- call=free()"));
    assert_eq!(read.as_deref(), Some("ok 8"));
    for input in [
        "pool=8 vm_regions=8 cap=8 limit=3 key=value do=- call=free()",
        "pool=8 vm_regions=8 cap=8 limit=3 do=- do=- call=free()",
        "pool=8 vm_regions=8 cap=8 do=- call=free()",
        "vm_regions=8 pool=8 cap=8 limit=3 do=- call=free()",
        "pool=8  vm_regions=8 cap=8 limit=3 do=- call=free()",
        "pool=+8 vm_regions=8 cap=8 limit=3 do=- call=free()",
        "pool=4294967296 vm_regions=8 cap=8 limit=3 do=- call=free()",
        "pool=8 vm_regions=8 cap=8 limit=3 do=free(); call=free()",
    ] {
        assert_eq!(case(input), None, "{input}");
    }
    for call in [
        "reserve(A,1,1)",
        "reserve(A,0x04040000000,1)",
        "reserve(A,0x407FFFF000,1)",
        "reserve(A,0x4040000000,0x1)",
        "reserve(A,0x4040000000,01)",
        "reserve(A,0x4040000000,18446744073709551616)",
        "reserve(A,0x4040000000)",
        "grow(A,1)",
        "usage(C)",
        "free(A)",
        "free(",
        "free())",
        "",
        "fill(A,0x4040000000,0,0x5a)",
        "frames(A,0x4040000001,1)",
        "finish(A)",
        "bytes(8)",
        "unchanged()",
    ] {
        let input = format!("{numbers} do=- call={call}");
        assert_eq!(case(&input), None, "{input}");
    }
}
