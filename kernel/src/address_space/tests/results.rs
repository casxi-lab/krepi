//! The frozen vectors of the component: every line of
//! `verification/vectors/memory/address-space.vectors` is read in the
//! notation of the contract, its calls are made on the code, and the output
//! is written in that notation and compared with the expected output of the
//! line. Each of the 28 vectors of the file has a test of its own; when
//! `KREPI_VECTOR_RESULTS` names a directory, the outputs of all lines are
//! written to `memory/address-space.results` below it, one line for each
//! case in the order of the vector file, for the comparison with the replay
//! of the specification once it exists.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The expected outputs are the literals of the vector file; nothing here
//! computes them. An input that the notation does not allow gives
//! `malformed`, which no expected output is. Each line holds the whole test
//! up to its case, so each is run from a new allocator.

use super::*;
use std::format;
use std::string::{String, ToString};

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/memory/address-space.vectors";

/// The cases of the vector file.
const LINES: usize = 482;

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "memory/address-space.results";

/// A count in decimal digits without a leading zero, below `2^bits`.
fn count(text: &str, bits: u32) -> Option<u64> {
    let leading = text.len() > 1 && text.starts_with('0');
    if text.is_empty() || leading || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let value: u128 = text.parse().ok()?;
    (value < 1u128 << bits).then_some(value as u64)
}

/// A value in the notation: `0x` and lowercase hexadecimal digits without
/// separators or a leading zero, zero as `0x0`.
fn value(text: &str) -> Option<u64> {
    let digits = text.strip_prefix("0x")?;
    let lower = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
    let leading = digits.len() > 1 && digits.starts_with('0');
    if digits.is_empty() || leading || !digits.bytes().all(lower) {
        return None;
    }
    u64::from_str_radix(digits, 16).ok()
}

/// A value in the notation.
fn hex(value: u64) -> String {
    format!("{value:#x}")
}

/// A token `<asid>:<generation>`.
fn token_of(text: &str) -> Option<AsidToken> {
    let (asid, generation) = text.split_once(':')?;
    Some(token(count(asid, 16)? as u16, value(generation)?))
}

/// A token in the notation.
fn shown_token(token: AsidToken) -> String {
    format!("{}:{}", token.asid, hex(token.generation))
}

/// A call `<entry>` or `<entry>(<arguments>)`.
fn parse(call: &str) -> Option<(&str, Vec<&str>)> {
    let Some((name, rest)) = call.split_once('(') else {
        return Some((call, Vec::new()));
    };
    let inner = rest.strip_suffix(')')?;
    Some((name, inner.split(',').collect()))
}

/// An output: the fields of `ok`, or `err=<error>`.
fn shown<T>(result: Result<T, AddressSpaceError>, fields: impl FnOnce(T) -> String) -> String {
    match result {
        Ok(value) => fields(value),
        Err(error) => format!("err={error:?}"),
    }
}

/// The state of a case: the allocator, the table pool and the last choice
/// of `choose`.
struct Env {
    asids: Option<Asids>,
    pool: Option<TablePool>,
    choice: Option<AsidChoice>,
}

/// Makes one call and gives its output, or none for a malformed call.
fn run(env: &mut Env, call: &str) -> Option<String> {
    let (name, arguments) = parse(call)?;
    let output = match (name, &arguments[..]) {
        ("new", [processes, capacity]) => {
            let processes = count(processes, 32)? as u32;
            let result = Asids::new(processes, count(capacity, 32)? as u32);
            shown(result, |asids| {
                env.asids = Some(asids);
                "ok".to_string()
            })
        }
        ("check_processes", [processes, capacity]) => {
            let processes = count(processes, 32)? as u32;
            let result = check_processes(processes, count(capacity, 32)? as u32);
            shown(result, |()| "ok".to_string())
        }
        ("generation", [asid, generation]) => {
            let slot = (count(asid, 16)? as usize).checked_sub(1)?;
            let asids = env.asids.as_mut()?;
            asids.slots.get_mut(slot)?.generation = value(generation)?;
            "ok".to_string()
        }
        ("choose", []) => {
            let result = env.asids.as_ref()?.choose();
            shown(result, |choice| {
                let asid = choice.asid;
                env.choice = Some(choice);
                format!("ok asid={asid}")
            })
        }
        ("take", []) => {
            let choice = env.choice.take()?;
            let token = env.asids.as_mut()?.take(choice);
            format!("ok token={}", shown_token(token))
        }
        ("allocate", []) => {
            let result = allocate(env.asids.as_mut()?);
            shown(result, |token| format!("ok token={}", shown_token(token)))
        }
        ("plan", [token]) => {
            let space = Space::new(token_of(token)?);
            let result = env.asids.as_ref()?.release_plan(&space);
            shown(result, |plan| {
                format!("ok asid={} cpus={}", plan.asid(), hex(plan.cpus()))
            })
        }
        ("release", [token]) => {
            let result = release(env.asids.as_mut()?, token_of(token)?);
            shown(result, |()| "ok".to_string())
        }
        ("segment", [slot]) => match env.pool?.segment(count(slot, 32)? as u32) {
            Some(base) => format!("ok base={}", hex(base)),
            None => "none".to_string(),
        },
        ("check_range", [address, length, lower, upper, limit]) => {
            let (address, length) = (value(address)?, value(length)?);
            let (lower, upper) = (value(lower)?, value(upper)?);
            let result = check_range(address, length, lower, upper, value(limit)?);
            shown(result, |range| match range {
                None => "ok none".to_string(),
                Some(range) => {
                    format!("ok {}+{}", hex(range.start), hex(range.end - range.start))
                }
            })
        }
        _ => return None,
    };
    Some(output)
}

/// The output of a case, or none for a malformed input.
fn case(input: &str) -> Option<String> {
    let parts: Vec<(&str, &str)> = input
        .split(' ')
        .map(|part| part.split_once('='))
        .collect::<Option<_>>()?;
    let [
        ("asids", asids),
        ("pool", pool),
        ("do", calls),
        ("call", call),
    ] = parts[..]
    else {
        return None;
    };
    let asids = match asids {
        "-" => None,
        processes => Some(Asids::new(count(processes, 32)? as u32, 255).ok()?),
    };
    let pool = match pool {
        "-" => None,
        fields => {
            let (base, processes) = fields.split_once(',')?;
            Some(TablePool::new(value(base)?, count(processes, 32)? as u32))
        }
    };
    let mut env = Env {
        asids,
        pool,
        choice: None,
    };
    if calls != "-" {
        for item in calls.split(';') {
            let (call, times) = match item.split_once('*') {
                Some((call, times)) => (call, count(times, 16)?),
                None => (item, 1),
            };
            for _ in 0..times {
                run(&mut env, call)?;
            }
        }
    }
    run(&mut env, call)
}

/// The lines of the vector file without its comments: the id, the input and
/// the expected output of each.
fn lines() -> Vec<(String, String, String)> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let text = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let lines = text.lines().filter(|line| !line.starts_with('#'));
    lines
        .map(|line| {
            let parts: Vec<&str> = line.split('\t').collect();
            let [id, input, expected] = parts[..] else {
                panic!("a malformed vector line: {line}");
            };
            (id.to_string(), input.to_string(), expected.to_string())
        })
        .collect()
}

/// The vector of the id of a case, `<vector>.<n>`.
fn vector_of(id: &str) -> &str {
    id.rsplit_once('.').map_or(id, |(vector, _)| vector)
}

/// Replays the cases of one vector and checks their number.
fn replay(vector: &str, cases: usize) {
    let mut seen = 0;
    for (id, input, expected) in lines() {
        if vector_of(&id) == vector {
            let output = case(&input).unwrap_or_else(|| "malformed".to_string());
            assert_eq!(output, expected, "{id}");
            seen += 1;
        }
    }
    assert_eq!(seen, cases, "{vector}");
}

/// A test for each vector of the file, with its number of cases.
macro_rules! vectors {
    ($($test:ident: $vector:literal, $cases:literal;)*) => {
        $(
            #[test]
            fn $test() {
                replay($vector, $cases);
            }
        )*

        /// The vectors of the file with their numbers of cases.
        const FILE: &[(&str, usize)] = &[$(($vector, $cases)),*];
    };
}

vectors! {
    as_01: "as-01", 3;
    as_02: "as-02", 8;
    as_03: "as-03", 7;
    as_04: "as-04", 6;
    as_05: "as-05", 256;
    as_06: "as-06", 1;
    as_07: "as-07", 2;
    as_08: "as-08", 2;
    as_09: "as-09", 20;
    as_10: "as-10", 3;
    as_11: "as-11", 3;
    as_13: "as-13", 3;
    as_15: "as-15", 9;
    as_17: "as-17", 45;
    as_18: "as-18", 6;
    as_19: "as-19", 55;
    as_20: "as-20", 13;
    as_21: "as-21", 13;
    as_22: "as-22", 8;
    as_23: "as-23", 2;
    as_24: "as-24", 3;
    as_25: "as-25", 2;
    as_26: "as-26", 2;
    as_27: "as-27", 4;
    as_28: "as-28", 1;
    as_29: "as-29", 1;
    as_30: "as-30", 2;
    as_31: "as-31", 2;
}

/// Every case of the vector file gives its expected output, every vector of
/// the file has its test, and the outputs are written to the result file
/// when `KREPI_VECTOR_RESULTS` names a directory.
#[test]
fn results_of_the_frozen_vectors() {
    let lines = lines();
    assert_eq!(lines.len(), LINES);
    assert_eq!(FILE.iter().map(|(_, n)| n).sum::<usize>(), LINES);
    let mut results = String::new();
    let mut vectors = Vec::new();
    for (id, input, expected) in &lines {
        let output = case(input).unwrap_or_else(|| "malformed".to_string());
        assert_eq!(&output, expected, "{id}");
        results.push_str(&format!("{id}\t{output}\n"));
        if vectors.last() != Some(&vector_of(id)) {
            vectors.push(vector_of(id));
        }
    }
    let named: Vec<&str> = FILE.iter().map(|(vector, _)| *vector).collect();
    assert_eq!(vectors, named);
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}

/// Inputs that the notation does not allow are malformed.
#[test]
fn malformed_inputs_give_no_output() {
    let malformed = [
        "asids=1 pool=- do=- call=take",
        "asids=1 pool=- do=- call=choose()",
        "asids=1 pool=- do=- call=plan(1:1)",
        "asids=01 pool=- do=- call=allocate",
        "asids=0 pool=- do=- call=allocate",
        "asids=- pool=- do=- call=allocate",
        "asids=1 pool=- do=- call=segment(0)",
        "asids=1 pool=0x1000,1 do=- call=segment(0x0)",
        "asids=- pool=- do=- call=check_range(0x00,0x1,0x0,0x1,0x1)",
        "asids=- pool=- do=- call=check_range(0xA,0x1,0x0,0x10,0x1)",
        "asids=1 pool=- call=allocate",
        "pool=- asids=1 do=- call=allocate",
    ];
    for input in malformed {
        assert_eq!(case(input), None, "{input}");
    }
}
