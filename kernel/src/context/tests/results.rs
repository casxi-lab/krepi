//! The frozen vectors of the component: every line of
//! `verification/vectors/boot-platform/context.vectors` is read in the
//! vector notation of the specification, its call is made on the code, and
//! the output is written in that notation and compared with the expected
//! output of the line. Each of the 19 vectors of the file has a test of its
//! own, named after the prototype's test whose cases it holds; when
//! `KREPI_VECTOR_RESULTS` names a directory, the outputs of all lines are
//! written to `boot-platform/context.results` below it, one line for each
//! case in the order of the vector file, for the comparison with the replay
//! of the specification.
//!
//! Feature: krepi.kernel.context
//!
//! The expected outputs are the literals of the vector file; nothing here
//! computes them. An input that the notation does not allow gives
//! `malformed`, which no expected output is. A write entry that `validate`
//! refuses must leave every field of the context as it was, which the
//! replay asserts beside the output, as the contract's rows of `cx-23` and
//! `cx-28` state.
//!
//! Four vectors are replayed in part, as the contract's legacy test vectors
//! state: `cx-03`, `cx-13`, `cx-19` and `cx-28` keep their cases of this
//! module, and the domains without FP/SIMD do not apply. The parts that run
//! on a CPU, the capture of the registers at an entry from EL0 and the save
//! and the restore between two threads, belong to the entry, the return and
//! the routines of `fpsimd` in the architecture crate, which the QEMU tests
//! of the contract's testing obligations cover.

use super::*;
use core::mem::{align_of, offset_of, size_of, size_of_val};
use std::format;
use std::string::{String, ToString};
use std::vec::Vec;

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/boot-platform/context.vectors";

/// The cases of the vector file.
const LINES: usize = 128;

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "boot-platform/context.results";

/// The fields of an input of `validate` or a write entry, in the order of
/// the notation.
const ENTRY: [&str; 4] = ["context", "code", "stack", "call"];

/// The fields of an input of `validate` or a write entry with earlier
/// calls.
const ENTRY_AFTER: [&str; 5] = ["context", "code", "stack", "do", "call"];

/// A value in the notation: `0x` and lowercase hexadecimal digits without
/// separators or a leading zero, zero as `0x0`, below $2^{128}$.
fn value(text: &str) -> Option<u128> {
    let digits = text.strip_prefix("0x")?;
    let lower = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
    let leading = digits.len() > 1 && digits.starts_with('0');
    if digits.is_empty() || leading || !digits.bytes().all(lower) {
        return None;
    }
    u128::from_str_radix(digits, 16).ok()
}

/// A value in the notation below $2^{64}$: a register other than a vector
/// register, an address or a length.
fn word(text: &str) -> Option<u64> {
    u64::try_from(value(text)?).ok()
}

/// The count of a run, in decimal digits without a leading zero, at least
/// 2.
fn count(text: &str) -> Option<usize> {
    let leading = text.len() > 1 && text.starts_with('0');
    if text.is_empty() || leading || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    text.parse().ok().filter(|n| *n >= 2)
}

/// A list of exactly `N` values joined by `,`, where `<value>*<n>` stands
/// for a run of `n` equal values.
fn list<T: Copy, const N: usize>(text: &str, read: fn(&str) -> Option<T>) -> Option<[T; N]> {
    let mut values = Vec::new();
    for item in text.split(',') {
        let (item, times) = match item.split_once('*') {
            Some((item, times)) => (item, count(times)?),
            None => (item, 1),
        };
        if values.len() + times > N {
            return None;
        }
        values.extend(core::iter::repeat_n(read(item)?, times));
    }
    values.try_into().ok()
}

/// A range `<start>+<length>`: its start and its length.
fn range(text: &str) -> Option<(u64, u64)> {
    let (start, length) = text.split_once('+')?;
    Some((word(start)?, word(length)?))
}

/// A call `<entry>` or `<entry>(<arguments>)`.
fn parse(call: &str) -> Option<(&str, Vec<&str>)> {
    let Some((name, rest)) = call.split_once('(') else {
        return Some((call, Vec::new()));
    };
    let inner = rest.strip_suffix(')')?;
    Some((name, inner.split(',').collect()))
}

/// A value in the notation.
fn hex(value: impl Into<u128>) -> String {
    format!("{:#x}", value.into())
}

/// A list in its canonical form: every run of at least 2 equal values as
/// `<value>*<n>`.
fn shown_list<T: Copy + PartialEq + Into<u128>>(values: &[T]) -> String {
    let runs = values.chunk_by(|a, b| a == b).map(|run| match run.len() {
        1 => hex(run[0]),
        n => format!("{}*{n}", hex(run[0])),
    });
    runs.collect::<Vec<_>>().join(",")
}

/// The nine fields of a context, `x=` to `fpsr=`, in the order of the
/// layout.
fn shown_context(context: &Context) -> String {
    format!(
        "x={} sp={} elr={} spsr={} tpidr={} tpidrro={} q={} fpcr={} fpsr={}",
        shown_list(&context.x),
        hex(context.sp),
        hex(context.elr),
        hex(context.spsr),
        hex(context.tpidr),
        hex(context.tpidrro),
        shown_list(&context.q),
        hex(context.fpcr),
        hex(context.fpsr),
    )
}

/// The saved context of `context=`: `new(<entry>,<sp>)`, the context of
/// `Context::new`, and then each field that the test writes, `;` before
/// each.
fn context_of(text: &str) -> Option<Context> {
    let mut items = text.split(';');
    let (name, arguments) = parse(items.next()?)?;
    let ("new", [entry, sp]) = (name, &arguments[..]) else {
        return None;
    };
    let mut context = Context::new(word(entry)?, word(sp)?);
    for item in items {
        let (field, text) = item.split_once('=')?;
        match field {
            "x" => context.x = list(text, word)?,
            "sp" => context.sp = word(text)?,
            "elr" => context.elr = word(text)?,
            "spsr" => context.spsr = word(text)?,
            "tpidr" => context.tpidr = word(text)?,
            "tpidrro" => context.tpidrro = word(text)?,
            "q" => context.q = list(text, value)?,
            "fpcr" => context.fpcr = word(text)?,
            "fpsr" => context.fpsr = word(text)?,
            _ => return None,
        }
    }
    Some(context)
}

/// A call on a saved context with its bounds, its arguments read.
#[derive(Clone, Copy)]
enum Call {
    /// `validate`.
    Validate,
    /// `set_return_values(<x0>,<x1>)`.
    Values(u64, u64),
    /// `set_return_registers(<x0>,...,<x5>)`.
    Registers([u64; 6]),
}

/// The call of `text`, or none for a malformed one.
fn call_of(text: &str) -> Option<Call> {
    let (name, arguments) = parse(text)?;
    match (name, &arguments[..]) {
        ("validate", []) => Some(Call::Validate),
        ("set_return_values", [x0, x1]) => Some(Call::Values(word(x0)?, word(x1)?)),
        ("set_return_registers", values) => {
            let values: Vec<u64> = values
                .iter()
                .map(|text| word(text))
                .collect::<Option<_>>()?;
            Some(Call::Registers(values.try_into().ok()?))
        }
        _ => None,
    }
}

/// Makes `call` on `context` with `bounds` and gives its output: `ok` for
/// `validate`, `ok` with the fields of the context after a write, or
/// `err=<error>`. A refused call leaves every field of the context as it
/// was.
fn make(context: &mut Context, bounds: &Bounds, call: Call) -> String {
    let before = fields(context);
    let (result, write) = match call {
        Call::Validate => (context.validate(bounds), false),
        Call::Values(x0, x1) => (context.set_return_values(bounds, x0, x1), true),
        Call::Registers(values) => (context.set_return_registers(bounds, values), true),
    };
    match result {
        Ok(()) if write => format!("ok {}", shown_context(context)),
        Ok(()) => "ok".to_string(),
        Err(error) => {
            assert_eq!(fields(context), before, "a refused call changed a field");
            format!("err={error:?}")
        }
    }
}

/// The output of `layout`: the size and the alignment of `Context`, and the
/// offset of each field by its name, with the bytes of the vector registers
/// after the offset of `q`, as the compiler lays the type out; the constant
/// assertions of the module hold the offset constants to the same values.
fn layout() -> String {
    let q_bytes = size_of_val(&Context::new(0, 0).q);
    format!(
        concat!(
            "ok size={} align={} x={} sp={} elr={} spsr={} tpidr={} tpidrro={} ",
            "q={} q_bytes={} fpcr={} fpsr={}",
        ),
        size_of::<Context>(),
        align_of::<Context>(),
        offset_of!(Context, x),
        offset_of!(Context, sp),
        offset_of!(Context, elr),
        offset_of!(Context, spsr),
        offset_of!(Context, tpidr),
        offset_of!(Context, tpidrro),
        offset_of!(Context, q),
        q_bytes,
        offset_of!(Context, fpcr),
        offset_of!(Context, fpsr),
    )
}

/// The output of `copy`: a copy of `original` is taken, the vector
/// registers, FPCR and FPSR of the original are then set to 0, and both are
/// read.
fn copy(mut original: Context) -> String {
    let copy = original;
    original.q = [0; 32];
    original.fpcr = 0;
    original.fpsr = 0;
    format!(
        "ok original.q={} original.fpcr={} original.fpsr={} copy.q={} copy.fpcr={} copy.fpsr={}",
        shown_list(&original.q),
        hex(original.fpcr),
        hex(original.fpsr),
        shown_list(&copy.q),
        hex(copy.fpcr),
        hex(copy.fpsr),
    )
}

/// The output of a case, or none for a malformed input. Its fields are
/// those that its call reads, in the order of the notation, each once.
fn case(input: &str) -> Option<String> {
    let parts: Vec<(&str, &str)> = input
        .split(' ')
        .map(|part| part.split_once('='))
        .collect::<Option<_>>()?;
    let keys: Vec<&str> = parts.iter().map(|(key, _)| *key).collect();
    let field = |key: &str| parts.iter().find(|(k, _)| *k == key).map(|(_, text)| *text);
    let (name, arguments) = parse(field("call")?)?;
    match (name, &arguments[..], &keys[..]) {
        ("new", [entry, sp], ["call"]) => {
            let context = Context::new(word(entry)?, word(sp)?);
            Some(format!("ok {}", shown_context(&context)))
        }
        ("layout", [], ["call"]) => Some(layout()),
        ("value", [], ["context", "call"]) => {
            // The context that the test saved, read back as a value.
            let saved = context_of(field("context")?)?;
            let read = saved;
            Some(format!("ok {}", shown_context(&read)))
        }
        ("copy", [], ["context", "call"]) => Some(copy(context_of(field("context")?)?)),
        _ if keys == ENTRY || keys == ENTRY_AFTER => {
            let mut context = context_of(field("context")?)?;
            let (code_start, code_len) = range(field("code")?)?;
            let (stack_start, stack_len) = range(field("stack")?)?;
            let earlier: Vec<Call> = match field("do") {
                Some(calls) => calls.split(';').map(call_of).collect::<Option<_>>()?,
                None => Vec::new(),
            };
            let call = call_of(field("call")?)?;
            let bounds = match Bounds::new(code_start, code_len, stack_start, stack_len) {
                Ok(bounds) => bounds,
                Err(error) => return Some(format!("err={error:?}")),
            };
            for earlier in earlier {
                make(&mut context, &bounds, earlier);
            }
            Some(make(&mut context, &bounds, call))
        }
        _ => None,
    }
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
    ($($(#[$doc:meta])* $test:ident: $vector:literal, $cases:literal;)*) => {
        $(
            $(#[$doc])*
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
    /// `cx-01`, 2 cases: `Context::new(0x10000000, 0x10004000)` has no
    /// value of another thread, and it passes `validate` in the ranges of
    /// the vectors.
    cx_01_initial_context_has_no_inherited_register_or_extension_state: "cx-01", 2;
    /// `cx-02`, 1 case: the size, the alignment and the offset of every
    /// field, with the 512 bytes of the vector registers.
    cx_02_assembly_layout_covers_every_field_and_all_vector_lanes: "cx-02", 1;
    /// `cx-03`, replayed in part, 1 case: the context that an entry from EL0
    /// saves, with the general registers, `sp`, `elr` and NZCV of the
    /// prototype's test, passes `validate`. The capture of the registers at
    /// the entry is the entry's and the save's, not this module's.
    cx_03_captured_gprs_sp_pc_and_condition_flags_are_valid: "cx-03", 1;
    /// `cx-04`, 1 case: a copy keeps all 128 bits of each vector register,
    /// FPCR and FPSR when the original is cleared.
    cx_04_copied_context_owns_all_128_bits_of_every_vector: "cx-04", 1;
    /// `cx-05`, 16 cases: each value of NZCV passes rule 5.
    cx_05_every_condition_flag_combination_preserves_el0_entry_policy: "cx-05", 16;
    /// `cx-06`, 65 cases: each of the 60 bits outside NZCV inverted, and 5
    /// other values of the SPSR, fail rule 5.
    cx_06_any_non_condition_pstate_change_is_rejected: "cx-06", 65;
    /// `cx-07`, 8 cases: rule 3 at the ends of the code range, at unaligned
    /// addresses and at the end of 64 bits.
    cx_07_program_counter_must_name_a_whole_aligned_instruction: "cx-07", 8;
    /// `cx-08`, 9 cases: rule 4 at the ends of the stack range, its top
    /// included, at unaligned addresses and outside it.
    cx_08_stack_pointer_accepts_aligned_bounds_but_not_guard_or_other_pages: "cx-08", 9;
    /// `cx-09`, 4 cases: rule 1 of `Bounds::new`.
    cx_09_malformed_or_wrapping_code_ranges_are_rejected: "cx-09", 4;
    /// `cx-10`, 4 cases: rule 2 of `Bounds::new`.
    cx_10_malformed_or_wrapping_stack_ranges_are_rejected: "cx-10", 4;
    /// `cx-11`, 1 case: `validate` reads no TLS field.
    cx_11_tls_registers_are_opaque_values_and_do_not_trigger_dereferences: "cx-11", 1;
    /// `cx-13`, replayed in part, 4 cases: the four saved contexts of the
    /// domain with FP/SIMD, each read back bit for bit as a value. Their
    /// save and restore on a CPU are the entry's and the return's.
    cx_13_alternating_suspensions_preserve_distinct_registers: "cx-13", 4;
    /// `cx-14`, 5 cases: `validate` refuses the initial context with a
    /// broken return address, stack pointer or SPSR, `Bounds::new` an empty
    /// code range, and the initial context passes. That a refused creation
    /// publishes nothing is the creation's.
    cx_14_malformed_configuration_is_refused: "cx-14", 5;
    /// `cx-15`, 1 case: `validate` refuses the context that an entry saved
    /// with a return address below the code range, so the return does not
    /// restore it; the end of the thread is the lifecycle's.
    cx_15_invalid_suspension_is_refused_for_terminal_fault_handling: "cx-15", 1;
    /// `cx-19`, replayed in part, 1 case: the context of a new thread is
    /// that of `cx-01`, with no value of a destroyed one. The handles and
    /// the reuse of the slot are not this module's.
    cx_19_new_context_does_not_inherit_old_context: "cx-19", 1;
    /// `cx-21`, 1 case: `set_return_values` changes `x0` and `x1` alone.
    cx_21_return_values_change_only_x0_and_x1: "cx-21", 1;
    /// `cx-23`, 1 case: `set_return_values` on a context whose return
    /// address is outside the code range is refused and changes no field.
    cx_23_malformed_saved_context_prevents_partial_return_value_publication: "cx-23", 1;
    /// `cx-25`, 2 cases: `set_return_registers` changes `x0` to `x5` alone,
    /// and a later `set_return_values` `x0` and `x1` alone.
    cx_25_six_register_completion_preserves_every_other_context_field: "cx-25", 2;
    /// `cx-28`, replayed in part, 1 case: `set_return_registers` on the
    /// context with FP/SIMD whose return address is outside the code range
    /// is refused and changes no field.
    cx_28_six_register_publication_validates_the_complete_context_before_mutation: "cx-28", 1;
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

/// Inputs that the notation does not allow are malformed: a value with a
/// leading zero, an uppercase digit or more bits than its field, a list of
/// the wrong length or with a run of 1, an unknown field or call, a field
/// that the call does not read, out of order or given twice, and a call
/// with the wrong arguments, also when the ranges are refused.
#[test]
fn malformed_inputs_give_no_output() {
    let new = "context=new(0x10000000,0x10004000)";
    let ranges = "code=0x10000000+0x1000 stack=0x10003000+0x1000";
    let entry = |call: &str| format!("{new} {ranges} call={call}");
    let read_back = |fields: &str| format!("{new};{fields} call=value");
    let malformed = [
        "call=new(0x10000000)".to_string(),
        "call=new(0x010000000,0x10004000)".to_string(),
        "call=new(0x1000000A,0x10004000)".to_string(),
        "call=new(0x10000000000000000,0x10004000)".to_string(),
        "call=new(10000000,0x10004000)".to_string(),
        "call=layout()".to_string(),
        "context=new(0x0,0x0) call=layout".to_string(),
        "call=copy".to_string(),
        "call=value".to_string(),
        read_back("x=0x0*30"),
        read_back("x=0x0*31,0x0"),
        read_back("q=0x0*1,0x0*31"),
        read_back("q=0x0*032"),
        read_back("q=0x100000000000000000000000000000000,0x0*31"),
        read_back("pc=0x0"),
        read_back(""),
        "context=new(0x0) call=value".to_string(),
        "context=old(0x0,0x0) call=value".to_string(),
        entry("validate()"),
        entry("check"),
        entry("set_return_values(0x1)"),
        entry("set_return_registers(0x1,0x2)"),
        entry("set_return_registers(0x1,0x2,0x3,0x4,0x5,0x6,0x7)"),
        format!("{new} code=0x10000000+0x0 stack=0x10003000+0x1000 call=frob"),
        format!("{new} code=0x10000000 stack=0x10003000+0x1000 call=validate"),
        format!("{new} stack=0x10003000+0x1000 code=0x10000000+0x1000 call=validate"),
        format!("{new} {ranges} do=commit call=validate"),
        format!("{new} {ranges} call=validate do=validate"),
        format!("{new}  {ranges} call=validate"),
        format!("{ranges} call=validate"),
        "call=new(0x10000000,0x10004000) call=new(0x10000000,0x10004000)".to_string(),
    ];
    for input in &malformed {
        assert_eq!(case(input), None, "{input}");
    }
}

/// The notation writes a value without a leading zero, zero as `0x0`, and
/// every run of at least 2 equal values of a list as `<value>*<n>`, so that
/// the outputs compare as text.
#[test]
fn outputs_are_in_the_canonical_form() {
    assert_eq!(hex(0u64), "0x0");
    assert_eq!(hex(u128::MAX), "0xffffffffffffffffffffffffffffffff");
    assert_eq!(shown_list(&[0u64; 31]), "0x0*31");
    assert_eq!(shown_list(&[1u64, 1, 2, 1]), "0x1*2,0x2,0x1");
    let read: [u64; 4] = list("0x1*2,0x2,0x1", word).expect("a list");
    assert_eq!(read, [1, 1, 2, 1]);
}
