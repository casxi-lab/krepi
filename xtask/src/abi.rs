//! The `abi` step of `cargo xtask check`: the places that repeat a part of the
//! system call ABI agree with its source.
//!
//! The inventory, `kernel/abi/inventory.toml`, is the source of the version, the
//! operations, the statuses, the status of each error and of each outcome of an
//! operation that waits, the classes, what is fixed in a new process and the public
//! constants of arguments and results; the step checks it by itself as well. The core
//! is the source of the other constants of `krepi-abi`, and the test images are that
//! of the numbers that their programs pass.
//!
//! The step writes what each place must have, in the form of the committed code
//! and in the order of the source, and reports the first token that differs. So
//! a form that it does not know fails at its line, as another number does.
//!
//! It finds slips, not a change that is made to pass it: it reads names, and not
//! what a `use`, an alias, a macro or a `cfg` makes of them, nor which file a
//! module takes. It does not read `accept` or the code that uses a constant. It
//! misses a right of the core in another file than `capabilities.rs`, and one
//! there that is outside `impl Rights` and whose type is not written `Rights`.
//! It compares the `results`, the `rights` and the `errors` of an operation and
//! the mark `internal` of an error with no code. The host tests of `dispatch` run
//! `syscall`, `code` and the function of each component, whatever their text is;
//! the rest is left to review.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use proc_macro2::{Spacing, Span, TokenStream, TokenTree};
use serde::Deserialize;

use crate::check::Facts;
use crate::common::repo::Tree;

const INVENTORY: &str = "kernel/abi/inventory.toml";
/// The file of `syscall`, whose `match` is the dispatch table, and of the codes of the
/// outcomes.
const TABLE: &str = "kernel/src/dispatch.rs";
/// The file of `Status::code`, of `of_<component>` for each component and of
/// `of_outcome`.
const STATUSES: &str = "kernel/src/dispatch/status.rs";
/// The file of `krepi-abi`, which has nothing but constants.
const ABI: &str = "kernel/abi/src/lib.rs";
const RIGHTS: &str = "kernel/src/capabilities.rs";
const SEGMENTS: &str = "kernel/src/loader.rs";
/// The file of the most pages of one call on private memory.
const MEMORY: &str = "kernel/src/vm.rs";
/// The files of the public values: that of the positions of a wait set, and that of
/// the bit of a move.
const WAITS: &str = "kernel/src/waits.rs";
const MESSAGES: &str = "kernel/src/dispatch/messages.rs";
/// Those of the watchers of a process and of what `query` takes and gives.
const LIFECYCLE: &str = "kernel/src/lifecycle.rs";
const OBSERVING: &str = "kernel/src/lifecycle/observing.rs";
const FAULTS: &str = "kernel/src/lifecycle/faults.rs";
/// The file of the bits of a protection.
const PROTECTIONS: &str = "kernel/src/vm/checks.rs";
/// The file of the fixed slots of a new process and of the number of its grants.
const SLOTS: &str = "kernel/src/creation.rs";
/// The file of `class_of`, whose `match` gives the class of a number.
const CLASSES: &str = "kernel/src/creation/commit.rs";
const IMAGES: &str = "kernel/boards/qemu-virt/examples/el0/mod.rs";
/// The file of the numbers that only the images with a kernel root serve.
const KERNEL_IMAGES: &str = "kernel/boards/qemu-virt/examples/el0/kernel.rs";
const PROGRAMS: &str = "user/harness/src/lib.rs";

/// The published operations: the number, the version that added it and the
/// name. The inventory keeps each as it is and may have more. The change that
/// publishes an operation adds its row here; no change edits or removes one.
const PUBLISHED: [(u64, u64, &str); 31] = [
    (0x0001, 1, "yield"),
    (0x0002, 1, "sleep"),
    (0x0010, 1, "copy"),
    (0x0011, 1, "derive"),
    (0x0012, 1, "close"),
    (0x0013, 1, "revoke"),
    (0x0020, 1, "create_endpoint"),
    (0x0021, 1, "create_notification"),
    (0x0022, 1, "spawn_begin"),
    (0x0023, 1, "spawn_segment"),
    (0x0024, 1, "spawn_grant"),
    (0x0025, 1, "spawn_commit"),
    (0x0026, 1, "spawn_abort"),
    (0x0030, 1, "call"),
    (0x0031, 1, "receive"),
    (0x0032, 1, "reply"),
    (0x0040, 1, "signal"),
    (0x0041, 1, "wait"),
    (0x0042, 1, "wait_set_add"),
    (0x0043, 1, "wait_set_remove"),
    (0x0044, 1, "wait_set_wait"),
    (0x0050, 1, "reserve"),
    (0x0051, 1, "commit"),
    (0x0052, 1, "decommit"),
    (0x0053, 1, "mprotect"),
    (0x0054, 1, "release"),
    (0x0060, 1, "exit"),
    (0x0061, 1, "kill"),
    (0x0062, 1, "query"),
    (0x0063, 1, "reap"),
    (0x0064, 1, "watch"),
];

/// The values that no status takes, which the inventory keeps in its
/// `reserved_statuses`. No change edits or removes one.
const RESERVED: [u64; 1] = [12];

/// The arms of `stored`, each after the cause of its record, whose number is the `#`.
const RECORDS: [&str; 12] = [
    "DataTranslation: DataTranslation ( address ) => addressed ( # , 0x24 , address )",
    "DataPermission: DataPermission ( address ) => addressed ( # , 0x24 , address )",
    "InstructionTranslation: InstructionTranslation ( address ) => addressed ( # , 0x20 , address )",
    "InstructionPermission: InstructionPermission ( address ) => addressed ( # , 0x20 , address )",
    "Alignment: DataAlignment ( address ) => addressed ( # , 0x24 , address )",
    "Alignment: PcAlignment ( address ) => addressed ( # , 0x22 , address )",
    "Alignment: SpAlignment => classed ( # , 0x26 )",
    "Undefined: Undefined => classed ( # , 0x00 )",
    "TrappedAccess: TrappedAccess ( ec ) => classed ( # , ec )",
    "Breakpoint: Breakpoint => classed ( # , 0x3c )",
    "Other: Other ( ec ) => classed ( # , ec )",
    "Other: RefusedContext => Fault { cause : # , flags : 0 , ec : 0 , address : 0 , }",
];

/// The inventory, whose comments give the meaning of its fields.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Inventory {
    version: u64,
    reserved_statuses: Vec<u64>,
    status: Vec<Named>,
    class: Vec<Named>,
    process: Vec<Named>,
    value: Vec<Named>,
    error: Vec<Errors>,
    outcome: Vec<Outcome>,
    operation: Vec<Operation>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Named {
    name: String,
    value: u64,
}

/// Errors with their `status`, or the components of those that wrap one.
#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Errors {
    component: String,
    errors: Vec<String>,
    status: String,
    operation: Option<String>,
    internal: bool,
    wraps: BTreeMap<String, String>,
}

/// The status of an outcome of an operation.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Outcome {
    operation: String,
    outcome: String,
    status: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Operation {
    name: String,
    number: u64,
    since: u64,
    arguments: BTreeMap<String, String>,
    results: BTreeMap<String, String>,
    rights: BTreeMap<String, Vec<String>>,
    errors: Vec<String>,
}

/// The variant of the name `name`: `NoCapacity` for `NO_CAPACITY`.
fn variant(name: &str) -> String {
    let part = |part: Option<&str>| part.unwrap_or_default().to_lowercase();
    let word = |word: &str| part(word.get(..1)).to_uppercase() + &part(word.get(1..));
    name.split('_').map(word).collect()
}

/// The outcome of the name `name` in a pattern of the core.
fn pattern(name: &str) -> String {
    match name {
        "Success" => "Success ( _ )".into(),
        "Revoked" => "Revoked ( _ , _ )".into(),
        "StaleReference" | "LoanDepth" => format!("Refused ( DeliveryError :: {name} )"),
        _ => name.into(),
    }
}

/// A public value as the code writes it: one bit above the low 32 as a shift.
fn literal(value: u64) -> String {
    match value.is_power_of_two() && value >> 32 != 0 {
        true => format!("1 << {}", value.trailing_zeros()),
        false => value.to_string(),
    }
}

/// A token with its place, a file and a line, and the number of the groups in
/// brackets that it is in, the two brackets of a group not among them.
type Token = (String, String, usize);

/// Adds the tokens of `stream` in `file`, in `depth` groups; a mark such as `=>`
/// is one.
fn flatten(file: &str, stream: TokenStream, depth: usize, tokens: &mut Vec<Token>) {
    let at = |span: Span| format!("{file}:{}", span.start().line);
    let mut joint = false;
    for tree in stream {
        let text = tree.to_string();
        match &tree {
            TokenTree::Group(group) => {
                tokens.push((text[..1].into(), at(group.span_open()), depth));
                flatten(file, group.stream(), depth + 1, tokens);
                let close = text[text.len() - 1..].into();
                tokens.push((close, at(group.span_close()), depth));
            }
            _ if joint => tokens.last_mut().expect("the mark before").0 += &text,
            _ => tokens.push((text, at(tree.span()), depth)),
        }
        joint = matches!(&tree, TokenTree::Punct(mark) if mark.spacing() == Spacing::Joint);
    }
}

/// The tokens of `file` with one for its end. Its documentation becomes comments,
/// and which functions pass their request on is for the compiler.
fn source(tree: &Tree, file: &str) -> Result<Vec<Token>, String> {
    let text = tree.text(file).ok_or(format!("{file}: not a text"))?;
    let text = text.replace("///", "// ").replace("//!", "// ");
    let text = text.replace("(error, request)", "(error)");
    let stream = text.replace(", request: Request)", ")").parse();
    let stream = stream.map_err(|error| format!("{file}: {error}"))?;
    let mut tokens = Vec::new();
    flatten(file, stream, 0, &mut tokens);
    tokens.push(("<end>".into(), file.into(), 0));
    Ok(tokens)
}

/// The texts of `code`, separated by spaces.
fn words(code: &[Token]) -> String {
    Vec::from_iter(code.iter().map(|token| &*token.0)).join(" ")
}

/// What follows the tokens `asked`, separated by spaces, at the start of `code`,
/// or the first token that differs.
fn follow<'a>(code: &'a [Token], asked: &str) -> Result<&'a [Token], String> {
    let mut pairs = code.iter().zip(asked.split_whitespace());
    if let Some(((found, at, _), asked)) = pairs.find(|(found, asked)| found.0 != *asked) {
        return Err(format!("{at}: `{found}`, and its source has `{asked}`"));
    }
    match asked.split_whitespace().nth(code.len()) {
        Some(next) => Err(format!("a file ends, and its source has `{next}`")),
        None => Ok(&code[asked.split_whitespace().count()..]),
    }
}

/// What follows each place in `code` that has the tokens of `start`, with the
/// depth of the place.
fn after<'a>(code: &'a [Token], start: &str) -> Vec<(usize, &'a [Token])> {
    let start = Vec::from_iter(start.split(' '));
    let rests = (0..code.len()).map(|index| code[index..].split_at_checked(start.len()));
    let found = |(words, _): &(&[Token], _)| words.iter().map(|token| &token.0).eq(&start);
    let found = rests.flatten().filter(found);
    found.map(|(words, rest)| (words[0].2, rest)).collect()
}

/// What follows the one place in `code`, of `file`, that has those of `start`. It
/// is beside the first token of `code`, not in a group further in: an item that
/// a module or a macro has is not that of the file.
fn one<'a>(code: &'a [Token], file: &str, start: &str) -> Result<&'a [Token], String> {
    match after(code, start)[..] {
        [(depth, rest)] if depth == code[0].2 => Ok(rest),
        _ => Err(format!("{file}: not one `{start}` in its place")),
    }
}

/// The content of the one `impl` of the type `name` in `code`, of `file`.
fn own<'a>(code: &'a [Token], file: &str, name: &str) -> Result<&'a [Token], String> {
    let rest = one(code, file, &format!("impl {name} {{"))?;
    Ok(&rest[..rest.iter().take_while(|token| token.2 > 0).count()])
}

/// The value of the constant `name` of the type `u64` in `code`, of `file`.
fn constant(code: &[Token], file: &str, name: &str) -> Result<Token, String> {
    constant_of(code, file, name, "u64")
}

/// The same for a constant of the type `kind`.
fn constant_of(code: &[Token], file: &str, name: &str, kind: &str) -> Result<Token, String> {
    let rest = one(code, file, &format!("const {name}"))?;
    let rest = follow(rest, &format!(": {kind} ="))?;
    follow(&rest[1..], ";").map(|_| rest[0].clone())
}

/// Checks the dispatch table, the `match` of `syscall`.
fn table(code: &[Token], inventory: &Inventory) -> Result<(), String> {
    let mut arms = String::new();
    for row in &inventory.operation {
        let (used, call) = (row.arguments.len(), variant(&row.name));
        let fields = Vec::from_iter(row.arguments.values().cloned()).join(" , ");
        let take = |(i, name)| format!("let {name} = registers [ {i} ] ; ");
        let mut body = String::from_iter(row.arguments.values().enumerate().map(take));
        // A call that is too long for its line has a name.
        let named = !after(code, &format!("let call = Call :: {call}")).is_empty();
        if named {
            body += &format!("let call = Call :: {call} {{ {fields} , }} ;");
        }
        let body = match (used, named) {
            (0, _) => format!("accept ( registers , 0 , Call :: {call} ) ,"),
            (_, true) => format!("{{ {body} accept ( registers , {used} , call ) }}"),
            _ => format!(
                "{{ {body} accept ( registers , {used} , Call :: {call} {{ {fields} }} ) }}"
            ),
        };
        arms += &format!("( {} , {:#06x} ) => {body} ", row.since, row.number);
    }
    let refuse = "return Err ( Status ::";
    let asked = format!(
        "( immediate : u16 , registers : & [ u64 ; 9 ] ) -> Result < Call , Status > {{
        if immediate != 0 {{ {refuse} UnsupportedOperation ) ; }}
        if registers [ 7 ] != VERSION {{ {refuse} UnsupportedVersion ) ; }}
        match ( registers [ 7 ] , registers [ 8 ] ) {{
        {arms} _ => Err ( Status :: UnsupportedOperation ) , }} }}"
    );
    follow(one(code, TABLE, "fn syscall")?, &asked).map(drop)
}

/// Checks the codes of the outcomes: each field has that of the status which
/// `of_outcome` gives the outcome of its name.
fn codes(code: &[Token]) -> Result<(), String> {
    let fields = [
        ("success", "Success ( [ 0 ; VALUES ] )"),
        ("timeout", "Timeout"),
        ("peer_closed", "PeerClosed"),
        ("revoked", "Revoked ( EntryRef :: NONE , NO_POSITION )"),
        ("stale_reference", &pattern("StaleReference")),
        ("loan_depth", &pattern("LoanDepth")),
    ];
    let field =
        |(name, outcome)| format!("{name} : of_outcome ( Outcome :: {outcome} ) . code ( ) ,");
    let asked = format!(": Codes = Codes {{ {} }} ;", fields.map(field).join(" "));
    follow(one(code, TABLE, "const CODES")?, &asked).map(drop)
}

/// Checks the values of the statuses and the status of each error and outcome.
fn statuses(code: &[Token], inventory: &Inventory) -> Result<(), String> {
    let arm = |row: &Named| format!("Status :: {} => {} , ", variant(&row.name), row.value);
    let arms = String::from_iter(inventory.status.iter().map(arm));
    let function = one(own(code, STATUSES, "Status")?, STATUSES, "fn code")?;
    let asked = format!("( self ) -> u64 {{ match self {{ {arms} }} }}");
    follow(function, &asked)?;

    // The errors of each component, as in a pattern, with the bodies of their arms.
    let mut components = BTreeMap::<&str, BTreeMap<String, String>>::new();
    for row in &inventory.error {
        let bodies = components.entry(&row.component).or_default();
        for (error, other) in &row.wraps {
            let body = format!("of_{other} ( error )");
            bodies.insert(format!("{error} ( error )"), body);
        }
        let mut body = format!("Status :: {}", variant(&row.status));
        if let Some(operation) = &row.operation {
            body = format!("Request :: {} => {body} , ", variant(operation));
        }
        for error in &row.errors {
            *bodies.entry(error.clone()).or_default() += &body;
        }
    }
    // The end of a wait by a kill has a status, which no thread gets, and no row.
    let killed = ("Cancelled".into(), "Status :: InvalidState".into());
    let body = |row: &Outcome| format!("Status :: {}", variant(&row.status));
    let outcomes = inventory.outcome.iter();
    let outcomes = outcomes.map(|row| (pattern(&row.outcome), body(row)));
    let outcomes = outcomes.chain([killed]).collect();
    if components.insert("outcome", outcomes).is_some() {
        return Err(format!("{INVENTORY}: an error in the place of an outcome"));
    }
    for (_, function) in after(code, "fn") {
        let name = &function[0].0;
        if let Some(component) = name.strip_prefix("of_") {
            one(code, STATUSES, &format!("fn {name}"))?;
            let bodies = components.remove(component).unwrap_or_default();
            one_match(&function[1..], bodies)?;
        }
    }
    let left = components.keys().next();
    let left = left.map(|name| format!("{STATUSES}: no function of_{name}"));
    left.map_or(Ok(()), Err)
}

/// Checks the classes of the core and what it fixes in a new process, where the
/// number of the grants is a `usize`.
fn processes(tree: &Tree, inventory: &Inventory) -> Result<(), String> {
    let arm = |row: &Named| format!("{} => Ok ( Class :: {} ) , ", row.value, variant(&row.name));
    let arms = String::from_iter(inventory.class.iter().map(arm));
    let asked = format!(
        "( number : u64 ) -> Result < Class , CreationError > {{ match number {{
        {arms} _ => Err ( CreationError :: InvalidClass ) , }} }}"
    );
    let classes = source(tree, CLASSES)?;
    follow(one(&classes, CLASSES, "fn class_of")?, &asked)?;
    let creation = source(tree, SLOTS)?;
    for Named { name, value } in &inventory.process {
        let kind = match &**name {
            "SPAWN_GRANTS" => "usize",
            _ => "u64",
        };
        let core = constant_of(&creation, SLOTS, name, kind)?;
        follow(&[core], &value.to_string())?;
    }
    Ok(())
}

/// Checks the public values of the core: each is a constant, or in an arm of a `match`
/// whose arms are all compared. What carries a value from there on is not read.
fn values(tree: &Tree, inventory: &Inventory) -> Result<(), String> {
    let mut arms = BTreeMap::<&str, BTreeMap<String, String>>::new();
    for Named { name, value } in &inventory.value {
        let (family, own) = name.split_once('_').unwrap_or_default();
        let (file, name, kind) = match (family, own) {
            ("WAIT", _) => (WAITS, &**name, "usize"),
            ("WATCH", _) => (LIFECYCLE, &**name, "usize"),
            ("QUERY", "FAULT") => (OBSERVING, "SELECTOR_MAX", "u64"),
            ("FAULT", _) => (FAULTS, own, "u8"),
            ("QUERY" | "STATE" | "REASON" | "CAUSE", _) => {
                let arms = arms.entry(family).or_default();
                arms.insert(variant(own), value.to_string());
                continue;
            }
            _ => (MESSAGES, &**name, "u64"),
        };
        let asked = format!(": {kind} = {} ;", literal(*value));
        let code = source(tree, file)?;
        follow(one(&code, file, &format!("const {name}"))?, &asked)?;
    }
    let mut arms = |family: &str| arms.remove(family).unwrap_or_default();
    // Of the two selectors, that of the fault is the largest and that of the state is here.
    let code = source(tree, OBSERVING)?;
    let state = String::from_iter(arms("QUERY").into_values());
    let asked = format!("if selector == {state} {{ let cpu = cpu_time (");
    if after(&code, &asked).len() != 1 {
        return Err(format!("{OBSERVING}: not one `{asked}`"));
    }
    one_match(one(&code, OBSERVING, "fn state_value")?, arms("STATE"))?;
    one_match(one(&code, OBSERVING, "fn reason_value")?, arms("REASON"))?;
    // A cause that no record has stays, as a pattern without an arm.
    let causes = arms("CAUSE");
    let mut records = causes.clone();
    for (cause, arm) in RECORDS.iter().filter_map(|row| row.split_once(": ")) {
        if let (Some(number), Some((record, body))) = (causes.get(cause), arm.split_once(" => ")) {
            records.remove(cause);
            records.insert(record.into(), body.replace('#', number));
        }
    }
    let code = source(tree, FAULTS)?;
    one_match(one(&code, FAULTS, "fn stored")?, records)
}

/// Checks that `function`, from its parameter on, is one `match` on that and nothing
/// else, with the arms of `bodies`, in any order and with any patterns together. A
/// pattern names the type of the parameter; that of the result is for the compiler.
fn one_match(function: &[Token], mut bodies: BTreeMap<String, String>) -> Result<(), String> {
    let value = &function[1].0;
    let code = follow(function, &format!("( {value} :"))?;
    let (kind, code) = code.split_at(code.iter().take_while(|t| t.0 != ")").count());
    let kind = words(kind) + " :: ";
    let code = follow(code, ") ->")?;
    let mut code = follow(&code[1..], &format!("{{ match {value} {{"))?;
    while code[0].0 != "}" {
        let (patterns, body) = code.split_at(code.iter().take_while(|t| t.0 != "=>").count());
        let body = follow(body, "=>")?;
        for pattern in patterns.split(|token| token.0 == "|") {
            let at = &pattern.first().unwrap_or(&code[0]).1;
            let words = words(pattern);
            let asked = words.strip_prefix(&kind);
            let asked = asked.and_then(|error| bodies.remove(error));
            let mut asked = asked.ok_or(format!("{at}: `{words}` has no row"))?;
            if asked.starts_with("Request") {
                asked = format!("match request {{ {asked} }}");
            }
            code = match body[0].0 == "{" {
                true => follow(body, &format!("{{ {asked} }}"))?,
                false => follow(body, &format!("{asked} ,"))?,
            };
        }
    }
    follow(code, "} }")?;
    let left = bodies.keys().next();
    let left = left.map(|error| format!("{}: no arm for `{error}`", function[0].1));
    left.map_or(Ok(()), Err)
}

/// Checks `krepi-abi`. Its constants that the inventory does not have are the
/// rights of the core, those that its loader has for a segment, and those that its
/// module `vm` has for the bits of a protection and the pages of a call.
fn constants(tree: &Tree, code: &[Token], inventory: &Inventory) -> Result<(), String> {
    let of = |name: &str, value: &str| format!("pub const {name} : u64 = {value} ; ");
    let (mut operations, mut rights) = <(String, String)>::default();
    for Operation { name, number, .. } in &inventory.operation {
        operations += &of(&name.to_uppercase(), &format!("{number:#06x}"));
    }
    let row = |row: &Named| of(&row.name, &row.value.to_string());
    let statuses = String::from_iter(inventory.status.iter().map(row));
    let classes = String::from_iter(inventory.class.iter().map(row));
    let slots = String::from_iter(inventory.process.iter().map(row));
    // Every constant of `impl Rights` is a right, and no other constant is.
    let core = source(tree, RIGHTS)?;
    let named = after(own(&core, RIGHTS, "Rights")?, "const");
    for (_, rest) in &named {
        let value = follow(&rest[1..], ": Rights = Rights (")?;
        follow(&value[1..], ") ;")?;
        rights += &of(&rest[0].0, &value[0].0);
    }
    let all = after(&core, "const").into_iter();
    let all = all.filter(|(_, rest)| words(&rest[1..3]) == ": Rights");
    if all.count() != named.len() {
        return Err(format!("{RIGHTS}: a right outside `impl Rights`"));
    }
    let loader = source(tree, SEGMENTS)?;
    let segment = |name| Ok(of(name, &constant(&loader, SEGMENTS, name)?.0));
    let names = ["READ", "READ_EXECUTE", "READ_WRITE"].into_iter();
    let access = names.map(segment).collect::<Result<String, String>>()?;
    let checks = source(tree, PROTECTIONS)?;
    let bit = |name| Ok(of(name, &constant(&checks, PROTECTIONS, name)?.0));
    let bits = ["READ", "WRITE", "EXECUTE"].into_iter().map(bit);
    let bits = bits.collect::<Result<String, String>>()?;
    let pages = constant(&source(tree, MEMORY)?, MEMORY, "MAX_CALL_PAGES")?.0;
    let first = of("VERSION", &inventory.version.to_string()) + &segment("IMAGE_BASE")? + &slots;
    let public = inventory.value.iter();
    let public = public.map(|row| of(&row.name, &literal(row.value)));
    let first = first + &of("MAX_CALL_PAGES", &pages) + &String::from_iter(public);
    let asked = format!(
        "#! [ no_std ] {first} pub mod operation {{ {operations} }} pub mod status {{ {statuses} }}
        pub mod class {{ {classes} }}
        pub mod segment {{ {access} }} pub mod protection {{ {bits} }}
        pub mod right {{ {rights} }} <end>"
    );
    follow(code, &asked).map(drop)
}

/// Checks the version elsewhere, and the diagnostic numbers of the programs.
fn versions(tree: &Tree, inventory: &Inventory) -> Result<(), String> {
    let value = |file, name| constant(&source(tree, file)?, file, name);
    for file in [TABLE, IMAGES, PROGRAMS] {
        follow(&[value(file, "VERSION")?], &inventory.version.to_string())?;
    }
    for name in ["CHECK", "FINISH"] {
        follow(&[value(PROGRAMS, name)?], &value(IMAGES, name)?.0)?;
    }
    for name in [
        "STATE", "COUNTS", "ARM", "FAULT", "HOLD", "HELD", "LAST", "WATCH", "STEP", "SPOIL",
        "WORD", "DEPTH", "MARK", "SETTLED",
    ] {
        follow(&[value(PROGRAMS, name)?], &value(KERNEL_IMAGES, name)?.0)?;
    }
    Ok(())
}

/// The problems of the inventory by itself. `abi` are the tokens of `krepi-abi`,
/// which names the rights.
fn problems(inventory: &Inventory, abi: &[Token]) -> Vec<String> {
    let mut problems = Vec::new();
    let mut check = |holds: bool, problem: String| {
        problems.extend((!holds).then(|| format!("{INVENTORY}: {problem}")));
    };
    // What one row alone may have, and what the row of an operation may name.
    let status = |status: &u64| format!("the status {status}");
    let mut names = Vec::from_iter(inventory.reserved_statuses.iter().map(status));
    let rights = after(abi, "pub mod right {").into_iter();
    let rights = rights.flat_map(|(_, rest)| after(rest, "const"));
    let rights = BTreeSet::from_iter(rights.map(|(_, right)| right[0].0.clone()));
    let mut given = BTreeSet::new();
    let values = inventory.value.iter();
    names.extend(values.map(|row| format!("the value {}", row.name)));
    for (kind, rows) in [("status", &inventory.status), ("class", &inventory.class)] {
        for Named { name, value } in rows {
            names.extend([format!("the {kind} {name}"), format!("the {kind} {value}")]);
        }
    }
    for row in &inventory.error {
        let defined = names.contains(&format!("the status {}", row.status));
        let of = row.operation.iter().map(|name| format!(" of {name}"));
        let of = String::from_iter(of);
        for error in row.errors.iter().chain(row.wraps.keys()) {
            let name = format!("{}.{error}{of}", row.component);
            let problem = format!("{name} has neither a defined status nor `wraps`");
            check(defined == row.wraps.is_empty(), problem);
            names.push(format!("the error {name}"));
            given.extend((defined && !row.internal).then_some(name));
        }
        // A row has `errors` with what is theirs, or `wraps` alone.
        let bare = row.status.is_empty() && of.is_empty() && !row.internal;
        let holds = row.errors.is_empty() != row.wraps.is_empty() && (bare || row.wraps.is_empty());
        check(holds, format!("{}: a row of neither kind", row.component));
    }
    let mut ends = BTreeMap::new();
    for row in &inventory.outcome {
        let (name, status) = (format!("{} of {}", row.outcome, row.operation), &row.status);
        let defined = names.contains(&format!("the status {status}"));
        check(defined, format!("{name} has no defined status"));
        let mut operations = inventory.operation.iter();
        let used = operations.any(|other| other.name == row.operation);
        check(used, format!("{name}: no such operation"));
        let gets = row.outcome != "Cancelled";
        check(gets, format!("{name}: no thread gets this outcome"));
        let same = *ends.entry(&row.outcome).or_insert(status) == status;
        check(same, format!("{name} has another status than before"));
        names.push(format!("the outcome {name}"));
    }
    for row in &inventory.operation {
        let (name, number) = (&row.name, format!("{:#06x}", row.number));
        names.push(format!("the operation {name}"));
        names.push(format!("the operation {number}"));
        let production = (1..=0x7FFF).contains(&row.number);
        check(production, format!("{name}: {number} is above 0x7fff or 0"));
        let since = (1..=inventory.version).contains(&row.since);
        check(since, format!("{name}: no version {}", row.since));
        for (first, given) in [(0, &row.arguments), (1, &row.results)] {
            let mut registers = given.keys().zip(first..);
            let holds = registers.all(|(name, i)| i < 6 && *name == format!("x{i}"));
            check(holds, format!("{name}: a register not from x{first} on"));
        }
        let argument = |used: &String| row.arguments.values().any(|name| name == used);
        for used in row.rights.keys() {
            check(argument(used), format!("{name}: {used} is no argument"));
        }
        for used in row.rights.values().flatten() {
            let holds = argument(used) || rights.contains(used);
            check(holds, format!("{name}: {used} is no right or argument"));
        }
        for used in &row.errors {
            let holds = given.contains(&format!("{used} of {name}")) || given.contains(used);
            check(holds, format!("{name}: {used} is no error for a program"));
        }
    }
    names.sort();
    for pair in names.windows(2) {
        check(pair[0] != pair[1], format!("{} is there twice", pair[0]));
    }
    let few = inventory.operation.len() <= 40;
    check(few, "more than 40 operations".into());
    for value in RESERVED {
        let holds = inventory.reserved_statuses.contains(&value);
        check(holds, format!("the status {value} is not reserved"));
    }
    for (number, since, name) in PUBLISHED {
        let row = |row: &Operation| (row.number, row.since, &*row.name) == (number, since, name);
        let problem = format!("{number:#06x} is published as {name} since {since}");
        check(inventory.operation.iter().any(row), problem);
    }
    problems
}

/// The number of operations in `tree`, or the problems of the inventory and the
/// first one of each place.
fn check(tree: &Tree) -> Result<usize, String> {
    let text = tree.text(INVENTORY).unwrap_or_default();
    let inventory = toml::from_str::<Inventory>(text);
    let inventory = inventory.map_err(|error| format!("{INVENTORY}: {error}"))?;
    let abi = source(tree, ABI)?;
    let mut problems = problems(&inventory, &abi);
    let core = source(tree, TABLE)?;
    let places = [
        table(&core, &inventory),
        codes(&core),
        statuses(&source(tree, STATUSES)?, &inventory),
        processes(tree, &inventory),
        values(tree, &inventory),
        constants(tree, &abi, &inventory),
        versions(tree, &inventory),
    ];
    problems.extend(places.into_iter().filter_map(Result::err));
    let (operations, problems) = (inventory.operation.len(), problems.join("\n"));
    problems.is_empty().then_some(operations).ok_or(problems)
}

/// The `abi` step in `root`.
pub fn run(root: &Path, facts: &mut Facts) -> Result<(), String> {
    let operations = check(&Tree::load(root)?)?;
    println!("abi: {operations} operations");
    facts.push(("operations".to_string(), operations.to_string()));
    Ok(())
}

#[cfg(test)]
mod tests;
