//! The sources of the core that may reach the words of an entry, read as
//! text: the modules other than `objects` and `capabilities` name none of
//! the functions by which a write set replaces a copy or a count changes in
//! place, and no word of an entry, except that `creation`, `lifecycle` and `vm`
//! replace the copy of a quota record, `creation` for the limits and the charges
//! of a new process, `lifecycle` for what a process that ends gives back and `vm`
//! for the charge and the credits of the pages of a process.
//! The compiler cannot refuse this: the
//! objects component keeps the entries without a meaning and `capabilities`
//! gives them theirs, so what lies between the two is visible in the whole
//! crate. A rename of the two types, a path to one of the functions through any
//! type and a macro, which would hide a name, are refused as well.
//!
//! The search does not see what a new function of the two modules passes on for
//! its caller, nor production code in a file that it does not read, such as one
//! with the name `tests`. These are left to review. One more test reads the same
//! sources for the names of `lifecycle`. It does not see what `lifecycle` itself
//! gives its callers in another way, such as a method of its record or of the kernel
//! root, which is left to review as well.
//!
//! Feature: krepi.kernel.capabilities

use super::*;
use std::path::Path;
use std::string::{String, ToString};

/// The names that only the two modules use, `set_record` also those of [`RECORDS`],
/// each as the tokens of its use: a
/// method call or a path of its type, the field, or the type of an entry; and
/// what would hide one of them.
const NAMES: [&[&str]; 10] = [
    &["set_entry"],
    &["set_capability_count"],
    &[".", "set_record"],
    &["WriteSet", ":", ":", "set_record"],
    &[".", "entries", "("],
    &[":", ":", "entries"],
    &[".", "words"],
    &["CapabilityEntry"],
    // A type under another name.
    &["WriteSet", "as"],
    &["ObjectTable", "as"],
];

/// The name by which a source defines a macro. No production source has it, the
/// two modules among them: a use of the macro elsewhere would show no name.
const MACRO: &[&str] = &["macro_rules"];

/// The one of the names that the modules of `RECORDS` use as well: the method call
/// that replaces the copy of a quota record.
const OF_RECORDS: &[&str] = NAMES[2];

/// The modules that charge or credit a quota record in the copies of a write set.
const RECORDS: [&str; 3] = ["creation", "lifecycle", "vm"];

/// The tokens of a source without its comments and its literals: each
/// identifier or number, and each other character that is not a space. It
/// refuses, by its name, what would hide code from it: a nested comment, a
/// raw literal and a raw identifier.
fn tokens(source: &str) -> Result<Vec<String>, &'static str> {
    let mut tokens: Vec<String> = Vec::new();
    let mut rest = source;
    while let Some(first) = rest.chars().next() {
        let length = if rest.starts_with("//") {
            rest.find('\n').unwrap_or(rest.len())
        } else if let Some(comment) = rest.strip_prefix("/*") {
            let end = comment.find("*/").expect("the end of a comment");
            if comment[..end].contains("/*") {
                return Err("a nested comment");
            }
            end + 4
        } else if first == '"' {
            let mut characters = rest.char_indices().skip(1);
            loop {
                match characters.next().expect("the end of a string") {
                    (_, '\\') => _ = characters.next(),
                    (at, '"') => break at + 1,
                    _ => (),
                }
            }
        } else if rest.starts_with("'\"'") || rest.starts_with("'\\\"'") {
            rest[1..].find("'").map_or(rest.len(), |end| end + 2)
        } else if first.is_alphanumeric() || first == '_' {
            let named = |c: char| c.is_alphanumeric() || c == '_';
            let end = rest.find(|c| !named(c)).unwrap_or(rest.len());
            let raw = ["r", "br", "cr"].contains(&&rest[..end]);
            if raw && rest[end..].trim_start_matches('#').starts_with('"') {
                return Err("a raw literal");
            }
            if raw && rest[end..].starts_with('#') {
                return Err("a raw identifier");
            }
            tokens.push(rest[..end].to_string());
            end
        } else {
            if !first.is_whitespace() {
                tokens.push(first.to_string());
            }
            first.len_utf8()
        };
        rest = &rest[length..];
    }
    Ok(tokens)
}

/// The tokens of a source of the module at the path.
fn tokens_of(path: &str, text: &str) -> Vec<String> {
    tokens(text).unwrap_or_else(|refused| panic!("{path} holds {refused}"))
}

/// Whether the tokens hold the name.
fn names(tokens: &[String], name: &[&str]) -> bool {
    tokens.windows(name.len()).any(|window| window == name)
}

/// The module of the source at the path below `kernel/src`.
fn module(path: &str) -> &str {
    path.split(['/', '.']).next().expect("a module")
}

/// The first of the names that the source at the path, of a module other than
/// the two, holds and may not use.
fn refused(path: &str, tokens: &[String]) -> Option<String> {
    let allowed = |name| RECORDS.contains(&module(path)) && name == OF_RECORDS;
    let mut used = NAMES.into_iter().filter(|name| names(tokens, name));
    // A path through any type, such as `Self`, an alias or `<T as Trait>::Type`. The
    // ledger and the scheduler have functions of this name in modules `copies`.
    let foreign = |w: &[String]| w[0] != "copies" && w[1..] == [":", ":", "set_record"];
    if tokens.windows(4).any(foreign) {
        return Some("::set_record".to_string());
    }
    used.find(|name| !allowed(*name)).map(|name| name.concat())
}

/// The production sources below the directory: every Rust file but a test
/// module, by its path below `kernel/src`.
fn sources(root: &Path, below: &str, found: &mut Vec<(String, String)>) {
    for entry in std::fs::read_dir(root.join(below)).expect("a directory") {
        let entry = entry.expect("an entry of a directory");
        let name = entry.file_name().into_string().expect("a name in UTF-8");
        let path = std::format!("{below}{name}");
        if entry.file_type().expect("a type").is_dir() {
            if name != "tests" {
                sources(root, &std::format!("{path}/"), found);
            }
        } else if name.ends_with(".rs") && name != "tests.rs" {
            let text = std::fs::read_to_string(entry.path()).expect("a source");
            found.push((path, text));
        }
    }
}

#[test]
fn only_objects_and_capabilities_reach_the_words_and_the_counts() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut found = Vec::new();
    sources(&root, "", &mut found);
    let (own, others): (Vec<_>, Vec<_>) = found
        .into_iter()
        .partition(|(path, _)| ["objects", "capabilities"].contains(&module(path)));
    // The sources of every other module, such as these, were read.
    for path in [
        "lib.rs",
        "ledger/copies.rs",
        "scheduler/copies.rs",
        "creation/root.rs",
        "vm/operations.rs",
    ] {
        assert!(others.iter().any(|(other, _)| other == path), "{path}");
    }
    for (path, text) in &others {
        assert_eq!(refused(path, &tokens_of(path, text)), None, "{path}");
    }
    // The names are those of the two modules, so a new name is not missed.
    let mut tokens_of_own = Vec::new();
    for (path, text) in &own {
        tokens_of_own.extend(tokens_of(path, text));
    }
    for (path, text) in own.iter().chain(&others) {
        assert!(!names(&tokens_of(path, text), MACRO), "{path}");
    }
    for function in ["set_entry", "set_capability_count", "set_record", "entries"] {
        assert!(names(&tokens_of_own, &["fn", function]), "{function}");
        assert!(names(&tokens_of_own, &[".", function, "("]), "{function}");
    }
    assert!(names(&tokens_of_own, &["pub", "(", "crate", ")", "words"]));
}

/// The other modules use exactly the names of `lifecycle` in the list below, so a new use
/// of one shows here. `destroy_step` is never one of them: it takes a process without the
/// handle and the right that `kill` checks, and only the host tests and the proof target
/// call it. Nor does `lifecycle` have a `pub` item, which another crate could reach. The
/// test above refuses a macro in every source.
#[test]
fn the_other_modules_use_the_listed_names_of_lifecycle_and_not_destroy_step() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut found = Vec::new();
    sources(&root, "", &mut found);
    let mut named = std::collections::BTreeSet::new();
    for (path, text) in &found {
        let tokens = tokens_of(path, text);
        if module(path) == "lifecycle" {
            let public = |w: &[String]| w[0] == "pub" && w[1] != "(";
            assert!(!tokens.windows(2).any(public), "{path}");
            continue;
        }
        assert!(!names(&tokens, &["lifecycle", "as"]), "{path}");
        let paths = tokens
            .windows(4)
            .filter(|w| w[..3] == ["lifecycle", ":", ":"]);
        named.extend(paths.map(|w| w[3].clone()));
    }
    assert!(!named.contains("destroy_step"));
    assert_eq!(
        Vec::from_iter(named),
        [
            "FaultRecord",
            "LifecycleError",
            "Record",
            "Status",
            "Step",
            "acknowledge",
            "chain_end",
            "end_pause",
            "exit",
            "fault",
            "fault_record",
            "init",
            "is_alive",
            "kill",
            "query",
            "reap",
            "refused",
            "watch"
        ]
    );
}

/// `creation`, `lifecycle` and `vm` may replace the copy of a quota record by the method
/// call, and may use no other name; no other module may use that one either.
#[test]
fn only_creation_lifecycle_and_vm_may_replace_a_record() {
    let refused = |path: &str, source: &str| {
        let tokens = tokens(source).expect("no refusal");
        refused(path, &tokens)
    };
    let record = "buffer.set_record(key, r)";
    for path in [
        "creation.rs",
        "creation/root.rs",
        "lifecycle.rs",
        "lifecycle/reaping.rs",
        "vm.rs",
        "vm/operations.rs",
    ] {
        assert_eq!(refused(path, record), None, "{path}");
        for source in [
            "b.set_entry(p, s, e)",
            "t.set_capability_count(p, s, n)",
            "WriteSet::set_record(b, key, r)",
            "t.entries()",
            "ObjectTable::entries(t)",
            "e.words",
            "CapabilityEntry",
        ] {
            let both = std::format!("{record}; {source}");
            assert!(refused(path, &both).is_some(), "{path}: {source}");
        }
    }
    for path in [
        "lib.rs",
        "ledger/creation.rs",
        "creations.rs",
        "waits.rs",
        "ledger/vm.rs",
        "vms.rs",
        "ledger/lifecycle.rs",
        "lifecycles.rs",
    ] {
        assert_eq!(refused(path, record).as_deref(), Some(".set_record"));
    }
}

#[test]
fn a_name_is_found_in_the_code_alone() {
    let tokens = |source| tokens(source).expect("no refusal");
    let hidden = "// a.words\n/* a.words */ let s = \"\\\"a.words\"; let c = '\"'; a.wordsize";
    assert!(!names(&tokens(hidden), &[".", "words"]));
    for shown in [
        "a\n    .words[0]",
        "'\"'; a.words",
        "/* */a.words",
        "\"\"; a.words",
        "\"\u{e9}\"; a.words",
    ] {
        assert!(names(&tokens(shown), &[".", "words"]), "{shown}");
    }
    assert!(!names(&tokens("copies::set_record(l, 1, r)"), NAMES[2]));
    for shown in [
        "buffer.set_record(key, r)",
        "WriteSet::set_record(b, key, r)",
        "CapabilityEntry { words: w }",
    ] {
        assert!(
            NAMES.iter().any(|name| names(&tokens(shown), name)),
            "{shown}"
        );
    }
}

/// The three ways around a name: a type under another name, a path through another
/// type and a macro. A path of the scheduler or of the ledger to their own
/// functions, a comparison and a conversion of a value are none.
#[test]
fn a_name_behind_another_is_refused() {
    let tokens = |source| tokens(source).expect("no refusal");
    for (name, source) in [
        ("WriteSetas", "use crate::objects::WriteSet as W;"),
        ("ObjectTableas", "use objects::{ObjectTable as T, Pool};"),
        ("::set_record", "<WriteSet>::set_record(b, key, r)"),
        ("::set_record", "Self::set_record(self, key, r)"),
        ("::set_record", "<T as Of>::Set::set_record(b, key, r)"),
        ("::entries", "<ObjectTable>::entries(t)"),
        ("::entries", "ObjectTable::<'_>::entries(t)"),
        ("::entries", "Self::entries(t)"),
    ] {
        let found = refused("vm.rs", &tokens(source));
        assert_eq!(found.as_deref(), Some(name), "{source}");
    }
    let source = "macro_rules! put { ($b:expr, $f:ident) => { $b.$f(key, r) } }";
    assert!(names(&tokens(source), MACRO));
    let source = "copies::set_record(l, 1, r); a > entries; WriteSet::empty(); slot as usize";
    assert_eq!(refused("vm.rs", &tokens(source)), None);
}

/// Each source that the search cannot read is refused by its own name, and
/// the identifiers and comments beside them are read.
#[test]
fn a_source_that_hides_code_is_refused() {
    for (refused, sources) in [
        (
            "a nested comment",
            &["/* /* */ a.words */", "/*/**/*/ a.words"][..],
        ),
        (
            "a raw literal",
            &["r\"\\\"; a.words", "r#\"\"#", "br\"\"", "cr##\"\"##"],
        ),
        ("a raw identifier", &["a.r#words", "r#set_entry(b)"]),
    ] {
        for source in sources {
            assert_eq!(tokens(source), Err(refused), "{source}");
        }
    }
    for read in [
        "/*/ a */ b",
        "/* a * / b */ r.a",
        "br - \"#\"",
        "bar#",
        "r = '#'",
    ] {
        assert!(tokens(read).is_ok(), "{read}");
    }
}
