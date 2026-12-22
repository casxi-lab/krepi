//! The sources of the core that may reach the words of an entry, read as
//! text: the modules other than `objects` and `capabilities` name none of
//! the functions by which a write set replaces a copy or a count changes in
//! place, and no word of an entry. The compiler cannot refuse this: the
//! objects component keeps the entries without a meaning and `capabilities`
//! gives them theirs, so what lies between the two is visible in the whole
//! crate.
//!
//! Feature: krepi.kernel.capabilities

use super::*;
use std::path::Path;
use std::string::{String, ToString};

/// The names that only the two modules use, each as the tokens of its use: a
/// method call or a path of its type, the field, or the type of an entry.
const NAMES: [&[&str]; 8] = [
    &["set_entry"],
    &["set_capability_count"],
    &[".", "set_record"],
    &["WriteSet", ":", ":", "set_record"],
    &[".", "entries", "("],
    &["ObjectTable", ":", ":", "entries"],
    &[".", "words"],
    &["CapabilityEntry"],
];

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
    let (own, others): (Vec<_>, Vec<_>) = found.into_iter().partition(|(path, _)| {
        let module = path.split(['/', '.']).next();
        ["objects", "capabilities"].map(Some).contains(&module)
    });
    // The sources of every other module, such as these two, were read.
    for path in ["lib.rs", "ledger/copies.rs", "scheduler/copies.rs"] {
        assert!(others.iter().any(|(other, _)| other == path), "{path}");
    }
    for (path, text) in &others {
        let tokens = tokens_of(path, text);
        for name in NAMES {
            assert!(!names(&tokens, name), "{path} names {}", name.concat());
        }
    }
    // The names are those of the two modules, so a new name is not missed.
    let mut tokens_of_own = Vec::new();
    for (path, text) in &own {
        tokens_of_own.extend(tokens_of(path, text));
    }
    for function in ["set_entry", "set_capability_count", "set_record", "entries"] {
        assert!(names(&tokens_of_own, &["fn", function]), "{function}");
        assert!(names(&tokens_of_own, &[".", function, "("]), "{function}");
    }
    assert!(names(&tokens_of_own, &["pub", "(", "crate", ")", "words"]));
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
