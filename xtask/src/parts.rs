//! The direction of the references between the parts of xtask: the common
//! library names only itself, the proof gate only the common library and
//! itself, and what is of krepi alone those two and itself, no command. The
//! commands may name every part.
//!
//! The check follows the `mod` declarations from `main.rs` and reads every
//! token of a part, test code and macro bodies included. It resolves each
//! path that starts at `crate`, `super` or `self`, through inline modules,
//! groups, renames and globs. It refuses a path that it cannot resolve and
//! the usual ways out of a part that it would not see, such as `#[path]`,
//! `include!` or `extern crate`. It does not see where `super` leads in a
//! macro called at another depth than that of its definition, a dependency
//! that `Cargo.toml` renames, a macro that a repetition names, as in
//! `$($m)*!(..)`, a path in an attribute that starts at `self`, is a raw
//! string or stands inside a bound, or the links of documentation comments.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};

/// Each part, by the module at the crate root that holds it, with the modules
/// at the crate root that it may name.
const PARTS: [(&str, &[&str]); 3] = [
    ("common", &["common"]),
    ("formal", &["common", "formal"]),
    ("krepi", &["common", "formal", "krepi"]),
];

/// The names of krepi alone, which only a part that may name `krepi` has: the
/// crate of this repository that xtask depends on and the constants of
/// `krepi/workspace.rs`.
const KREPI: [&str; 5] = ["krepi_tools", "KERNEL", "KERNEL_PACKAGE", "USER", "ABI"];

/// The sources by their paths below `xtask/src`.
type Sources = BTreeMap<String, String>;

/// A token with its line. The delimiters of a group are tokens of their own,
/// and `::` is one token.
type Token = (String, usize);

fn flatten(stream: TokenStream, tokens: &mut Vec<Token>) {
    let mut stream = stream.into_iter().peekable();
    while let Some(tree) = stream.next() {
        let line = tree.span().start().line;
        match tree {
            TokenTree::Group(group) => {
                let (open, close) = match group.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::None => ("", ""),
                };
                tokens.push((open.into(), line));
                flatten(group.stream(), tokens);
                tokens.push((close.into(), group.span_close().start().line));
            }
            TokenTree::Punct(first) if first.as_char() == ':' => {
                let joint = first.spacing() == Spacing::Joint;
                let second =
                    |next: &TokenTree| matches!(next, TokenTree::Punct(p) if p.as_char() == ':');
                let double = joint && stream.next_if(second).is_some();
                tokens.push((if double { "::" } else { ":" }.into(), line));
            }
            TokenTree::Ident(ident) => {
                let name = ident.to_string();
                tokens.push((name.trim_start_matches("r#").into(), line));
            }
            tree => tokens.push((tree.to_string(), line)),
        }
    }
}

/// The path `path` below the directory `dir`, either of which may be empty.
fn join(dir: &str, path: &str) -> String {
    format!("{dir}/{path}").trim_matches('/').into()
}

struct Scan<'a> {
    sources: &'a Sources,
    reached: BTreeSet<String>,
    problems: Vec<String>,
}

impl Scan<'_> {
    /// Reads `file`, the module `module`, and the files of its modules.
    fn file(&mut self, file: &str, module: &[String]) {
        let Some(text) = self.sources.get(file) else {
            return self.problems.push(format!("{file}: no such source"));
        };
        self.reached.insert(file.into());
        let stream: TokenStream = match text.parse() {
            Ok(stream) => stream,
            Err(error) => return self.problems.push(format!("{file}: {error}")),
        };
        let mut tokens = Vec::new();
        flatten(stream, &mut tokens);
        let at = |i: usize| tokens.get(i).map_or("", |token| token.0.as_str());
        let part = PARTS
            .iter()
            .find(|(name, _)| module.first().is_some_and(|m| m == name));
        let parent = file.rsplit_once('/').map_or("", |(dir, _)| dir);
        let below = match file.rsplit('/').next() {
            Some("main.rs" | "mod.rs") => parent,
            _ => file.trim_end_matches(".rs"),
        };
        // The module at the token, and for each open delimiter whether it is
        // that of an inline module.
        let (mut here, mut open) = (module.to_vec(), Vec::new());
        let mut i = 0;
        while i < tokens.len() {
            let (token, line) = &tokens[i];
            let (before, after) = (at(i.wrapping_sub(1)), at(i + 1));
            let refused = match token.as_str() {
                // A second name of the crate, of a macro or of a file.
                "cfg_attr" | "macro_use" => true,
                "extern" => after == "crate",
                "include" => ["!", "as"].contains(&after),
                "path" => before == "[" && after == "=",
                // A macro that every module sees, and what a macro can put
                // elsewhere: a module in its body or call, a lone `super`.
                "macro_rules" => module.is_empty(),
                "mod" => open.last() == Some(&false),
                "super" => after != "::",
                // A macro under a name that the caller gives, as `$m!(..)`.
                "$" => at(i + 2) == "!" && at(i + 3) != "=",
                // A path in an attribute, as in `#[serde(with = "crate::x")]`.
                "=" if part.is_some() && ["(", ","].contains(&at(i.wrapping_sub(2))) => {
                    after.starts_with("\"crate::") || after.starts_with("\"super::")
                }
                _ => false,
            };
            if refused {
                self.problems
                    .push(format!("{file}:{line}: `{token} {after}` is not followed"));
            }
            let mut next = i + 1;
            match token.as_str() {
                "mod" if at(i + 2) == "{" => {
                    here.push(at(i + 1).into());
                    open.push(true);
                    next = i + 3;
                }
                "mod" if at(i + 2) == ";" => {
                    let name = at(i + 1);
                    let inline = here[module.len()..].join("/");
                    let dir = join(below, &inline);
                    let target = [format!("{name}.rs"), format!("{name}/mod.rs")]
                        .map(|path| join(&dir, &path))
                        .into_iter()
                        .find(|path| self.sources.contains_key(path))
                        .unwrap_or_else(|| join(&dir, name));
                    let mut child = here.clone();
                    child.push(name.into());
                    self.file(&target, &child);
                    next = i + 3;
                }
                "{" | "(" | "[" => open.push(false),
                "}" | ")" | "]" => {
                    if open.pop() == Some(true) {
                        here.pop();
                    }
                }
                "pub" if at(i + 1) == "(" && at(i + 3) == ")" => next = i + 4,
                _ if part.is_none() => {}
                name if KREPI.contains(&name)
                    && part.is_some_and(|(_, may)| !may.contains(&"krepi")) =>
                {
                    self.problems
                        .push(format!("{file}:{line}: names {name} of krepi"));
                }
                // `self` alone is a value.
                start @ ("crate" | "super" | "self") if start != "self" || at(i + 1) == "::" => {
                    let mut paths = Vec::new();
                    next = expand(&tokens, i, &[], &mut paths);
                    let (name, may) = part.expect("a part");
                    // The names of the paths, and what a group renames them to.
                    let names = tokens.iter().take(next).skip(i);
                    let own = |name: &str| KREPI.contains(&name) && !may.contains(&"krepi");
                    for (name, line) in names.filter(|(name, _)| own(name)) {
                        self.problems
                            .push(format!("{file}:{line}: names {name} of krepi"));
                    }
                    for path in paths {
                        let written = path.join("::");
                        let problem = match resolve(&here, &path) {
                            Some(to) if to.first().is_some_and(|m| may.contains(&m.as_str())) => {
                                continue;
                            }
                            Some(_) => format!("{name} may not name {written}"),
                            None => format!("cannot resolve {written}"),
                        };
                        self.problems.push(format!("{file}:{line}: {problem}"));
                    }
                }
                _ => {}
            }
            i = next;
        }
    }
}

/// Adds the paths that start at the token `i`, each after `prefix`, to
/// `paths`, a group as one path for each of its members. Returns the token
/// after them. A path ends in `?` if it goes on in a way that is not a name.
fn expand(
    tokens: &[Token],
    mut i: usize,
    prefix: &[String],
    paths: &mut Vec<Vec<String>>,
) -> usize {
    let at = |i: usize| tokens.get(i).map_or("", |token| token.0.as_str());
    let mut path = prefix.to_vec();
    loop {
        let name = at(i);
        if name == "{" {
            i += 1;
            while !["}", ""].contains(&at(i)) {
                i = expand(tokens, i, &path, paths);
                // A rename, then the comma.
                while ![",", "}", ""].contains(&at(i)) {
                    i += 1;
                }
                i += usize::from(at(i) == ",");
            }
            return i + 1;
        }
        let plain = name.starts_with(|c: char| c.is_alphabetic() || c == '_');
        path.push(if plain || name == "*" { name } else { "?" }.into());
        i += 1;
        if !plain || at(i) != "::" || at(i + 1) == "<" {
            paths.push(path);
            return i;
        }
        i += 1;
    }
}

/// The path from the crate root of `path` in the module `here`: empty for the
/// crate root itself, `None` if it cannot be resolved.
fn resolve(here: &[String], path: &[String]) -> Option<Vec<String>> {
    let mut to = here.to_vec();
    for (i, name) in path.iter().enumerate() {
        match name.as_str() {
            "crate" if i == 0 => to.clear(),
            "super" => drop(to.pop()?),
            "self" | "*" => {}
            "?" => return None,
            name => to.push(name.into()),
        }
    }
    Some(to)
}

/// The references of `sources` that leave the direction, the paths that
/// cannot be followed and the sources that no module reaches.
fn problems(sources: &Sources) -> Vec<String> {
    let mut scan = Scan {
        sources,
        reached: BTreeSet::new(),
        problems: Vec::new(),
    };
    scan.file("main.rs", &[]);
    let unreached = sources.keys().filter(|file| !scan.reached.contains(*file));
    let unreached: Vec<_> = unreached
        .map(|file| format!("{file}: no module reaches it"))
        .collect();
    scan.problems.extend(unreached);
    scan.problems
}

/// The sources of xtask, without the fixtures of the tests.
#[test]
fn the_references_between_the_parts_have_one_direction() {
    let root = crate::common::repo::root().join("xtask/src");
    let files = walkdir::WalkDir::new(&root)
        .into_iter()
        .map(|entry| entry.expect("an entry"));
    let sources: Sources = files
        .filter(|entry| entry.file_type().is_file())
        .map(|entry| {
            let path = entry
                .path()
                .strip_prefix(&root)
                .expect("a path below xtask/src");
            (path.to_str().expect("a UTF-8 path").to_string(), entry)
        })
        .filter(|(path, _)| path.ends_with(".rs") && !path.contains("/fixtures/"))
        .map(|(path, entry)| {
            (
                path,
                std::fs::read_to_string(entry.path()).expect("a source"),
            )
        })
        .collect();
    for (part, _) in PARTS {
        assert!(sources.contains_key(&format!("{part}/mod.rs")), "{part}");
    }
    assert_eq!(problems(&sources), Vec::<String>::new());
}

#[test]
fn a_reference_against_the_direction_fails() {
    let with = |file: &str, text: &str| {
        let mut sources: Sources = [
            (
                "main.rs",
                "mod check;\nmod common;\nmod formal;\nmod krepi;\npub struct Command;\n",
            ),
            (
                "check.rs",
                "use crate::formal::run;\nuse crate::krepi;\nuse krepi_tools::x;\n",
            ),
            (
                "krepi/mod.rs",
                "use crate::common::repo;\nuse crate::formal;\nuse krepi_tools::KERNEL;\n",
            ),
            ("common/mod.rs", "pub mod repo;\n"),
            ("common/repo.rs", "pub(crate) fn root() {}\n"),
            (
                "formal/mod.rs",
                "mod run;\nuse crate::common::repo as files;\n",
            ),
            (
                "formal/run.rs",
                "use super::files;\nfn f(&self) { crate::common::repo::root() }\n",
            ),
        ]
        .map(|(file, text)| (file.to_string(), text.to_string()))
        .into();
        sources.insert(file.into(), text.into());
        problems(&sources)
    };
    let (common, gate, krepi) = ("common/repo.rs", "formal/run.rs", "krepi/mod.rs");
    // Every source as it stands: what each part may name.
    let own = "pub(crate) fn root() {}\n";
    assert_eq!(with(common, own), Vec::<String>::new());
    for (file, text, problem) in [
        // The common library names the gate; the gate names what is only of krepi.
        (
            common,
            "use crate::formal::run;",
            "common may not name crate::formal::run",
        ),
        (
            gate,
            "use crate::krepi::layout;",
            "formal may not name crate::krepi::layout",
        ),
        // A command, and a name of the crate root.
        (
            gate,
            "fn f() { crate::check::cargo() }",
            "formal may not name crate::check::cargo",
        ),
        (
            gate,
            "use crate::Command;",
            "formal may not name crate::Command",
        ),
        (
            krepi,
            "use crate::check::ci;",
            "krepi may not name crate::check::ci",
        ),
        (
            krepi,
            "use super::Command;",
            "krepi may not name super::Command",
        ),
        // Through `super`, a group, a rename, a glob and an inline module.
        (
            gate,
            "use super::super::krepi;",
            "formal may not name super::super::krepi",
        ),
        (
            gate,
            "use crate::{common::repo, check as c};",
            "formal may not name crate::check",
        ),
        (
            gate,
            "use crate::{self as root};",
            "formal may not name crate::self",
        ),
        (gate, "use crate as root;", "formal may not name crate"),
        (
            common,
            "use super::super::*;",
            "common may not name super::super::*",
        ),
        (
            gate,
            "mod a { use super::super::super::check; }",
            "formal may not name super::super::super::check",
        ),
        // In a macro call, a macro body and test code.
        (
            gate,
            "fn f() { m!(crate::check::X) }",
            "formal may not name crate::check::X",
        ),
        (
            gate,
            "macro_rules! m { ($n:ident) => { crate::$n::f() } }",
            "cannot resolve crate::?",
        ),
        (
            gate,
            "#[cfg(test)]\nmod tests { use crate::krepi; }",
            "formal may not name crate::krepi",
        ),
        (
            gate,
            "use super::super::super::x;",
            "cannot resolve super::super::super::x",
        ),
    ] {
        let found = with(file, text);
        assert!(
            found
                .iter()
                .any(|p| p.starts_with(file) && p.ends_with(problem)),
            "{text}: {found:?}"
        );
    }
    // What would lead out of a part unseen.
    for (file, text) in [
        ("main.rs", "extern crate self as x;"),
        ("main.rs", "#[macro_use] mod formal;"),
        ("main.rs", "macro_rules! m { () => { crate::check::x() } }"),
        ("main.rs", "#[cfg_attr(test, path = \"x.rs\")] mod common;"),
        ("main.rs", "#[path = \"check.rs\"] mod common;"),
        (common, "include!(\"x.rs\");"),
        (common, "use core::include as x;"),
        (common, "macro_rules! m { ($m:ident) => { $m!() } }"),
        (common, "m!(super, super, formal);"),
        (common, "m! { mod a { use super::super::formal; } }"),
        (common, "#[serde(with = \"crate::formal::x\")] struct S;"),
        (
            common,
            "#[serde(default, with = \"super::super::x\")] struct S;",
        ),
    ] {
        let found = with(file, text);
        let refused = |p: &String| p.starts_with(file) && p.ends_with("is not followed");
        assert!(found.iter().any(refused), "{text}: {found:?}");
    }
    // The names of krepi alone, also as a rename in a group and at the end of
    // a path that a part may name.
    for name in ["krepi_tools", "KERNEL", "KERNEL_PACKAGE", "USER", "ABI"] {
        for file in [common, gate] {
            for text in [
                format!("use x::{name};"),
                format!("pub use crate::common::{{repo as {name}}};"),
                format!("pub use crate::common::repo::{name};"),
            ] {
                let found = with(file, &text);
                assert_eq!(
                    found,
                    [format!("{file}:1: names {name} of krepi")],
                    "{text}"
                );
            }
        }
        let text = format!("use crate::common::{{repo as {name}}};");
        assert_eq!(with(krepi, &text), Vec::<String>::new());
    }
    // A file that no module declares is not passed over.
    let found = with("formal/lost.rs", "use crate::check;");
    assert_eq!(found, ["formal/lost.rs: no module reaches it"]);
}
