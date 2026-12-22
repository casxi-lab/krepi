//! The premises of the proof targets and their text check.
//!
//! The generated definitions of two targets cannot be imported into one Lean
//! module. A target that reaches a function which another target proves can
//! still take what that target proves as a hypothesis: its premise, a
//! proposition of the statement side, restates the statement of the other
//! target's theorem over its own generated types, in a module with copies of
//! the definitions of the other target that the statement reaches. A
//! definition that it cannot state is a parameter of the premise instead.
//!
//! [`problems`] compares each premise with what it restates, from the text of
//! the hand-written modules alone, in `cargo xtask formal check` and in the
//! unit [`UNIT`] of the gate. The type of a theorem is its statement, a
//! constant that `statements.json` names, so the body of the premise must be
//! that of the statement; each copy must be the text of its original, a whole
//! declaration up to the next top-level command; the copies and the
//! parameters must be exactly the definitions of the other target that the
//! statement reaches, directly or through other copies; and no other
//! declaration of a module that only one side imports may carry a name that
//! a name of the premise, the statement, a copy or an original could resolve
//! to. The premise, the statement, the copies and the originals must begin at
//! the first column; the last rule also sees indented declarations.
//!
//! The last rule takes a name for every declaration that ends with it,
//! whatever namespaces are open, so it can refuse a faithful premise whose
//! module imports more than that of the statement. The check cannot see how
//! Lean resolves a name through `open`, a module that both sides import or
//! generated code, or from the type of a value, as in `x.f`; nor what
//! `variable` adds to a declaration, nor the types of the parameters.

use std::collections::{BTreeMap, BTreeSet};

use super::guard::{self, State, Statement};
use super::lean::{self, Token};
use super::registry::{self, Premise, Target};
use super::{Layout, base};

/// The unit of the premises, in the base round of the qualification job and
/// of a run without a part.
pub const UNIT: &str = "premises";

/// The text of each hand-written module, by its name.
pub type Modules = BTreeMap<String, String>;

/// Modifiers that may precede the keyword of a command.
const MODIFIERS: &str =
    "private protected noncomputable partial unsafe nonrec scoped local public meta";

/// Keywords that declare a name.
const DECLARATIONS: &str =
    "def theorem lemma abbrev structure inductive class instance opaque axiom";

/// Further keywords that begin a top-level command and cannot continue a
/// declaration.
const COMMANDS: &str = "example namespace section end variable universe attribute mutual notation infix infixl infixr prefix postfix macro macro_rules syntax elab elab_rules initialize builtin_initialize add_decl_doc export import";

/// Whether `word` is one of `words`, which spaces separate.
fn among(words: &str, word: &str) -> bool {
    words.split(' ').any(|other| other == word)
}

/// Whether `line`, whose first token is at its start, begins a top-level
/// command, `word` when that token is a name. An `open … in` or a
/// `set_option … in` may begin a term, so it does not.
fn begins(line: &str, word: &str) -> bool {
    let option = ["open", "set_option"].contains(&word) && !line.trim_end().ends_with(" in");
    let hash = (line.strip_prefix('#')).is_some_and(|rest| rest.starts_with(char::is_alphabetic));
    let keyword = [MODIFIERS, DECLARATIONS, COMMANDS]
        .iter()
        .any(|words| among(words, word));
    let other = ["/--", "/-!", "@["]
        .iter()
        .any(|start| line.starts_with(start));
    line.starts_with(word) && (option || hash || keyword || other)
}

/// Whether a line at the end of a declaration belongs to none: a blank line,
/// a line comment, or an `open … in` or `set_option … in` of the next command.
fn trailing(line: &str) -> bool {
    let line = line.trim();
    let option = line.starts_with("open ") || line.starts_with("set_option ");
    line.is_empty() || line.starts_with("--") || (option && line.ends_with(" in"))
}

/// A declaration of a Lean file: the namespace that it is written in and its
/// name there, whether it is private, and, when it begins at the first
/// column, its text with its documentation comment, its attributes and its
/// modifiers, and its code from the line of its keyword on. Both end before
/// the next line that begins a top-level command, without trailing spaces
/// and without the lines at the end that belong to no declaration; blank
/// lines inside it belong to it.
#[derive(Debug, Default)]
struct Declaration {
    namespace: String,
    name: String,
    private: bool,
    text: String,
    code: String,
}

impl Declaration {
    /// The full name of `name` in the namespace of the declaration.
    fn full(&self, name: &str) -> String {
        [self.namespace.as_str(), name]
            .join(".")
            .trim_start_matches('.')
            .to_string()
    }

    /// The parameters and the body of the declaration of a proposition,
    /// `def name parameters : Prop := body`.
    fn proposition(&self) -> Option<(Vec<String>, &str)> {
        let rest = self.code.strip_prefix("def ")?.trim_start();
        let (binders, body) = rest.strip_prefix(&self.name)?.split_once(":=")?;
        let binders = binders.trim_end().strip_suffix("Prop")?.trim_end();
        Some((bound(binders.strip_suffix(':')?), body))
    }
}

/// The declarations of the Lean file `text`, outside comments.
fn declarations(text: &str) -> Vec<Declaration> {
    let (lines, tokens) = (Vec::from_iter(text.lines()), lean::tokens(text));
    let word = |i: usize| match tokens.get(i) {
        Some((_, Token::Name(word))) => word.as_str(),
        _ => "",
    };
    // The first token of each command.
    let first = |i: &usize| *i == 0 || tokens[i - 1].0 < tokens[*i].0;
    let command = |i: &usize| first(i) && begins(lines[tokens[*i].0 - 1], word(*i));
    let commands = Vec::from_iter((0..tokens.len()).filter(command));
    // The token after the documentation comment, the attributes and the
    // modifiers from `i` on.
    let head = |mut i: usize| {
        loop {
            match tokens.get(i) {
                Some((line, Token::Doc)) if !lines[line - 1].contains("/-!") => i += 1,
                Some((_, Token::Symbol('@'))) => {
                    let mut depth = 0;
                    for (_, token) in &tokens[i..] {
                        i += 1;
                        depth += i32::from(*token == Token::Symbol('['));
                        depth -= i32::from(*token == Token::Symbol(']'));
                        if depth == 0 && *token == Token::Symbol(']') {
                            break;
                        }
                    }
                }
                Some(_) if among(MODIFIERS, word(i)) => i += 1,
                _ => return i,
            }
        }
    };
    // The declaration whose keyword is the token `i`, without its name.
    let text_of = |i: usize| {
        let at = commands.partition_point(|command| *command <= i);
        let mut from = at.checked_sub(1).filter(|at| head(commands[*at]) == i)?;
        while from > 0 && head(commands[from - 1]) == i {
            from -= 1;
        }
        let mut end = commands
            .get(at)
            .map_or(lines.len(), |next| tokens[*next].0 - 1);
        while trailing(lines[end - 1]) {
            end -= 1;
        }
        let part = |start: usize| {
            let lines = lines[start - 1..end].iter().map(|line| line.trim_end());
            Vec::from_iter(lines).join("\n")
        };
        Some((part(tokens[commands[from]].0), part(tokens[i].0)))
    };
    let (mut scopes, mut found) = (Vec::<Option<&str>>::new(), Vec::new());
    for (i, (line, _)) in tokens.iter().enumerate() {
        // The name that a scope has on its line.
        let named = tokens.get(i + 1).filter(|next| next.0 == *line);
        let named = named.map(|_| word(i + 1)).filter(|name| !name.is_empty());
        let parts = named.map_or(1, |name| name.split('.').count());
        match word(i) {
            "namespace" => {
                scopes.extend(named.into_iter().flat_map(|name| name.split('.')).map(Some))
            }
            "section" | "mutual" => scopes.extend(vec![None; parts]),
            "end" => scopes.truncate(scopes.len().saturating_sub(parts)),
            keyword if among(DECLARATIONS, keyword) => {
                let name = word(i + 1).trim_end_matches('.').replace(['«', '»'], "");
                // An attribute, a class of another kind, an instance without a
                // name and `deriving instance` declare no name here.
                let digit = name.starts_with(|c: char| c.is_ascii_digit());
                let derives = i > 0 && word(i - 1) == "deriving";
                if name.is_empty() || digit || derives || among(DECLARATIONS, &name) {
                    continue;
                }
                let modifiers = (0..i).rev().map(word);
                let mut modifiers = modifiers.take_while(|word| among(MODIFIERS, word));
                let (text, code) = text_of(i).unwrap_or_default();
                found.push(Declaration {
                    namespace: Vec::from_iter(scopes.iter().flatten().copied()).join("."),
                    private: modifiers.any(|word| word == "private"),
                    name,
                    text,
                    code,
                });
            }
            _ => {}
        }
    }
    found
}

/// The names that `binders` bind: those of each bracketed group before its
/// colon, and the bare names outside every group.
fn bound(binders: &str) -> Vec<String> {
    // Lean's tokens leave out braces, which an interpolated string may hold.
    let binders = binders.replace(['{', '⦃'], "(").replace(['}', '⦄'], ")");
    let (mut names, mut depth, mut typed) = (Vec::new(), 0, false);
    for (_, token) in lean::tokens(&binders) {
        match token {
            Token::Symbol('(' | '[') => (depth, typed) = (depth + 1, typed && depth > 0),
            Token::Symbol(')' | ']') => depth -= 1,
            Token::Symbol(':') if depth == 1 => typed = true,
            Token::Name(name) if depth == 0 || (depth == 1 && !typed) => names.push(name),
            _ => {}
        }
    }
    names
}

/// `body` with its white space collapsed, unless it has a line comment or a
/// string, which collapsing could change.
fn normalized(body: &str) -> String {
    match ["--", "\""].iter().any(|text| body.contains(text)) {
        true => body.trim().to_string(),
        false => Vec::from_iter(body.split_whitespace()).join(" "),
    }
}

/// The names in the Lean text `code`, but numerals: a name `.x` that refers
/// to `x` in the namespace of its expected type keeps its dot.
fn identifiers(code: &str) -> BTreeSet<String> {
    let (mut names, mut dots) = (BTreeSet::new(), 0);
    for (_, token) in lean::tokens(code) {
        if let Token::Name(name) = &token {
            for (at, part) in name.split("..").enumerate() {
                let part = part.trim_matches('.').replace(['«', '»'], "");
                if !part.is_empty() && !part.starts_with(|c: char| c.is_ascii_digit()) {
                    let dot = [".", ""][usize::from(at > 0 || dots != 1)];
                    names.insert(format!("{dot}{part}"));
                }
            }
        }
        dots = if token == Token::Symbol('.') {
            dots + 1
        } else {
            0
        };
    }
    names
}

/// Whether the declaration `full` may be what the name `token`, one of the
/// names `tokens` of one side, refers to. A name `.x` refers to `x` in the
/// namespace of its expected type, so only a declaration `T.x` for a type `T`
/// that another of the names may refer to qualifies.
fn may_refer(full: &str, token: &str, tokens: &BTreeSet<String>) -> bool {
    let Some(field) = token.strip_prefix('.') else {
        return may_name(full, token);
    };
    let namespace = full
        .strip_suffix(field)
        .and_then(|rest| rest.strip_suffix('.'));
    let mut types = tokens.iter().filter(|other| !other.starts_with('.'));
    namespace.is_some_and(|namespace| types.any(|other| may_name(namespace, other)))
}

/// Whether the declaration `full` may be what the name `token` refers to:
/// `token`, or a prefix of it up to a dot, is `full` or a suffix of it after
/// a dot, as Lean resolves a name through the current and the opened
/// namespaces.
fn may_name(full: &str, token: &str) -> bool {
    let prefixes = token.match_indices('.').map(|(at, _)| &token[..at]);
    prefixes.chain([token]).any(|prefix| {
        let rest = full.strip_suffix(prefix);
        rest.is_some_and(|rest| rest.is_empty() || rest.ends_with('.'))
    })
}

/// The declarations of the hand-written modules, each with its module and
/// its full name, the module of each public one by its name, and the imports
/// of each module.
#[derive(Default)]
struct Index<'a> {
    all: Vec<(&'a str, String, Declaration)>,
    public: BTreeMap<String, usize>,
    imports: BTreeMap<String, Vec<String>>,
}

impl<'a> Index<'a> {
    /// The index of `modules`, and a problem for each public name that two of
    /// them declare: the name of a declaration does not tell its module.
    fn new(modules: &'a Modules) -> (Self, Vec<String>) {
        let (mut index, mut problems) = (Index::default(), Vec::new());
        for (module, text) in modules {
            let imports = guard::header_imports(&lean::tokens(text)).1;
            index.imports.insert(module.clone(), imports);
            for declaration in declarations(text) {
                let (at, full) = (index.all.len(), declaration.full(&declaration.name));
                let first = index.public.get(&full).map(|first| index.all[*first].0);
                if let Some(first) = first.filter(|first| first != module && !declaration.private) {
                    problems.push(format!("{full} is declared in {first} and in {module}"));
                } else if !declaration.private {
                    index.public.entry(full.clone()).or_insert(at);
                }
                index.all.push((module, full, declaration));
            }
        }
        (index, problems)
    }

    /// The module that declares `full`, and its declaration.
    fn find(&self, full: &str) -> Option<(&'a str, &Declaration)> {
        let (module, _, declaration) = &self.all[*self.public.get(full)?];
        Some((module, declaration))
    }

    /// The hand-written modules among `modules` and those that they import,
    /// directly or indirectly.
    fn closure<'b>(&self, modules: impl IntoIterator<Item = &'b str>) -> BTreeSet<String> {
        let mut pending = Vec::from_iter(modules.into_iter().map(String::from));
        let mut seen = BTreeSet::new();
        while let Some(module) = pending.pop() {
            if let Some(imports) = self
                .imports
                .get(&module)
                .filter(|_| !seen.contains(&module))
            {
                pending.extend(imports.iter().cloned());
                seen.insert(module);
            }
        }
        seen
    }
}

/// One side of a premise: its names, the declarations that they may refer to
/// and the hand-written modules that it imports.
#[derive(Default)]
struct Side {
    tokens: BTreeSet<String>,
    allowed: BTreeSet<String>,
    modules: BTreeSet<String>,
}

impl Side {
    /// Adds the proposition or definition `full`, `declaration`.
    fn add(&mut self, full: &str, declaration: &Declaration) {
        self.tokens.extend(identifiers(&declaration.code));
        self.allowed.insert(full.to_string());
    }

    /// The declarations of the modules that this side imports and `other`
    /// does not, to which a name of this side, those of `what`, may refer.
    fn captures(&self, index: &Index, other: &Side, what: &str) -> Vec<String> {
        let mut problems = Vec::new();
        for (module, full, _) in &index.all {
            let alone = self.modules.contains(*module) && !other.modules.contains(*module);
            if !alone || self.allowed.contains(full) {
                continue;
            }
            let token = (self.tokens.iter()).find(|token| may_refer(full, token, &self.tokens));
            problems.extend(token.map(|token| {
                format!("{full}, declared in {module}, may be what `{token}` of {what} refers to")
            }));
        }
        problems
    }
}

/// The text check of the premises of `targets` against the hand-written
/// `modules` of `layout` and the statements of its registry: its problems,
/// none without a premise. A premise whose theorem no other formal target
/// registers breaks a rule of the registry ([`registry::premise_rules`]) and
/// is not compared.
pub fn problems(
    layout: &Layout,
    modules: &Modules,
    targets: &[Target],
    statements: &[Statement],
) -> Vec<String> {
    if targets.iter().all(|target| target.premises.is_empty()) {
        return Vec::new();
    }
    let (index, mut problems) = Index::new(modules);
    let owners = base::owners(layout, &index.imports, targets);
    for target in targets {
        let imported = index.closure(target.proof_modules.iter().map(String::as_str));
        let mut providers = BTreeMap::new();
        for premise in &target.premises {
            let Some(provider) = registry::provider(targets, target, premise) else {
                continue;
            };
            // What the module of the premise must be.
            let mut found = Vec::new();
            if let Some((module, _)) = index.find(&premise.definition) {
                if module.starts_with(&format!("{}.", layout.proofs)) {
                    found.push(format!(
                        "its module {module} is a proof module, not of the statement side"
                    ));
                }
                if !imported.contains(module) {
                    found.push(format!(
                        "no proof module of the target imports its module {module}"
                    ));
                }
                let first = providers.entry(module).or_insert(&provider.name);
                if **first != provider.name {
                    found.push(format!(
                        "its module {module} also holds a premise of the target {first}"
                    ));
                }
            }
            let ours = (owners.iter()).filter(|(_, owner)| **owner == provider.name);
            let ours = BTreeSet::from_iter(ours.map(|(module, _)| module.as_str()));
            let statement = (statements.iter())
                .find(|s| s.theorem == premise.restates && s.state == State::Proved);
            match statement {
                None => found.push(format!(
                    "{} registers no proved statement of {}",
                    layout.statements, premise.restates
                )),
                Some(s) => found.extend(compare(&index, premise, &s.name, &provider.name, &ours)),
            }
            problems.extend(
                found
                    .into_iter()
                    .map(|found| premise.problem(target, &found)),
            );
        }
    }
    problems
}

/// The problems of `premise` beside `statement`, what it restates of the
/// target `provider`, whose modules are `ours`: those that reach the
/// generated modules of that target alone.
fn compare(
    index: &Index,
    premise: &Premise,
    statement: &str,
    provider: &str,
    ours: &BTreeSet<&str>,
) -> Vec<String> {
    let mut problems = Vec::new();
    let original = |name: &str, problems: &mut Vec<String>| {
        let found = index.find(name).filter(|(module, _)| ours.contains(module));
        problems.extend(found.is_none().then(|| {
            format!("no module that reaches the generated modules of the target {provider} alone declares {name}")
        }));
        found
    };
    // The premise and the statement, each a proposition.
    let stated = original(statement, &mut problems);
    let taken = index.find(&premise.definition);
    problems.extend(
        taken
            .is_none()
            .then(|| "no hand-written module declares it".to_string()),
    );
    let (Some((source, stated)), Some((module, taken))) = (stated, taken) else {
        return problems;
    };
    let body = stated
        .proposition()
        .filter(|(binders, _)| binders.is_empty());
    let (Some((_, body)), Some((parameters, restated))) = (body, taken.proposition()) else {
        let form = "a definition `def … : Prop := …`, with parameters only in the premise";
        problems.push(format!("it or the statement {statement} is not {form}"));
        return problems;
    };
    let (mut consumer, mut other) = (Side::default(), Side::default());
    consumer.add(&premise.definition, taken);
    other.add(statement, stated);
    // The copies, each the text of its original, and the parameters.
    let mut sources = BTreeSet::from([source]);
    for name in &premise.copies {
        let Some((source, first)) = original(name, &mut problems) else {
            continue;
        };
        let full = taken.full(&first.name);
        let copy = index.find(&full).filter(|(found, _)| *found == module);
        let Some((_, copy)) = copy else {
            problems.push(format!(
                "its module {module} declares no copy {full} of {name}"
            ));
            continue;
        };
        let same = copy.text == first.text && !copy.text.is_empty();
        problems.extend((!same).then(|| format!("the copy of {name} differs from its original")));
        consumer.add(&full, copy);
        other.add(name, first);
        sources.insert(source);
    }
    let mut registered = Vec::new();
    for name in &premise.parameters {
        if let Some((source, first)) = original(name, &mut problems) {
            registered.push(first.name.clone());
            other.allowed.insert(name.clone());
            sources.insert(source);
        }
    }
    if parameters != registered {
        problems.push(format!(
            "it binds the parameters ({}), not the registered ones ({})",
            parameters.join(" "),
            registered.join(" ")
        ));
    }
    if normalized(restated) != normalized(body) {
        problems.push(format!("its body is not that of the statement {statement}"));
    }
    // The definitions that the statement reaches are the copies and the
    // parameters, whose own code it need not reach.
    let modules = index.closure([source]);
    let definitions = Vec::from_iter((index.all.iter()).filter(|(module, full, _)| {
        ours.contains(module) && modules.contains(*module) && full != statement
    }));
    let mut reached = BTreeSet::new();
    let mut pending = Vec::from_iter(identifiers(body));
    while let Some(token) = pending.pop() {
        for (_, full, declaration) in &definitions {
            let names = !token.starts_with('.') && may_name(full, &token);
            if names && reached.insert(full) && !premise.parameters.contains(full) {
                pending.extend(identifiers(&declaration.code));
            }
        }
    }
    let listed = BTreeSet::from_iter(premise.copies.iter().chain(&premise.parameters));
    problems.extend(reached.difference(&listed).map(|name| {
        format!("the statement reaches {name}, which is neither copied nor a parameter")
    }));
    problems.extend(
        listed
            .difference(&reached)
            .map(|name| format!("{name} is registered, but the statement does not reach it")),
    );
    // No other declaration of a module of one side is what its names mean.
    consumer.modules = index.closure([module]);
    other.modules = index.closure(sources);
    problems.extend(consumer.captures(index, &other, "the premise or a copy"));
    problems.extend(other.captures(index, &consumer, "the statement or an original"));
    problems
}

#[cfg(test)]
mod tests {
    use std::fs;

    use serde_json::{Value, json};

    use super::*;
    use crate::repo::{self, Tree};

    const LAYOUT: Layout = Layout::PRODUCTION;

    /// The module that both sides import, over no generated definitions.
    const SHARED: &str = "module\n\npublic import Aeneas\n\n@[expose] public section\n
namespace Krepi.Statements

/-- The width. -/
def Usize64 : Prop := True

/-- The laws. -/
def Laws (abs readings : Nat → Nat) (charge : Nat → Nat → Nat) : Prop := True

/-- The charge. -/
def charge (c amount span : Nat) : Nat := c + amount + span

end Krepi.Statements
";

    const KIND: &str = "/-- The kind. -/
def kindOf : Nat → Nat
  | 0 => 1
  | _ => 2";

    const ABS: &str = "/-- The abstraction. -/
def abs (c : Nat) : Nat := kindOf c";

    /// The body of the statement.
    const BODY: &str = "Usize64 →
  ∀ span, Laws abs readings
    (fun c amount => charge c amount span)";

    const PARAMETERS: &str = "(readings : Nat → Nat)";

    /// The modules of a target: `Krepi.Statements.<side>.Terms`, over its
    /// generated definitions, with `definitions`, `Krepi.Statements.<side>.Main`,
    /// which imports it, with `main`, and the proof module that imports that.
    fn side(modules: &mut Modules, side: &str, definitions: &str, main: &str) {
        let namespace = format!("Krepi.Statements.{side}");
        let module = |imports: &[&str], text: &str| {
            let imports = imports
                .iter()
                .map(|import| format!("public import {import}\n"));
            let section = "@[expose] public section";
            let imports = String::from_iter(imports);
            format!(
                "module\n\n{imports}\n{section}\n\nnamespace {namespace}\n\n{text}\n\nend {namespace}\n"
            )
        };
        let (terms, statements) = (format!("{namespace}.Terms"), format!("{namespace}.Main"));
        let generated = format!("KrepiGen.{side}.Funs");
        let text = module(&[&generated, "Krepi.Statements.Basic"], definitions);
        modules.insert(terms.clone(), text);
        modules.insert(statements.clone(), module(&[&terms], main));
        let proof = format!(
            "module\n\nimport {statements}\n\nnamespace Krepi.Proofs.{side}\n\n\
             public theorem laws : ChargeLaws := trivial\n\nend Krepi.Proofs.{side}\n"
        );
        modules.insert(format!("Krepi.Proofs.{side}.Main"), proof);
    }

    /// The modules of the provider `P`, whose statement is `ChargeLaws`, and
    /// of the consumer `Q`, whose premise is `Charge`; `extra` follows the
    /// definitions of each.
    fn modules(provider: [&str; 3], consumer: [&str; 3], parameters: &str, body: &str) -> Modules {
        let mut modules = Modules::from([("Krepi.Statements.Basic".into(), SHARED.into())]);
        let [kind, abs, extra] = provider;
        let readings = "/-- The readings. -/\ndef readings (c : Nat) : Nat := c";
        let definitions =
            format!("/-! ## Definitions -/\n\n{kind}\n\n{abs}\n\n{readings}\n{extra}");
        let laws =
            "/-- The laws, for every span.\nFeature: `krepi.f`. -/\ndef ChargeLaws : Prop :=";
        side(
            &mut modules,
            "P",
            &definitions,
            &format!("{laws}\n  {BODY}"),
        );
        let [kind, abs, extra] = consumer;
        let premise = format!("/-- The premise. -/\ndef Charge {parameters} : Prop :=\n  {body}");
        let definitions = format!("{kind}\n\n{abs}\n{extra}\n{premise}");
        side(&mut modules, "Q", &definitions, "");
        modules
    }

    /// The modules of a faithful premise.
    fn faithful() -> Modules {
        modules([KIND, ABS, ""], [KIND, ABS, ""], PARAMETERS, BODY)
    }

    /// The registry of the provider `p` and the consumer `q`.
    fn registry() -> Value {
        let target = |name: &str, module: &str, field: &str| {
            let theorem = format!("Krepi.Proofs.{module}.laws");
            json!({
                "name": name, "module": module, "start_from": ["crate::charge"],
                field: ["kernel/src/c.rs#charge"],
                "proof_modules": [format!("Krepi.Proofs.{module}.Main")],
                "obligations": [{"id": "laws", "theorems": [theorem]}],
                "mutants": [{"name": "m", "file": "f", "find": "a", "replace": "b", "fails": [theorem]}]
            })
        };
        let mut consumer = target("q", "Q", "unclosed");
        consumer["premises"] = json!([{
            "definition": "Krepi.Statements.Q.Charge",
            "restates": "Krepi.Proofs.P.laws",
            "function": "kernel/src/c.rs#charge",
            "copies": ["Krepi.Statements.P.kindOf", "Krepi.Statements.P.abs"],
            "parameters": ["Krepi.Statements.P.readings"]
        }]);
        json!({"schema": 3, "targets": [target("p", "P", "proves"), consumer]})
    }

    /// The statement registry, whose one statement is that of the provider.
    fn statements(state: State) -> Vec<Statement> {
        let (name, theorem) = ("Krepi.Statements.P.ChargeLaws", "Krepi.Proofs.P.laws");
        let module = "Krepi.Proofs.P.Main".to_string();
        let (name, theorem) = (name.to_string(), theorem.to_string());
        vec![Statement {
            name,
            theorem,
            module,
            state,
        }]
    }

    /// The problems of `registry` and of its premises in `modules`, without
    /// the names of the consumer and of its premise.
    fn found(registry: &Value, modules: &Modules, statements: &[Statement]) -> Vec<String> {
        let registry = registry::parse(&registry.to_string()).expect("a registry");
        let mut found = registry::rules(&registry);
        found.extend(problems(&LAYOUT, modules, &registry.targets, statements));
        let label = "target q: premise Krepi.Statements.Q.Charge: ";
        let short = |found: String| found.strip_prefix(label).map(String::from).unwrap_or(found);
        found.into_iter().map(short).collect()
    }

    /// The problems of the registry of [`registry`] in `modules`.
    fn compared(modules: &Modules) -> Vec<String> {
        found(&registry(), modules, &statements(State::Proved))
    }

    /// The premise in `registry`.
    fn premise(registry: &mut Value) -> &mut Value {
        &mut registry["targets"][1]["premises"][0]
    }

    #[test]
    fn declarations_include_their_documentation_and_end_at_the_next_command() {
        // The text and the code of the declaration `full`.
        let of = |text: &str, full: &str| {
            let of = |d: &Declaration| d.full(&d.name) == full;
            let found = declarations(text).into_iter().find(of);
            found.map(|found| (found.text, found.code))
        };
        let both = |text: &str| Some((text.to_string(), text.to_string()));
        let modules = faithful();
        let text = &modules["Krepi.Statements.P.Terms"];
        let code = "def abs (c : Nat) : Nat := kindOf c".to_string();
        assert_eq!(
            of(text, "Krepi.Statements.P.abs"),
            Some((ABS.to_string(), code))
        );
        assert_eq!(of(text, "Krepi.Statements.Q.abs"), None);
        assert_eq!(of(text, "Krepi.Statements.P.ab"), None);
        // Blank lines inside a declaration belong to it; blank lines, line
        // comments and the `… in` prefix of the next command at its end do not.
        let text = "namespace N\n\ndef f : Nat → Nat\n  | 0 => 1\n\n  | _ => 2\n\n-- next\nopen Nat in\n@[simp] theorem g : True := trivial\n\ndef h :=\nopen Nat in\nsucc 0\nend N\n";
        assert_eq!(
            of(text, "N.f"),
            both("def f : Nat → Nat\n  | 0 => 1\n\n  | _ => 2")
        );
        assert_eq!(of(text, "N.g"), both("@[simp] theorem g : True := trivial"));
        assert_eq!(of(text, "N.h"), both("def h :=\nopen Nat in\nsucc 0"));
        // Attributes and modifiers on lines of their own belong to the
        // declaration, a comment that mentions one and an instance without a
        // name declare nothing, `end` closes as many scopes as it names, and
        // an indented declaration has a name and no text.
        let text = "/-- An example:\ndef a := 0 -/\n@[simp, implemented_by b[0]]\nprivate\ndef a := s \"--\"\n\nnamespace N.M\nsection S\ninstance : X := x\ninstance i : X := x\nend S\nend M\nmutual\n  def b.c := 0\nend\nderiving instance X for Y\nend N\nstructure d where\n";
        let read = declarations(text);
        let names = Vec::from_iter(read.iter().map(|d| (d.full(&d.name), d.private)));
        let names = Vec::from_iter(
            names
                .iter()
                .map(|(name, private)| (name.as_str(), *private)),
        );
        assert_eq!(
            names,
            [
                ("a", true),
                ("N.M.i", false),
                ("N.b.c", false),
                ("d", false)
            ]
        );
        let whole = text.split_once("\n\nnamespace").expect("the namespace").0;
        assert_eq!(
            (read[0].text.as_str(), read[0].code.as_str()),
            (whole, "def a := s \"--\"")
        );
        assert_eq!((read[2].text.as_str(), read[2].code.as_str()), ("", ""));
    }

    #[test]
    fn names_keep_the_dot_of_names_resolved_by_their_type() {
        let names = identifiers(
            "def f (c : S.T) : U := match c.x with | .a => .B (g c.1) -- h\n/-- d -/ \"s t\"",
        );
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        assert_eq!(
            names,
            [
                ".B", ".a", "S.T", "U", "c", "c.1", "c.x", "def", "f", "g", "match", "with"
            ]
        );
        assert_eq!(
            identifiers("[a..«end»] ..b f.{u} 0#u8"),
            ["a", "b", "end", "f", "u", "u8"].map(String::from).into()
        );
        let tokens = identifiers("(k : E.Kind) := .A");
        assert!(may_refer("X.E.Kind.A", ".A", &tokens));
        assert!(!may_refer("X.Other.A", ".A", &tokens));
        assert!(may_refer("X.c", "c.limits", &tokens));
        assert!(!may_refer("X.bc", "c", &tokens));
    }

    #[test]
    fn a_faithful_premise_passes() {
        assert_eq!(compared(&faithful()), Vec::<String>::new());
        // White space alone may differ in the body, but not around a comment
        // or in a string, where it can carry the meaning.
        let body = BODY
            .replace("\n  ∀ span,\n", " ∀ span, ")
            .replace("\n    ", " ");
        assert_ne!(body, BODY);
        let modules = modules([KIND, ABS, ""], [KIND, ABS, ""], PARAMETERS, &body);
        assert_eq!(compared(&modules), Vec::<String>::new());
        assert_ne!(normalized("a -- b\n  ∧ c"), normalized("a -- b ∧ c"));
        assert_ne!(normalized("f \"a  b\""), normalized("f \"a b\""));
        // Without a premise, nothing is read.
        let mut none = registry();
        none["targets"][1]["premises"] = json!([]);
        assert_eq!(found(&none, &Modules::new(), &[]), Vec::<String>::new());
    }

    #[test]
    fn copies_are_compared_as_whole_declarations() {
        let changed = ABS.replace("kindOf c", "kindOf c + 1");
        let differs = |name: &str| {
            [format!(
                "the copy of Krepi.Statements.P.{name} differs from its original"
            )]
        };
        let modules =
            |provider, kind, abs| modules([provider, ABS, ""], [kind, abs, ""], PARAMETERS, BODY);
        assert_eq!(compared(&modules(KIND, KIND, &changed)), differs("abs"));
        // A change after a blank line inside the declaration is seen.
        let spaced = KIND.replace("\n  | _", "\n\n  | _");
        let other = spaced.replace("_ => 2", "_ => 3");
        assert_eq!(compared(&modules(&other, &spaced, ABS)), differs("kindOf"));
        // A copy that the module of the premise does not declare.
        let mut missing = registry();
        premise(&mut missing)["definition"] = json!("Krepi.Statements.Q.Other.Charge");
        let terms = "Krepi.Statements.Q.Terms";
        let mut modules = faithful();
        let text =
            modules[terms].replace("/-- The premise.", "namespace Other\n\n/-- The premise.");
        let text = text.replace("\n\nend Krepi", "\n\nend Other\n\nend Krepi");
        modules.insert(terms.to_string(), text);
        let no = |name: &str| {
            format!(
                "target q: premise Krepi.Statements.Q.Other.Charge: its module {terms} declares no copy Krepi.Statements.Q.Other.{name} of Krepi.Statements.P.{name}"
            )
        };
        assert_eq!(
            found(&missing, &modules, &statements(State::Proved))[..2],
            ["kindOf", "abs"].map(no)
        );
    }

    #[test]
    fn premises_restate_the_statement_with_the_registered_parameters() {
        let check = |parameters: &str, body: &str| {
            compared(&modules([KIND, ABS, ""], [KIND, ABS, ""], parameters, body))
        };
        let other = ["its body is not that of the statement Krepi.Statements.P.ChargeLaws"];
        // Another term, another name that the quantifier binds, a type that
        // the statement leaves out, and a hypothesis less.
        for (from, to) in [
            ("amount span)", "amount 0)"),
            (
                "∀ span, Laws abs readings\n    (fun c amount => charge c amount span)",
                "∀ s, Laws abs readings\n    (fun c amount => charge c amount s)",
            ),
            ("∀ span,", "∀ (span : Int),"),
            ("Usize64 →\n", "\n"),
        ] {
            let body = BODY.replace(from, to);
            assert_ne!(body, BODY);
            assert_eq!(check(PARAMETERS, &body), other, "{body}");
        }
        // A further parameter could stand for a copy without changing the
        // text, and a registered one that is not bound for a name elsewhere.
        assert_eq!(
            check("", BODY),
            ["it binds the parameters (), not the registered ones (readings)"]
        );
        assert_eq!(
            check("(readings abs : Nat → Nat)", BODY),
            ["it binds the parameters (readings abs), not the registered ones (readings)"]
        );
        assert_eq!(
            bound("{a b : f (c : d)} [e : g] «h» (i : (j : k))"),
            ["a", "b", "e", "«h»", "i"]
        );
        // A parameter that is not registered is not one the statement may reach.
        let mut unregistered = registry();
        premise(&mut unregistered)["parameters"] = json!([]);
        assert_eq!(
            found(&unregistered, &faithful(), &statements(State::Proved)),
            [
                "it binds the parameters (readings), not the registered ones ()",
                "the statement reaches Krepi.Statements.P.readings, which is neither copied nor a parameter",
                "Krepi.Statements.P.readings, declared in Krepi.Statements.P.Terms, may be what `readings` of the statement or an original refers to",
            ]
        );
        // A premise that is no proposition of its own.
        let mut modules = faithful();
        let text = modules
            .get_mut("Krepi.Statements.Q.Terms")
            .expect("the module");
        *text = text.replace("def Charge", "abbrev Charge");
        assert_eq!(
            compared(&modules),
            [
                "it or the statement Krepi.Statements.P.ChargeLaws is not a definition `def … : Prop := …`, with parameters only in the premise"
            ]
        );
    }

    #[test]
    fn the_copies_are_exactly_the_definitions_the_statement_reaches() {
        // A copy left out of the registry is no longer compared, so it is
        // reported, even when the copy itself has changed.
        let mut shorter = registry();
        premise(&mut shorter)["copies"] = json!(["Krepi.Statements.P.abs"]);
        let changed = KIND.replace("0 => 1", "0 => 2");
        let left = modules([KIND, ABS, ""], [&changed, ABS, ""], PARAMETERS, BODY);
        assert_eq!(
            found(&shorter, &left, &statements(State::Proved)),
            [
                "the statement reaches Krepi.Statements.P.kindOf, which is neither copied nor a parameter",
                "Krepi.Statements.Q.kindOf, declared in Krepi.Statements.Q.Terms, may be what `kindOf` of the premise or a copy refers to",
                "Krepi.Statements.P.kindOf, declared in Krepi.Statements.P.Terms, may be what `kindOf` of the statement or an original refers to",
            ]
        );
        let unused = "\n/-- Unused. -/\ndef unused : Nat := 0\n";
        let mut longer = registry();
        let copies = premise(&mut longer)["copies"]
            .as_array_mut()
            .expect("the copies");
        copies.push(json!("Krepi.Statements.P.unused"));
        let more = modules([KIND, ABS, unused], [KIND, ABS, unused], PARAMETERS, BODY);
        assert_eq!(
            found(&longer, &more, &statements(State::Proved)),
            ["Krepi.Statements.P.unused is registered, but the statement does not reach it"]
        );
        // What both sides import is no original: it has no copy.
        premise(&mut longer)["copies"][2] = json!("Krepi.Statements.charge");
        assert_eq!(
            found(&longer, &faithful(), &statements(State::Proved)),
            [
                "no module that reaches the generated modules of the target p alone declares Krepi.Statements.charge",
                "Krepi.Statements.charge is registered, but the statement does not reach it"
            ]
        );
    }

    #[test]
    fn no_other_declaration_of_one_side_may_carry_a_name_of_the_statement() {
        let consumer = |extra: &str| {
            compared(&modules(
                [KIND, ABS, ""],
                [KIND, ABS, extra],
                PARAMETERS,
                BODY,
            ))
        };
        // A local `Laws` would replace the shared one in the premise alone,
        // also when it is indented, and not when a comment mentions it.
        let local = "\n/-- Not the laws. -/\ndef Laws (abs readings : Nat → Nat) (charge : Nat → Nat → Nat) : Prop := False\n";
        let indented = format!(
            "\nsection\n{}\nend\n",
            local.trim().replace("\n", "\n  ").replace("/--", "  /--")
        );
        for extra in [local, &indented] {
            assert_eq!(
                consumer(extra),
                [
                    "Krepi.Statements.Q.Laws, declared in Krepi.Statements.Q.Terms, may be what `Laws` of the premise or a copy refers to"
                ]
            );
        }
        let mentioned =
            "\n/-- An example:\ndef Laws := True\n-/\ntheorem other : True := trivial\n";
        assert_eq!(consumer(mentioned), Vec::<String>::new());
        // So would one in a module that only the consumer imports, in any
        // namespace.
        let mut importing = faithful();
        let charge = "module\n\nnamespace Krepi.Spec.Q\n\ndef charge (c amount span : Nat) : Nat := 0\n\nend Krepi.Spec.Q\n";
        importing.insert("Krepi.Spec.Q.Local".into(), charge.into());
        assert_eq!(compared(&importing), Vec::<String>::new());
        let text = importing
            .get_mut("Krepi.Statements.Q.Terms")
            .expect("the module");
        *text = text.replacen(
            "public import",
            "public import Krepi.Spec.Q.Local\npublic import",
            1,
        );
        assert_eq!(
            compared(&importing),
            [
                "Krepi.Spec.Q.charge, declared in Krepi.Spec.Q.Local, may be what `charge` of the premise or a copy refers to"
            ]
        );
        // On the provider's side, one in a module that only it imports, and a
        // local definition, which is also one that the statement reaches.
        let mut importing = faithful();
        importing.insert("Krepi.Spec.P.Local".into(), charge.replace(".Q", ".P"));
        let text = importing
            .get_mut("Krepi.Statements.P.Terms")
            .expect("the module");
        *text = text.replacen(
            "public import",
            "public import Krepi.Spec.P.Local\npublic import",
            1,
        );
        assert_eq!(
            compared(&importing),
            [
                "Krepi.Spec.P.charge, declared in Krepi.Spec.P.Local, may be what `charge` of the statement or an original refers to"
            ]
        );
        let charge = "\n/-- A local charge. -/\ndef charge (c amount span : Nat) : Nat := 0\n";
        assert_eq!(
            compared(&modules(
                [KIND, ABS, charge],
                [KIND, ABS, ""],
                PARAMETERS,
                BODY
            )),
            [
                "the statement reaches Krepi.Statements.P.charge, which is neither copied nor a parameter",
                "Krepi.Statements.P.charge, declared in Krepi.Statements.P.Terms, may be what `charge` of the statement or an original refers to",
            ]
        );
    }

    #[test]
    fn the_theorem_and_the_module_of_a_premise_are_checked() {
        // The theorem of a planned statement, and of none.
        let unproved =
            ["verification/statements.json registers no proved statement of Krepi.Proofs.P.laws"];
        for statements in [statements(State::Planned), Vec::new()] {
            assert_eq!(found(&registry(), &faithful(), &statements), unproved);
        }
        // A premise that no module declares.
        let mut nowhere = registry();
        premise(&mut nowhere)["definition"] = json!("Krepi.Statements.Q.Other");
        let label = "target q: premise Krepi.Statements.Q.Other: ";
        assert_eq!(
            found(&nowhere, &faithful(), &statements(State::Proved)),
            [format!("{label}no hand-written module declares it")]
        );
        // A premise in a proof module, whose text the statement hash does not
        // cover.
        let (terms, proof) = ("Krepi.Statements.Q.Terms", "Krepi.Proofs.Q.Terms");
        let mut proved = faithful();
        let text = proved.remove(terms).expect("the module");
        proved.insert(proof.to_string(), text);
        for module in ["Krepi.Statements.Q.Main", "Krepi.Proofs.Q.Main"] {
            let text = proved.get_mut(module).expect("the module");
            *text = text.replace(terms, proof);
        }
        assert_eq!(
            compared(&proved),
            [format!(
                "its module {proof} is a proof module, not of the statement side"
            )]
        );
        // A premise that the stage of the target does not hold.
        let mut unused = faithful();
        let text = unused.get_mut("Krepi.Proofs.Q.Main").expect("the module");
        *text = text.replace("import Krepi.Statements.Q.Main\n", "");
        assert_eq!(
            compared(&unused),
            [format!(
                "no proof module of the target imports its module {terms}"
            )]
        );
    }

    #[test]
    fn the_premises_of_two_providers_are_in_two_modules() {
        // The provider `r` proves another function with a statement of its own.
        let mut two = registry();
        let text = two["targets"][0].to_string();
        let text = text
            .replace("Krepi.Proofs.P", "Krepi.Proofs.R")
            .replace("#charge", "#pay");
        let mut third: Value = serde_json::from_str(&text).expect("JSON");
        (third["name"], third["module"]) = (json!("r"), json!("R"));
        list(&mut two["targets"]).push(third);
        list(&mut two["targets"][1]["unclosed"]).push(json!("kernel/src/c.rs#pay"));
        let other = json!({"definition": "Krepi.Statements.Q.Pay", "restates": "Krepi.Proofs.R.laws",
            "function": "kernel/src/c.rs#pay", "copies": []});
        list(&mut two["targets"][1]["premises"]).push(other);
        let mut modules = faithful();
        side(
            &mut modules,
            "R",
            "",
            "/-- Pay. -/\ndef PayLaws : Prop := Usize64",
        );
        let pay = "\n/-- Pay. -/\ndef Pay : Prop := Usize64\n";
        let mut all = statements(State::Proved);
        let mut paid = all[0].clone();
        paid.name = "Krepi.Statements.R.PayLaws".into();
        (paid.theorem, paid.module) = ("Krepi.Proofs.R.laws".into(), "Krepi.Proofs.R.Main".into());
        all.push(paid);
        let terms = modules
            .get_mut("Krepi.Statements.Q.Terms")
            .expect("the module");
        let apart = std::mem::replace(
            terms,
            terms.replace("/-- The premise.", &format!("{pay}\n/-- The premise.")),
        );
        assert_eq!(
            found(&two, &modules, &all),
            [
                "target q: premise Krepi.Statements.Q.Pay: its module Krepi.Statements.Q.Terms also holds a premise of the target p"
            ]
        );
        let main = modules["Krepi.Statements.Q.Main"].replace("\n\nend", &format!("{pay}\nend"));
        modules.insert("Krepi.Statements.Q.Main".into(), main);
        modules.insert("Krepi.Statements.Q.Terms".into(), apart);
        assert_eq!(found(&two, &modules, &all), Vec::<String>::new());
    }

    /// The list `value`.
    fn list(value: &mut Value) -> &mut Vec<Value> {
        value.as_array_mut().expect("a list")
    }

    #[test]
    fn a_name_that_two_modules_declare_fails() {
        // The names of two private declarations are not the same.
        let mut modules = faithful();
        let other = "module\n\nnamespace Krepi.Statements\n\nprivate def Laws := 0\n\nend Krepi.Statements\n";
        modules.insert("Krepi.Spec.Other".into(), other.into());
        assert_eq!(compared(&modules), Vec::<String>::new());
        modules.insert("Krepi.Spec.Other".into(), other.replace("private ", ""));
        assert_eq!(
            compared(&modules),
            ["Krepi.Statements.Laws is declared in Krepi.Spec.Other and in Krepi.Statements.Basic"]
        );
    }

    #[test]
    fn each_committed_statement_is_found_by_its_name() {
        let tree = Tree::load(&repo::root()).expect("the repository is readable");
        let below = format!("{}/{}/", LAYOUT.project, LAYOUT.namespace);
        let lean = tree
            .texts()
            .filter(|(path, _)| path.starts_with(&below) && path.ends_with(".lean"));
        let module = |path: &str| {
            let file = path
                .trim_start_matches("verification/")
                .trim_end_matches(".lean");
            file.replace('/', ".")
        };
        let modules = Modules::from_iter(lean.map(|(path, text)| (module(path), text.to_string())));
        let (index, problems) = Index::new(&modules);
        assert_eq!(problems, Vec::<String>::new());
        let text =
            fs::read_to_string(repo::root().join(LAYOUT.statements)).expect("the statements");
        let statements = guard::load_statements(&text, &LAYOUT)
            .expect("statements")
            .statements;
        // The name of a refinement statement does not give its module.
        let refinements = "Krepi.Statements.";
        for statement in &statements {
            let (module, found) = index.find(&statement.name).expect(&statement.name);
            assert!(
                found
                    .proposition()
                    .is_some_and(|(binders, _)| binders.is_empty()),
                "{}",
                statement.name
            );
            let prefix = statement.name.rsplit_once('.').expect("a namespace").0;
            assert!(
                !statement.name.starts_with(refinements) || module != prefix,
                "{module}"
            );
        }
        assert!(
            statements
                .iter()
                .filter(|s| s.name.starts_with(refinements))
                .count()
                > 100
        );
    }
}
