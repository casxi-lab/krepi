//! The production functions of Rust sources: what one file defines, and the
//! inventory of the files that the `mod` declarations of a workspace reach
//! from its roots.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value as Json;
use syn::buffer::{Cursor, TokenBuffer};
use syn::ext::IdentExt;
use syn::parse::{ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::visit::{self, Visit};
use syn::{Attribute, Expr, Ident, Lit, Token, Type};

use super::repo::{self, Tree};

/// The method of the derived implementation of each standard trait.
pub const DERIVED: &str = "Clone:clone Debug:fmt PartialEq:eq Eq:assert_fields_are_eq PartialOrd:partial_cmp Ord:cmp Hash:hash Default:default";

/// A `mod` declaration, after its inline modules, each with its `#[path]`.
type Chain = Vec<(String, Option<String>)>;

/// What a file defines outside function bodies and test code: functions,
/// as `[<inline>::]...[<Owner>::]<name>` with whether they implement a trait,
/// derived methods, file modules with whether they are test code, problems.
#[derive(Debug, Default)]
pub struct Scan {
    functions: Vec<(String, bool)>,
    derived: Vec<String>,
    modules: Vec<(Chain, bool)>,
    problems: Vec<String>,
    inline: Chain,
    owner: Option<(Option<String>, bool)>,
    test: bool,
}

impl Scan {
    fn function(&mut self, attrs: &[Attribute], ident: &Ident) {
        let inline: String = self.inline.iter().map(|m| m.0.clone() + "::").collect();
        let function = match &self.owner {
            _ if self.test || is_test(attrs) => return,
            Some((None, _)) => return self.problems.push(format!("{inline}{ident}: no key")),
            Some((Some(owner), of_trait)) => (format!("{inline}{owner}::{ident}"), *of_trait),
            None => (format!("{inline}{ident}"), false),
        };
        self.functions.push(function);
    }

    fn derives<'a>(&mut self, attrs: &'a [Attribute], ident: &Ident) -> &'a [Attribute] {
        let inline: String = self.inline.iter().map(|m| m.0.clone() + "::").collect();
        let parse = Punctuated::<syn::Path, Token![,]>::parse_terminated;
        let derives = attrs.iter().filter(|attr| attr.path().is_ident("derive"));
        let paths = derives.flat_map(|attr| attr.parse_args_with(parse));
        for path in paths.flatten().filter(|_| !self.test && !is_test(attrs)) {
            let last = path.segments.last().map(|last| format!("{}:", last.ident));
            let mut pairs = DERIVED.split(' ');
            if let Some(method) = pairs.find_map(|pair| pair.strip_prefix(last.as_deref()?)) {
                self.derived.push(format!("{inline}{ident}::{method}"));
            }
        }
        attrs
    }
}

impl<'ast> Visit<'ast> for Scan {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        let attrs: &[Attribute] = match item {
            syn::Item::Fn(item) => return self.function(&item.attrs, &item.sig.ident),
            syn::Item::Struct(item) => self.derives(&item.attrs, &item.ident),
            syn::Item::Enum(item) => self.derives(&item.attrs, &item.ident),
            syn::Item::Union(item) => self.derives(&item.attrs, &item.ident),
            syn::Item::Const(item) => &item.attrs,
            syn::Item::Static(item) => &item.attrs,
            _ => &[],
        };
        if !is_test(attrs) {
            visit::visit_item(self, item);
        }
    }
    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        self.function(&item.attrs, &item.sig.ident);
    }
    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        if item.default.is_some() {
            self.function(&item.attrs, &item.sig.ident);
        }
    }
    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        if !is_test(&item.attrs) {
            let owner = (owner(&item.self_ty), item.trait_.is_some());
            let outer = self.owner.replace(owner);
            visit::visit_item_impl(self, item);
            self.owner = outer;
        }
    }
    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        if !is_test(&item.attrs) {
            let outer = self.owner.replace((Some(item.ident.to_string()), false));
            visit::visit_item_trait(self, item);
            self.owner = outer;
        }
    }
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let test = self.test || is_test(&item.attrs);
        let module = (item.ident.to_string(), path_of(&item.attrs));
        self.inline.push(module);
        let module = item.content.is_none().then(|| (self.inline.clone(), test));
        self.modules.extend(module);
        let outer = std::mem::replace(&mut self.test, test);
        visit::visit_item_mod(self, item);
        (self.test, _) = (outer, self.inline.pop());
    }
    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        let body = TokenBuffer::new2(item.mac.tokens.clone());
        let holds = |at: Cursor| at.ident().is_some_and(|(word, _)| word == "fn");
        let rules = item.mac.path.is_ident("macro_rules") && !self.test && !is_test(&item.attrs);
        if rules && finds(body.begin(), holds) {
            let name = item.ident.as_ref().map_or(String::new(), Ident::to_string);
            self.problems.push(format!("macro {name}: holds fn"));
        }
    }
}

/// Whether `attrs` hold `cfg(test)` in exactly this form.
pub fn is_test(attrs: &[Attribute]) -> bool {
    let test = |attr: &Attribute| attr.parse_args::<Ident>().is_ok_and(|word| word == "test");
    let mut cfgs = attrs.iter().filter(|attr| attr.path().is_ident("cfg"));
    cfgs.any(test)
}

/// The string of the first `#[path]` in `attrs`.
fn path_of(attrs: &[Attribute]) -> Option<String> {
    let attr = attrs.iter().find(|attr| attr.path().is_ident("path"))?;
    let value = &attr.meta.require_name_value().ok()?.value;
    let Expr::Lit(lit) = value else { return None };
    let Lit::Str(s) = &lit.lit else { return None };
    Some(s.value())
}

/// The last path segment of the self type `ty`, under `&`, `*` and `()`.
pub fn owner(ty: &Type) -> Option<String> {
    match ty {
        Type::Path(ty) => Some(ty.path.segments.last()?.ident.to_string()),
        Type::Reference(ty) => owner(&ty.elem),
        Type::Ptr(ty) => owner(&ty.elem),
        Type::Paren(ty) => owner(&ty.elem),
        _ => None,
    }
}

/// Whether `hit` holds at a token from `cursor` on, at any depth.
pub fn finds(cursor: Cursor, hit: fn(Cursor) -> bool) -> bool {
    let mut tokens = std::iter::successors(Some(cursor), |at| Some(at.token_tree()?.1));
    tokens.any(|at| hit(at) || at.any_group().is_some_and(|(group, ..)| finds(group, hit)))
}

/// Scans one file; an error when it does not parse or names `include`, raw
/// or not, which is how any macro call or import reaches `include!`.
pub fn scan(text: &str) -> Result<Scan, String> {
    let include = |at: Cursor| at.ident().is_some_and(|word| word.0.unraw() == "include");
    let parser = |input: ParseStream| Ok((finds(input.cursor(), include), input.parse()?));
    let parsed: syn::Result<(bool, syn::File)> = parser.parse_str(text);
    let (included, file) = parsed.map_err(|error| format!("does not parse: {error}"))?;
    let mut scan = Scan::default();
    scan.visit_file(&file);
    (!included).then_some(scan).ok_or("names include".into())
}

/// The file that `chain` names by the rules of rustc among `files`, from a
/// file at `at`: its directory, for `#[path]`, and that of the modules that it
/// declares, longer by its name unless it is a root, `mod.rs` or `#[path]`.
fn resolve(files: &BTreeMap<&str, Option<Scan>>, at: &(String, String), chain: &Chain) -> Found {
    let ((name, path), inline) = chain.split_last().expect("a declared module");
    let join = |dir: &str, part: &str| repo::join(dir, part).unwrap_or_default();
    let at = inline.iter().fold(at.clone(), |at, (module, path)| {
        let dir = path.as_ref().map(|path| join(&at.0, path));
        let dir = dir.unwrap_or_else(|| join(&at.1, module));
        (dir.clone(), dir)
    });
    let found = |file: String| files.contains_key(file.as_str()).then_some(file);
    let below = join(&at.1, name);
    let (flat, nested) = (format!("{below}.rs"), format!("{below}/mod.rs"));
    let file = match (path, found(flat.clone()), found(nested.clone())) {
        (Some(path), ..) => found(join(&at.0, path)).ok_or(format!("mod {name}: no {path:?}"))?,
        (None, Some(file), None) => return Ok((file, (at.1, below))),
        (None, None, Some(file)) => file,
        (None, None, None) => return Err(format!("mod {name}: no file {flat} or {nested}")),
        (None, Some(_), Some(_)) => return Err(format!("mod {name}: both {flat} and {nested}")),
    };
    let dir = repo::parent(&file).to_string();
    Ok((file, (dir.clone(), dir)))
}

type Found = Result<(String, (String, String)), String>;
pub type Problems = BTreeSet<String>;

/// The reached files, whether production code reaches each, and the keys;
/// and the paths of the modules of each production file below the root of
/// its crate, such as `a::b`, empty for a root.
#[derive(Debug, Default)]
pub struct Inventory {
    pub reached: BTreeMap<String, bool>,
    pub functions: BTreeSet<String>,
    pub derived: BTreeSet<String>,
    pub modules: BTreeMap<String, BTreeSet<String>>,
}

/// The inventory of the `.rs` files that `tree` tracks below `kernel` from the
/// `roots`, each with whether it is a production root; a file that two `mod`
/// declarations load is walked from both.
pub fn inventory(tree: &Tree, roots: &[(String, bool)], kernel: &str) -> (Inventory, Problems) {
    let (mut problems, mut scans) = (BTreeSet::new(), BTreeMap::new());
    let rust = |path: &&str| path.ends_with(".rs") && repo::is_within(path, kernel);
    for (path, _) in tree.entries().filter(|(path, _)| rust(path)) {
        let text = tree.text(path).ok_or("not a UTF-8 regular file".into());
        let scan = text.and_then(scan).map_err(|e| format!("{path}: {e}"));
        problems.extend(scan.as_ref().err().cloned());
        scans.insert(path, scan.ok());
    }
    let mut queue = Vec::new();
    for (root, production) in roots {
        let dir = repo::parent(root).to_string();
        problems.extend((!scans.contains_key(root.as_str())).then(|| format!("{root}: untracked")));
        queue.push((root.clone(), (dir.clone(), dir), *production, String::new()));
    }
    let (mut inventory, mut seen) = (Inventory::default(), BTreeSet::new());
    while let Some((file, at, production, module)) = queue.pop() {
        if !seen.insert((file.clone(), at.clone(), production)) {
            continue;
        }
        *inventory.reached.entry(file.clone()).or_default() |= production;
        let scan = scans.get(file.as_str()).and_then(Option::as_ref);
        for (chain, test) in scan.iter().flat_map(|scan| &scan.modules) {
            let names = chain.iter().map(|(name, _)| name.as_str());
            let below = (module.split("::").filter(|part| !part.is_empty()))
                .chain(names)
                .collect::<Vec<_>>()
                .join("::");
            match resolve(&scans, &at, chain) {
                Ok((file, at)) => queue.push((file, at, production && !test, below)),
                Err(problem) => _ = problems.insert(format!("{file}: {problem}")),
            }
        }
        if production {
            let modules = inventory.modules.entry(file.clone()).or_default();
            modules.insert(module.clone());
        }
        if let Some(scan) = scan.filter(|_| production) {
            problems.extend(scan.problems.iter().map(|p| format!("{file}: {p}")));
            let derived = scan.derived.iter().map(|d| format!("{file}#{d}"));
            inventory.derived.extend(derived);
            for (index, (name, _)) in scan.functions.iter().enumerate() {
                let named = |(other, _): &&(String, bool)| other == name;
                let same: Vec<_> = scan.functions.iter().filter(named).collect();
                let before = scan.functions[..index].iter().filter(named).count();
                let shared = same.len() > 1 && same.iter().any(|(_, of_trait)| !of_trait);
                let key = format!("{file}#{name}");
                problems.extend(shared.then(|| format!("{key}: {} functions", same.len())));
                let number = (before > 0).then(|| format!("#{}", before + 1));
                let key = key + &number.unwrap_or_default();
                inventory.functions.extend((!shared).then_some(key));
            }
        }
    }
    let reached = &inventory.reached;
    let unreached = scans.keys().filter(|file| !reached.contains_key(**file));
    problems.extend(unreached.map(|file| format!("{file}: no mod declaration reaches it")));
    (inventory, problems)
}

/// The roots of the targets of the kernel workspace in `cargo metadata`, as
/// paths below `kernel`, each with whether it is a production root.
pub fn roots(metadata: &Json, kernel: &str) -> Result<Vec<(String, bool)>, String> {
    let workspace = metadata["workspace_root"].as_str().unwrap_or_default();
    let packages = metadata["packages"].as_array().into_iter().flatten();
    let targets = packages.flat_map(|package| package["targets"].as_array().into_iter().flatten());
    let root = |target: &Json| {
        let path = target["src_path"].as_str().unwrap_or_default();
        let below = path.strip_prefix(workspace).filter(|r| r.starts_with('/'));
        let below = below.ok_or(format!("{path:?}: not below {workspace}"))?;
        let kind = target["kind"][0].as_str().unwrap_or_default();
        let production = !["test", "bench", "example", "custom-build"].contains(&kind);
        Ok((format!("{kernel}{below}"), production))
    };
    targets.map(root).collect()
}

#[cfg(test)]
pub(crate) mod tests {
    use serde_json::json;

    use super::*;

    /// The directory of the workspace of the tests.
    const WORKSPACE: &str = "kernel";

    /// The root of the library of the fixture crate.
    pub(crate) const LIB: &str = "kernel/demo/src/lib.rs";

    /// The input of the test `functions_are_found_with_owners` of the
    /// inventory of the CAS project, unchanged.
    const SOURCE: &str = r##"
//! Module docs mentioning fn fake() {}
use x::y;
/// A struct.
pub struct Field { p: u32 }
impl Field {
    pub fn new(p: u32) -> Self { let s = "fn not_a_function() {"; Self { p } }
    fn add(self, a: u32) -> u32 { let c = '{'; let r = r#"}"#; a + self.p }
}
impl<T: Clone> fmt::Display for Wrapper<T> where T: Copy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "x") }
}
pub(crate) fn helper<'a>(x: &'a str) -> &'a str {
    fn inner() {}
    x
}
mod nested { pub fn deep() {} }
#[cfg(test)]
mod tests { fn ignored() {} }
#[cfg(test)]
mod more_tests;
trait Domain { fn zero() -> Self; fn one() -> Self { Self::zero() } }
"##;

    /// The input of the test `derives_name_the_methods_they_define` of the
    /// inventory of the CAS project, whose last line is not an item.
    pub(crate) const DERIVES: &str = r##"
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Polynomial { variable: String }
/// An enumeration.
#[derive(Clone, Copy)]
#[allow(dead_code)]
pub enum Kind { A }
#[cfg(test)]
mod tests { #[derive(Clone)] struct Hidden; }
pub struct Plain;
#[cfg(test)]
#[derive(Default)]
struct Fixture;
mod inner { #[derive(std::hash::Hash, PartialOrd, Ord)] pub struct Deep; }
fn local() { #[derive(Clone)] struct Local; }
let s = "#[derive(Clone)] struct InString;";
"##;

    /// The names of the functions of a scan, in source order.
    fn names(scan: &Scan) -> Vec<&str> {
        scan.functions
            .iter()
            .map(|(name, _)| name.as_str())
            .collect()
    }

    /// The entries of a set, in order.
    fn list(set: &BTreeSet<String>) -> Vec<&str> {
        set.iter().map(String::as_str).collect()
    }

    /// The production root [`LIB`] and the further `roots`.
    pub(crate) fn roots(further: &[(&str, bool)]) -> Vec<(String, bool)> {
        let roots = [(LIB, true)].into_iter().chain(further.iter().copied());
        roots
            .map(|(root, production)| (root.to_string(), production))
            .collect()
    }

    /// The inventory of `files`, with the production root [`LIB`] and the
    /// further roots, and its problems.
    fn inventory_of(files: &[(&str, &str)], further: &[(&str, bool)]) -> (Inventory, Vec<String>) {
        let (inventory, problems) = inventory(&Tree::from_files(files), &roots(further), WORKSPACE);
        (inventory, problems.into_iter().collect())
    }

    #[test]
    fn functions_are_found_with_owners() {
        let scanned = scan(SOURCE).expect("the source parses");
        let functions = [
            "Field::new",
            "Field::add",
            "Wrapper::fmt",
            "helper",
            "nested::deep",
            "Domain::one",
        ];
        assert_eq!(names(&scanned), functions);
        let tests = scanned.modules.iter().filter(|(_, test)| *test);
        let tests = tests.map(|(chain, _)| chain.last().map(|(name, _)| name.as_str()));
        assert_eq!(Vec::from_iter(tests), [Some("more_tests")]);
        // In a crate, the module file is reached and keyed by its path.
        let files = [
            (LIB, "mod x;\n"),
            ("kernel/demo/src/x.rs", SOURCE),
            ("kernel/demo/src/x/more_tests.rs", "fn t() {}\n"),
        ];
        let (inventory, problems) = inventory_of(&files, &[]);
        assert_eq!(problems, Vec::<String>::new());
        let keys = BTreeSet::from(functions.map(|name| format!("kernel/demo/src/x.rs#{name}")));
        assert_eq!(inventory.functions, keys);
        assert!(!inventory.reached["kernel/demo/src/x/more_tests.rs"]);
    }

    #[test]
    fn test_module_files_are_not_production() {
        let files = [
            (
                "kernel/demo/src/lib.rs",
                "mod a;\nmod b;\n#[cfg(test)]\nmod support;\npub fn root() {}\n",
            ),
            (
                "kernel/demo/src/a.rs",
                "#[cfg(test)]\nmod tests;\nmod inner;\npub fn a() {}\n",
            ),
            ("kernel/demo/src/a/tests.rs", "fn a_test() {}\n"),
            ("kernel/demo/src/a/inner.rs", "pub fn inner() {}\n"),
            (
                "kernel/demo/src/b/mod.rs",
                "#[cfg(test)]\nmod tests;\npub fn b() {}\n",
            ),
            ("kernel/demo/src/b/tests/mod.rs", "fn b_test() {}\n"),
            ("kernel/demo/src/support.rs", "pub fn helper() {}\n"),
        ];
        let (inventory, problems) = inventory_of(&files, &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            list(&inventory.functions),
            [
                "kernel/demo/src/a.rs#a",
                "kernel/demo/src/a/inner.rs#inner",
                "kernel/demo/src/b/mod.rs#b",
                "kernel/demo/src/lib.rs#root"
            ]
        );
        let tests = inventory
            .reached
            .iter()
            .filter(|(_, production)| !**production);
        assert_eq!(
            Vec::from_iter(tests.map(|(file, _)| file.as_str())),
            [
                "kernel/demo/src/a/tests.rs",
                "kernel/demo/src/b/tests/mod.rs",
                "kernel/demo/src/support.rs"
            ]
        );
        assert_eq!(inventory.reached.len(), 7);
    }

    #[test]
    fn derives_name_the_methods_they_define() {
        let last = "let s = \"#[derive(Clone)] struct InString;\";\n";
        let source = DERIVES.replace(
            last,
            "const S: &str = \"#[derive(Clone)] struct InString;\";\n",
        );
        assert_ne!(source, DERIVES);
        assert_eq!(
            scan(&source).expect("the source parses").derived,
            [
                "Polynomial::clone",
                "Polynomial::fmt",
                "Polynomial::assert_fields_are_eq",
                "Polynomial::eq",
                "Kind::clone",
                "inner::Deep::hash",
                "inner::Deep::partial_cmp",
                "inner::Deep::cmp",
            ]
        );
        // Derived methods are recorded apart from the functions.
        let (inventory, problems) = inventory_of(&[(LIB, &source)], &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(inventory.derived.len(), 8);
        assert!(
            inventory
                .derived
                .contains("kernel/demo/src/lib.rs#inner::Deep::cmp")
        );
        assert_eq!(list(&inventory.functions), ["kernel/demo/src/lib.rs#local"]);
    }

    #[test]
    fn default_methods_are_keyed_by_their_trait() {
        let source =
            "trait Ring where Self: Field {\n    fn normalize(&self, _p: &mut u32) {}\n}\n";
        let (inventory, problems) =
            inventory_of(&[(LIB, "mod f;\n"), ("kernel/demo/src/f.rs", source)], &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            list(&inventory.functions),
            ["kernel/demo/src/f.rs#Ring::normalize"]
        );
    }

    #[test]
    fn test_attributes_end_at_their_type() {
        let source = r##"
#[cfg(test)]
struct Fixture { value: u32 }
pub fn after_struct() {}
#[cfg(test)]
enum Case { A, B }
#[derive(Clone)]
pub struct Kept { value: u32 }
pub fn after_enum() {}
#[cfg(test)]
#[derive(Clone)]
union Bits { a: u32 }
pub fn after_union() {}
fn merge(a: &Set, b: &Set) -> Set { a.union(b) }
"##;
        let scanned = scan(source).expect("the source parses");
        assert_eq!(
            names(&scanned),
            ["after_struct", "after_enum", "after_union", "merge"]
        );
        assert_eq!(scanned.derived, ["Kept::clone"]);
    }

    #[test]
    fn only_the_exact_form_of_cfg_test_marks_test_code() {
        let source = "#[cfg(all(test, unix))]\nfn a() {}\n#[cfg(not(test))]\nfn b() {}\n#[cfg(test)]\nfn c() {}\n\
            #[cfg_attr(test, allow(dead_code))]\nfn d() {}\nmod m {\n    #![cfg(test)]\n    fn e() {}\n}\n\
            #[cfg(test)]\nimpl S {\n    fn f() {}\n}\n#[cfg(test)]\ntrait T {\n    fn g() {}\n}\n";
        assert_eq!(
            names(&scan(source).expect("the source parses")),
            ["a", "b", "d"]
        );
    }

    #[test]
    fn a_test_module_file_named_by_a_path_attribute_is_reached_and_skipped() {
        let lib = "#[cfg(test)]\n#[path = \"checks/extra.rs\"]\nmod extra;\npub fn root() {}\n";
        let extra = (
            "kernel/demo/src/checks/extra.rs",
            "pub fn extra_check() {}\n",
        );
        let (inventory, problems) = inventory_of(&[(LIB, lib), extra], &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert!(!inventory.reached[extra.0]);
        assert_eq!(list(&inventory.functions), ["kernel/demo/src/lib.rs#root"]);
        // Without `#[cfg(test)]`, the file that the attribute names is
        // production code.
        let lib = lib.replace("#[cfg(test)]\n", "");
        let (inventory, problems) = inventory_of(&[(LIB, &lib), extra], &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            list(&inventory.functions),
            [
                "kernel/demo/src/checks/extra.rs#extra_check",
                "kernel/demo/src/lib.rs#root"
            ]
        );
    }

    #[test]
    fn a_file_with_include_fails() {
        for lib in [
            "include!(\"generated.rs\");\n",
            "pub fn f() -> u8 {\n    core::include!(\"value.rs\")\n}\n",
            "pub const S: &str = concat!(include!(\"name.rs\"), \"\");\n",
            // Each of the following reaches `include!` without writing
            // `include` right before `!`, and rustc accepts it.
            "pub fn f() -> &'static str {\n    r#include!(\"value.rs\")\n}\n",
            "use core::include as embed;\npub fn f() -> u8 {\n    embed!(\"value.rs\")\n}\n",
            "macro_rules! call {\n    ($m:ident) => {\n        $m!(\"value.rs\");\n    };\n}\ncall!(include);\n",
            // Any other use of the name fails as well.
            "pub fn include() {}\n",
        ] {
            let (_, problems) = inventory_of(&[(LIB, lib)], &[]);
            assert_eq!(problems, ["kernel/demo/src/lib.rs: names include"], "{lib}");
        }
        let lib = "pub const S: &str = include_str!(\"a.txt\");\npub const B: &[u8] = include_bytes!(\"b.bin\");\n\
            /// Not include!(\"a.rs\").\npub const T: &str = \"include!(\\\"a.rs\\\")\";\npub fn included() {}\n";
        let (inventory, problems) = inventory_of(&[(LIB, lib)], &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            list(&inventory.functions),
            ["kernel/demo/src/lib.rs#included"]
        );
    }

    #[test]
    fn functions_outside_function_bodies_are_found_in_initializers() {
        let lib = "pub struct S;\npub struct T;\nconst _: () = {\n    impl T {\n        pub fn hidden() {}\n    }\n};\n\
            pub static F: fn() = {\n    fn g() {}\n    g\n};\nimpl S {\n    pub const C: u8 = {\n        impl Clone for T {\n            \
            fn clone(&self) -> T {\n                T\n            }\n        }\n        1\n    };\n    pub fn after() {}\n}\n\
            pub struct A([u8; {\n    const fn n() -> usize {\n        1\n    }\n    n()\n}]);\n\
            #[cfg(test)]\nconst _: () = {\n    impl S {\n        fn skipped() {}\n    }\n};\n\
            pub fn outer() {\n    fn nested() {}\n}\n";
        let (inventory, problems) = inventory_of(&[(LIB, lib)], &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            list(&inventory.functions),
            [
                "kernel/demo/src/lib.rs#S::after",
                "kernel/demo/src/lib.rs#T::clone",
                "kernel/demo/src/lib.rs#T::hidden",
                "kernel/demo/src/lib.rs#g",
                "kernel/demo/src/lib.rs#n",
                "kernel/demo/src/lib.rs#outer"
            ]
        );
    }

    #[test]
    fn a_macro_whose_body_holds_fn_fails() {
        for lib in [
            "macro_rules! m {\n    () => {\n        pub fn made() {}\n    };\n}\nm!();\n",
            "macro_rules! m {\n    ($name:ident) => {\n        pub fn $name() {}\n    };\n}\n",
            "mod inner {\n    macro_rules! m {\n        () => {\n            static H: fn() = || {};\n        };\n    }\n}\n",
        ] {
            let (_, problems) = inventory_of(&[(LIB, lib)], &[]);
            assert_eq!(
                problems,
                ["kernel/demo/src/lib.rs: macro m: holds fn"],
                "{lib}"
            );
        }
        let lib = "macro_rules! m {\n    ($e:expr) => {\n        pub const X: u8 = $e;\n    };\n}\nm!(1);\n\
            #[cfg(test)]\nmacro_rules! t {\n    ($n:ident) => {\n        fn $n() {}\n    };\n}\n\
            #[cfg(test)]\nmod tests {\n    macro_rules! u {\n        () => {\n            fn u() {}\n        };\n    }\n}\n";
        assert_eq!(inventory_of(&[(LIB, lib)], &[]).1, Vec::<String>::new());
    }

    #[test]
    fn a_tracked_file_that_is_no_utf8_regular_file_fails() {
        let mut tree = Tree::from_files(&[(LIB, "")]);
        tree.insert(
            "kernel/demo/src/bad.rs",
            repo::Entry::File(vec![0xff, 0xfe, b'f', b'n']),
        );
        tree.insert(
            "kernel/demo/src/link.rs",
            repo::Entry::Symlink("lib.rs".into()),
        );
        let (_, problems) = inventory(&tree, &roots(&[]), WORKSPACE);
        assert_eq!(
            Vec::from_iter(problems),
            [
                "kernel/demo/src/bad.rs: no mod declaration reaches it",
                "kernel/demo/src/bad.rs: not a UTF-8 regular file",
                "kernel/demo/src/link.rs: no mod declaration reaches it",
                "kernel/demo/src/link.rs: not a UTF-8 regular file"
            ]
        );
    }

    #[test]
    fn a_file_that_no_mod_reaches_fails() {
        let files = [
            (LIB, "pub const A: u8 = 0;\n"),
            ("kernel/demo/src/orphan.rs", "pub fn lost() {}\n"),
            ("kernel/demo/build.rs", "fn main() {}\n"),
            ("kernel/demo/tests/it.rs", "#[test]\nfn it() {}\n"),
        ];
        let further = [
            ("kernel/demo/build.rs", false),
            ("kernel/demo/tests/it.rs", false),
        ];
        let (inventory, problems) = inventory_of(&files, &further);
        assert_eq!(
            problems,
            ["kernel/demo/src/orphan.rs: no mod declaration reaches it"]
        );
        assert_eq!(inventory.functions, BTreeSet::new());
    }

    #[test]
    fn methods_of_trait_implementations_with_one_name_are_numbered() {
        let lib = "pub struct A;\npub struct B;\npub struct C;\npub struct E;\n\
            impl From<A> for E {\n    fn from(_: A) -> E { E }\n}\n\
            impl From<B> for E {\n    fn from(_: B) -> E { E }\n}\n\
            impl From<C> for E {\n    fn from(_: C) -> E { E }\n}\n";
        let (inventory, problems) = inventory_of(&[(LIB, lib)], &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            list(&inventory.functions),
            [
                "kernel/demo/src/lib.rs#E::from",
                "kernel/demo/src/lib.rs#E::from#2",
                "kernel/demo/src/lib.rs#E::from#3"
            ]
        );
    }

    #[test]
    fn other_duplicate_keys_fail() {
        let free = "#[cfg(target_os = \"none\")]\npub fn f() {}\n#[cfg(not(target_os = \"none\"))]\npub fn f() {}\n";
        let methods = "pub struct S;\nimpl S {\n    pub fn clone(&self) -> S { S }\n}\nimpl Clone for S {\n    fn clone(&self) -> S { S }\n}\n";
        for (lib, key) in [(free, "f"), (methods, "S::clone")] {
            let (inventory, problems) = inventory_of(&[(LIB, lib)], &[]);
            assert_eq!(
                problems,
                [format!("kernel/demo/src/lib.rs#{key}: 2 functions")]
            );
            assert_eq!(inventory.functions, BTreeSet::new());
        }
    }

    #[test]
    fn a_method_of_a_self_type_without_a_path_fails() {
        let lib = "pub trait T {\n    fn t(&self);\n}\nimpl T for (u8, u8) {\n    fn t(&self) {}\n}\nimpl T for &mut [u8] {}\n";
        assert_eq!(
            inventory_of(&[(LIB, lib)], &[]).1,
            ["kernel/demo/src/lib.rs: t: no key"]
        );
        let lib = "pub trait T {\n    fn t(&self) {}\n}\nimpl T for &(Box<u8>) {\n    fn t(&self) {}\n}\nimpl T for *const u8 {\n    fn t(&self) {}\n}\n";
        let (inventory, problems) = inventory_of(&[(LIB, lib)], &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            list(&inventory.functions),
            [
                "kernel/demo/src/lib.rs#Box::t",
                "kernel/demo/src/lib.rs#T::t",
                "kernel/demo/src/lib.rs#u8::t"
            ]
        );
    }

    #[test]
    fn module_files_follow_the_rules_of_rustc() {
        let files = [
            (
                LIB,
                "mod a;\nmod n {\n    mod y;\n}\n#[path = \"other\"]\nmod o {\n    mod v;\n}\n#[path = \"../shared.rs\"]\nmod shared;\n",
            ),
            (
                "kernel/demo/src/a.rs",
                "mod m {\n    mod x;\n}\n#[path = \"p/q.rs\"]\nmod z;\n#[path = \"r\"]\nmod k {\n    mod u;\n}\n",
            ),
            ("kernel/demo/src/a/m/x.rs", "pub fn x() {}\n"),
            ("kernel/demo/src/n/y.rs", ""),
            ("kernel/demo/src/other/v.rs", ""),
            ("kernel/demo/shared.rs", "mod near;\n"),
            ("kernel/demo/near.rs", ""),
            ("kernel/demo/src/p/q.rs", "mod w;\n"),
            ("kernel/demo/src/p/w.rs", ""),
            ("kernel/demo/src/r/u.rs", ""),
        ];
        let (inventory, problems) = inventory_of(&files, &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(inventory.reached.len(), files.len());
        assert_eq!(list(&inventory.functions), ["kernel/demo/src/a/m/x.rs#x"]);
        let lib = "mod both;\nmod none;\n#[path = \"../../../outside.rs\"]\nmod out;\n";
        let files = [
            (LIB, lib),
            ("kernel/demo/src/both.rs", ""),
            ("kernel/demo/src/both/mod.rs", ""),
            ("outside.rs", ""),
        ];
        assert_eq!(
            inventory_of(&files, &[]).1,
            [
                "kernel/demo/src/both.rs: no mod declaration reaches it",
                "kernel/demo/src/both/mod.rs: no mod declaration reaches it",
                "kernel/demo/src/lib.rs: mod both: both kernel/demo/src/both.rs and kernel/demo/src/both/mod.rs",
                "kernel/demo/src/lib.rs: mod none: no file kernel/demo/src/none.rs or kernel/demo/src/none/mod.rs",
                "kernel/demo/src/lib.rs: mod out: no \"../../../outside.rs\"",
            ]
        );
        // A file that two declarations load is walked from both: `a.rs`
        // declares `a/c.rs` as `a` and, like a `mod.rs`, `c.rs` as `b`.
        let files = [
            (LIB, "mod a;\n#[path = \"a.rs\"]\nmod b;\n"),
            ("kernel/demo/src/a.rs", "mod c;\n"),
            ("kernel/demo/src/a/c.rs", "pub fn in_a() {}\n"),
            ("kernel/demo/src/c.rs", "pub fn in_b() {}\n"),
        ];
        let (inventory, problems) = inventory_of(&files, &[]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            list(&inventory.functions),
            ["kernel/demo/src/a/c.rs#in_a", "kernel/demo/src/c.rs#in_b"]
        );
    }

    #[test]
    fn files_take_the_most_important_way_that_reaches_them() {
        // A build script and the files that it reaches are checked, but
        // their functions are not production functions; a file that a
        // production root and a test root both reach is production code.
        let files = [
            (
                LIB,
                "#[path = \"shared.rs\"]\nmod shared;\npub fn root() {}\n",
            ),
            ("kernel/demo/src/shared.rs", "pub fn shared() {}\n"),
            ("kernel/demo/build.rs", "mod helper;\nfn main() {}\n"),
            ("kernel/demo/helper.rs", "pub fn help() {}\n"),
            (
                "kernel/demo/tests/it.rs",
                "#[path = \"../src/shared.rs\"]\nmod shared;\nfn it() {}\n",
            ),
        ];
        let further = [
            ("kernel/demo/tests/it.rs", false),
            ("kernel/demo/build.rs", false),
        ];
        let (inventory, problems) = inventory_of(&files, &further);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            list(&inventory.functions),
            [
                "kernel/demo/src/lib.rs#root",
                "kernel/demo/src/shared.rs#shared"
            ]
        );
        assert!(!inventory.reached["kernel/demo/helper.rs"]);
        assert!(inventory.reached["kernel/demo/src/shared.rs"]);
        // A root that is not tracked fails.
        let (_, problems) = inventory_of(&[], &[]);
        assert_eq!(problems, ["kernel/demo/src/lib.rs: untracked"]);
    }

    #[test]
    fn roots_are_read_from_cargo_metadata() {
        let target = |name: &str, kind: &str, path: &str| json!({"name": name, "kind": [kind], "src_path": format!("/r/kernel/{path}")});
        let metadata = |targets: Vec<Json>| json!({"workspace_root": "/r/kernel", "packages": [{"targets": targets}]});
        let all = metadata(vec![
            target("demo", "lib", "demo/src/lib.rs"),
            target("tool", "bin", "demo/src/main.rs"),
            target("it", "test", "demo/tests/it.rs"),
            target("e", "example", "demo/examples/e.rs"),
            target("b", "bench", "demo/benches/b.rs"),
            target("build-script-build", "custom-build", "demo/build.rs"),
            target("plugin", "proc-macro", "plugin/src/lib.rs"),
        ]);
        let expected = [
            ("kernel/demo/src/lib.rs", true),
            ("kernel/demo/src/main.rs", true),
            ("kernel/demo/tests/it.rs", false),
            ("kernel/demo/examples/e.rs", false),
            ("kernel/demo/benches/b.rs", false),
            ("kernel/demo/build.rs", false),
            ("kernel/plugin/src/lib.rs", true),
        ];
        assert_eq!(
            super::roots(&all, WORKSPACE),
            Ok(roots(&expected)[1..].to_vec())
        );
        for path in ["/r/user/x.rs", "/r/kernel-tools/x.rs"] {
            let outside = json!({"workspace_root": "/r/kernel", "packages": [{"targets": [{"kind": ["lib"], "src_path": path}]}]});
            assert_eq!(
                super::roots(&outside, WORKSPACE),
                Err(format!("\"{path}\": not below /r/kernel"))
            );
        }
    }

    #[test]
    fn the_modules_of_the_files_are_recorded() {
        let files = [
            (
                LIB,
                "mod a;\nmod inline { mod b; }\n#[path = \"other.rs\"]\nmod c;\n#[cfg(test)]\nmod tests;\n",
            ),
            ("kernel/demo/src/a.rs", "mod d;\n"),
            ("kernel/demo/src/a/d.rs", ""),
            ("kernel/demo/src/inline/b.rs", ""),
            ("kernel/demo/src/other.rs", ""),
            ("kernel/demo/src/tests.rs", ""),
        ];
        let (inventory, problems) = inventory_of(&files, &[]);
        assert_eq!(problems, Vec::<String>::new());
        let modules: Vec<(&str, Vec<&str>)> = (inventory.modules.iter())
            .map(|(file, modules)| (file.as_str(), modules.iter().map(String::as_str).collect()))
            .collect();
        assert_eq!(
            modules,
            [
                ("kernel/demo/src/a.rs", vec!["a"]),
                ("kernel/demo/src/a/d.rs", vec!["a::d"]),
                ("kernel/demo/src/inline/b.rs", vec!["inline::b"]),
                ("kernel/demo/src/lib.rs", vec![""]),
                ("kernel/demo/src/other.rs", vec!["c"]),
            ]
        );
    }

    #[test]
    fn a_file_at_the_root_declares_its_submodules_at_the_root() {
        // The inventory reads only below the kernel directory, so the files
        // are resolved from the repository root directly.
        let files = BTreeMap::from_iter(["a.rs", "b/mod.rs"].map(|file| (file, None)));
        let root = (String::new(), String::new());
        let declared = |name: &str| resolve(&files, &root, &vec![(name.to_string(), None)]);
        let at = |dir: &str, below: &str| (dir.to_string(), below.to_string());
        assert_eq!(declared("a"), Ok(("a.rs".to_string(), at("", "a"))));
        assert_eq!(declared("b"), Ok(("b/mod.rs".to_string(), at("b", "b"))));
        let missing = "mod c: no file c.rs or c/mod.rs";
        assert_eq!(declared("c"), Err(missing.to_string()));
    }
}
