//! Tests of the `abi` step: the committed files pass, and a change of one of
//! them, or of all alike where the inventory does not allow it, fails.

use super::*;
use crate::common::repo;

const FILES: [&str; 18] = [
    INVENTORY,
    TABLE,
    STATUSES,
    ABI,
    RIGHTS,
    SEGMENTS,
    MEMORY,
    WAITS,
    MESSAGES,
    LIFECYCLE,
    OBSERVING,
    FAULTS,
    PROTECTIONS,
    SLOTS,
    CLASSES,
    IMAGES,
    KERNEL_IMAGES,
    PROGRAMS,
];

/// A change of a file: a text in it, and what replaces the first one.
type Edit<'a> = (&'a str, &'a str, &'a str);

/// The committed files after `edits`.
fn edited(edits: &[Edit]) -> Tree {
    let root = repo::root();
    let texts = FILES.map(|file| {
        let mut text = std::fs::read_to_string(root.join(file)).expect("a committed file");
        for (_, from, to) in edits.iter().filter(|edit| edit.0 == file) {
            assert!(text.contains(from), "{file}: {from}");
            text = text.replacen(from, to, 1);
        }
        (file, text)
    });
    Tree::from_files(&texts.each_ref().map(|(file, text)| (*file, text.as_str())))
}

/// The place in `file` of `tree` of the first `text`, `skip` bytes after its
/// start.
fn place(tree: &Tree, file: &str, text: &str, skip: usize) -> String {
    let content = tree.text(file).expect("a text");
    let start = content.find(text).expect("a place") + skip;
    format!("{file}:{}", content[..start].matches('\n').count() + 1)
}

#[test]
fn the_step_passes_on_the_committed_files() {
    let mut facts = Facts::new();
    assert_eq!(run(&repo::root(), &mut facts), Ok(()));
    let [(name, count)] = &facts[..] else {
        panic!("{facts:?}");
    };
    assert_eq!(name, "operations");
    assert!(count.parse::<usize>().expect("a number") >= PUBLISHED.len());
}

/// Each operation that waits has a row for each outcome that it can end with, which
/// the step cannot know: it finds only an outcome without any row.
#[test]
fn each_operation_that_waits_has_the_rows_of_its_outcomes() {
    let text = std::fs::read_to_string(repo::root().join(INVENTORY)).expect("the inventory");
    let inventory: Inventory = toml::from_str(&text).expect("an inventory");
    let of = |operation: &str| {
        let rows = inventory.outcome.iter();
        let rows = rows.filter(|row| row.operation == operation);
        Vec::from_iter(rows.map(|row| row.outcome.as_str())).join(" ")
    };
    let ended = "Success Timeout PeerClosed Revoked";
    assert_eq!(of("call"), format!("{ended} StaleReference LoanDepth"));
    assert_eq!([of("receive"), of("wait")], [ended, ended]);
    assert_eq!(of("wait_set_wait"), "Success Timeout");
    assert_eq!(of("sleep"), "Success");
    assert_eq!(inventory.outcome.len(), 17);
}

/// The rows of a table, a line for each, whose cells `~` separates. `\n` in a
/// cell is a new line.
fn rows<const N: usize>(table: &str) -> Vec<[String; N]> {
    let cell = |cell: &str| cell.trim().replace("\\n", "\n");
    let row = |line: &str| Vec::from_iter(line.split('~').map(cell)).try_into();
    let rows = table.trim().lines().map(row);
    rows.map(|row| row.expect("as many cells")).collect()
}

#[test]
fn a_change_of_a_place_fails_at_its_line() {
    // What a change replaces and by what, the token that the step finds there
    // and the one of its source.
    let tables = [
        // The dispatch table: a number, a version, the count of the registers, a
        // register, an operation; an arm less, one more, the last one; a pattern,
        // a guard and a constant that the step does not know, a check before the
        // table, something after it, and the name of a parameter. Then a word of
        // `call`, a register of `wait_set_add`, and the outcome of a code.
        (
            TABLE,
            r"
            (1, 0x0010) ~ (1, 0x0014) ~ 0x0014 ~ 0x0010
            (1, 0x0012) ~ (2, 0x0012) ~ 2 ~ 1
            2, Call::Copy ~ 3, Call::Copy ~ 3 ~ 2
            accept(registers, 5 ~ accept(registers, 6 ~ 6 ~ 5
            badge = registers[3] ~ badge = registers[2] ~ 2 ~ 3
            1, Call::Close ~ 1, Call::Revoke ~ Revoke ~ Close
            (1, 0x0001) => accept(registers, 0, Call::Yield),\n        (1, 0x0002) ~ (1, 0x0002) ~ 0x0002 ~ 0x0001
            (1, 0x0012) ~ (1, 0x8001) => accept(registers, 0, Call::Yield),\n        (1, 0x0012) ~ 0x8001 ~ 0x0012
            _ => Err(Status::UnsupportedOperation) ~ _ => Err(Status::InvalidState) ~ InvalidState ~ UnsupportedOperation
            (1, 0x0013) ~ (1, 0x0013 | 0x0014) ~ | ~ )
            (1, 0x0013) ~ (1, 0x0013) if immediate == 0 ~ if ~ =>
            (1, 0x0013) ~ (1, REVOKE) ~ REVOKE ~ 0x0013
            if registers[7] != ~ if registers[8] == 0x8001 {\n        return Ok(Call::Yield);\n    }\n    if registers[7] != ~ 8 ~ 7
            Err(Status::UnsupportedOperation),\n    } ~ Err(Status::UnsupportedOperation),\n    }.or(Ok(Call::Yield)) ~ . ~ }
            syscall(immediate: u16 ~ syscall(number: u16 ~ number ~ immediate
            VERSION: u64 = 1 ~ VERSION: u64 = 2 ~ 2 ~ 1
            word0 = registers[1] ~ word0 = registers[2] ~ 2 ~ 1
            (1, 0x0042) => {\n            let position = registers[0] ~ (1, 0x0042) => {\n            let position = registers[1] ~ 1 ~ 0
            timeout: of_outcome(Outcome::Timeout) ~ timeout: of_outcome(Outcome::PeerClosed) ~ PeerClosed ~ Timeout
            ",
        ),
        // The type and the value of a status; the status of an error, that of one
        // in an operation, the component of one that it carries; another `match`,
        // and a statement and a method after a `match`; the status of an outcome.
        (
            STATUSES,
            r"
            code(self) -> u64 ~ code(self) -> u32 ~ u32 ~ u64
            PeerClosed => 13 ~ PeerClosed => 12 ~ 12 ~ 13
            LedgerError::LoanDepth => Status::NoCapacity ~ LedgerError::LoanDepth => Status::InvalidState ~ InvalidState ~ NoCapacity
            Request::SpawnCommit => Status::InvalidState ~ Request::SpawnCommit => Status::Overflow ~ Overflow ~ InvalidState
            Table(error) => of_page_tables ~ Table(error) => of_objects ~ of_objects ~ of_page_tables
            match error {\n        ObjectError ~ match *error {\n        ObjectError ~ * ~ error
            ObjectError::InvalidState => Status::InvalidState,\n    } ~ ObjectError::InvalidState => Status::InvalidState,\n    };\n    Status::Ok ~ ; ~ }
            LedgerError::LoanDepth => Status::NoCapacity,\n    } ~ LedgerError::LoanDepth => Status::NoCapacity,\n    }.max(Status::Ok) ~ . ~ }
            Revoked => 15,\n        } ~ Revoked => 15,\n        }.max(1) ~ . ~ }
            Outcome::Timeout => Status::TimedOut ~ Outcome::Timeout => Status::Revoked ~ Revoked ~ TimedOut
            ",
        ),
        // Constants of the inventory and of the core, one more, another item, and
        // an attribute.
        (
            ABI,
            r"
            COPY: u64 = 0x0010 ~ COPY: u64 = 0x0014 ~ 0x0014 ~ 0x0010
            OVERFLOW: u64 = 9 ~ OVERFLOW: u64 = 8 ~ 8 ~ 9
            VERSION: u64 = 1 ~ VERSION: u64 = 2 ~ 2 ~ 1
            = 0x40_2000_0000 ~ = 0x40_0000_0000 ~ 0x40_0000_0000 ~ 0x40_2000_0000
            READ_EXECUTE: u64 = 5 ~ READ_EXECUTE: u64 = 4 ~ 4 ~ 5
            GRANT: u64 = 4 ~ GRANT: u64 = 2 ~ 2 ~ 4
            INTERACTIVE: u64 = 1 ~ INTERACTIVE: u64 = 2 ~ 2 ~ 1
            THREAD_SLOT: u64 = 1 ~ THREAD_SLOT: u64 = 2 ~ 2 ~ 1
            SPAWN_GRANTS: u64 = 4 ~ SPAWN_GRANTS: u64 = 8 ~ 8 ~ 4
            MAX_CALL_PAGES: u64 = 512 ~ MAX_CALL_PAGES: u64 = 256 ~ 256 ~ 512
            WAIT_SET_SOURCES: u64 = 4 ~ WAIT_SET_SOURCES: u64 = 5 ~ 5 ~ 4
            EXECUTE: u64 = 4 ~ EXECUTE: u64 = 2 ~ 2 ~ 4
            CREATE: u64 = 16;\n ~ CREATE: u64 = 16;\n    pub const ALL: u64 = 31;\n ~ pub ~ }
            CREATE: u64 = 16;\n}\n ~ CREATE: u64 = 16;\n}\nuse core::u64;\n ~ use ~ <end>
            pub const COPY ~ #[cfg(test)]\n    pub const COPY ~ # ~ pub
            ",
        ),
        // The public values in the core.
        (
            WAITS,
            "WAIT_SET_SOURCES: usize = 4 ~ WAIT_SET_SOURCES: usize = 5 ~ 5 ~ 4",
        ),
        (
            MESSAGES,
            "TRANSFER_MOVE: u64 = 1 << 32 ~ TRANSFER_MOVE: u64 = 1 << 33 ~ 33 ~ 32",
        ),
        // The versions and the diagnostic numbers.
        (IMAGES, "VERSION: u64 = 1 ~ VERSION: u64 = 2 ~ 2 ~ 1"),
        (
            PROGRAMS,
            "
            VERSION: u64 = 1 ~ VERSION: u64 = 2 ~ 2 ~ 1
            CHECK: u64 = 0x8001 ~ CHECK: u64 = 0x8003 ~ 0x8003 ~ 0x8001
            FINISH: u64 = 0x8002 ~ FINISH: u64 = 0x8001 ~ 0x8001 ~ 0x8002
            STATE: u64 = 0x800e ~ STATE: u64 = 0x800f ~ 0x800f ~ 0x800e
            COUNTS: u64 = 0x800f ~ COUNTS: u64 = 0x800e ~ 0x800e ~ 0x800f
            ARM: u64 = 0x8010 ~ ARM: u64 = 0x8011 ~ 0x8011 ~ 0x8010
            FAULT: u64 = 0x8011 ~ FAULT: u64 = 0x8010 ~ 0x8010 ~ 0x8011
            HOLD: u64 = 0x8012 ~ HOLD: u64 = 0x8013 ~ 0x8013 ~ 0x8012
            HELD: u64 = 0x8013 ~ HELD: u64 = 0x8012 ~ 0x8012 ~ 0x8013
            LAST: u64 = 0x8014 ~ LAST: u64 = 0x8015 ~ 0x8015 ~ 0x8014
            WATCH: u64 = 0x8015 ~ WATCH: u64 = 0x8014 ~ 0x8014 ~ 0x8015
            STEP: u64 = 0x8016 ~ STEP: u64 = 0x8017 ~ 0x8017 ~ 0x8016
            SPOIL: u64 = 0x8017 ~ SPOIL: u64 = 0x8016 ~ 0x8016 ~ 0x8017
            WORD: u64 = 0x8018 ~ WORD: u64 = 0x8019 ~ 0x8019 ~ 0x8018
            DEPTH: u64 = 0x8019 ~ DEPTH: u64 = 0x8018 ~ 0x8018 ~ 0x8019
            MARK: u64 = 0x801a ~ MARK: u64 = 0x801b ~ 0x801b ~ 0x801a
            SETTLED: u64 = 0x801b ~ SETTLED: u64 = 0x801a ~ 0x801a ~ 0x801b
            CHECK: u64 ~ CHECK: Word ~ Word ~ u64
            ",
        ),
        // Values of the core that the step does not know.
        (
            RIGHTS,
            "
            GRANT: Rights = Rights(4 ~ GRANT: Rights = Rights(1 << 2 ~ << ~ )
            CREATE: Rights = Rights(16) ~ CREATE: Self = Self(16) ~ Self ~ Rights
            ",
        ),
        (
            SEGMENTS,
            "const READ: u64 = 4 ~ const READ: u64 = 1 << 2 ~ << ~ ;",
        ),
        // What the core fixes in a new process, and its classes: a number, a
        // class, and a number more.
        (
            SLOTS,
            "
            const PROCESS_SLOT: u64 = 0 ~ const PROCESS_SLOT: u64 = 2 ~ 2 ~ 0
            const THREAD_SLOT: u64 = 1 ~ const THREAD_SLOT: u64 = 2 ~ 2 ~ 1
            const SPAWN_GRANTS: usize = 4 ~ const SPAWN_GRANTS: usize = 8 ~ 8 ~ 4
            const SPAWN_GRANTS: usize ~ const SPAWN_GRANTS: u64 ~ u64 ~ usize
            ",
        ),
        (
            CLASSES,
            r"
            1 => Ok(Class::Interactive) ~ 3 => Ok(Class::Interactive) ~ 3 ~ 1
            2 => Ok(Class::Control) ~ 2 => Ok(Class::Interactive) ~ Interactive ~ Control
            _ => Err(CreationError::InvalidClass) ~ 3 => Ok(Class::Control),\n        _ => Err(CreationError::InvalidClass) ~ 3 ~ _
            ",
        ),
    ];
    let committed = edited(&[]);
    for (file, table) in tables {
        for [from, to, found, source] in rows(table) {
            let same = from
                .bytes()
                .zip(to.bytes())
                .take_while(|(from, to)| from == to);
            let at = place(&committed, file, &from, same.count());
            let problem = format!("{at}: `{found}`, and its source has `{source}`");
            assert_eq!(check(&edited(&[(file, &from, &to)])), Err(problem), "{to}");
        }
    }
}

#[test]
fn a_change_that_shows_elsewhere_fails_there() {
    // What a change replaces and by what, the text at the line of the problem,
    // which is in the second file, and the problem.
    let tables = [
        // An error in no row, a wildcard, an attribute, a constant of another
        // module, an error without an arm.
        (
            STATUSES,
            STATUSES,
            r"
            IpcError::Cycle ~ IpcError::Knot ~ IpcError::Knot ~ `IpcError :: Knot` has no row
            TableError::OutOfTables ~ _ ~ _ => Status::Overflow ~ `_` has no row
            LedgerError::LoanDepth ~ #[cfg(test)]\n        LedgerError::LoanDepth ~ #[cfg(test)] ~ `# [ cfg ( test ) ] LedgerError :: LoanDepth` has no row
            ObjectError::StaleReference ~ old::StaleReference ~ old::StaleReference ~ `old :: StaleReference` has no row
            WaitsError::WrongType => Status::WrongType,\n ~ ~ fn of_waits ~ no arm for `WrongType`
            ",
        ),
        // Arms of `query` that no value has, and values that no arm has.
        (
            OBSERVING,
            OBSERVING,
            r"
            State::Dead => 2, ~ State::Dead => 2, State::Lost => 3, ~ State::Lost ~ `State :: Lost` has no row
            Reason::Faulted => 3 ~ _ => 3 ~ _ => 3 ~ `_` has no row
            ",
        ),
        (
            FAULTS,
            FAULTS,
            r"
            FaultRecord::Undefined => ~ FaultRecord::Lost => classed(10, 0), FaultRecord::Undefined => ~ FaultRecord::Lost ~ `FaultRecord :: Lost` has no row
            FaultRecord::SpAlignment => classed(5, 0x26), ~ ~ fn stored ~ no arm for `SpAlignment`
            cause: 9 ~ cause: 8 ~ cause: 8 ~ `8`, and its source has `9`
            ",
        ),
        // Sources that a place does not follow.
        (
            RIGHTS,
            ABI,
            "WAIT: Rights = Rights(2) ~ WAIT: Rights = Rights(4) ~ WAIT: u64 = 2 ~ `2`, and its source has `4`",
        ),
        (
            SEGMENTS,
            ABI,
            "READ_WRITE: u64 = 6 ~ READ_WRITE: u64 = 7 ~ READ_WRITE: u64 ~ `6`, and its source has `7`",
        ),
        (
            MEMORY,
            ABI,
            "MAX_CALL_PAGES: u64 = 512 ~ MAX_CALL_PAGES: u64 = 256 ~ MAX_CALL_PAGES: u64 ~ `512`, and its source has `256`",
        ),
        (
            PROTECTIONS,
            ABI,
            "WRITE: u64 = 2 ~ WRITE: u64 = 8 ~ WRITE: u64 = 2 ~ `2`, and its source has `8`",
        ),
        (
            IMAGES,
            PROGRAMS,
            "FINISH: u64 = 0x8002 ~ FINISH: u64 = 0x8003 ~ FINISH: u64 ~ `0x8002`, and its source has `0x8003`",
        ),
        (
            KERNEL_IMAGES,
            PROGRAMS,
            "COUNTS: u64 = 0x800f ~ COUNTS: u64 = 0x8010 ~ COUNTS: u64 ~ `0x800f`, and its source has `0x8010`",
        ),
        (
            INVENTORY,
            TABLE,
            r#"x4 = "flags" ~ x4 = "access" ~ let flags ~ `flags`, and its source has `access`"#,
        ),
        // A row of an error for every operation beside one for an operation.
        (
            INVENTORY,
            STATUSES,
            r#"operation = "spawn_commit", ~ ~ Request::SpawnCommit => ~ `Request`, and its source has `Status`"#,
        ),
        // An outcome that no row has.
        (
            INVENTORY,
            STATUSES,
            r#"{ operation = "call", outcome = "LoanDepth", status = "NO_CAPACITY" }, ~ ~ Outcome::Refused(DeliveryError::LoanDepth) ~ `Outcome :: Refused ( DeliveryError :: LoanDepth )` has no row"#,
        ),
    ];
    for (file, other, table) in tables {
        for [from, to, text, what] in rows(table) {
            let tree = edited(&[(file, &from, &to)]);
            let problem = format!("{}: {what}", place(&tree, other, &text, 0));
            assert_eq!(check(&tree), Err(problem), "{to}");
        }
    }
}

#[test]
fn a_name_that_is_not_once_in_its_place_fails() {
    // What a change replaces and by what, and the problem of the file: a constant
    // that is not there, one that is twice and one in a module; a function in a
    // module, in a macro and in the `impl` of a trait; a right beside the others;
    // and an arm without its arrow, after which nothing but the end is left.
    let tables = [
        (
            SEGMENTS,
            "const READ: u64 ~ const R: u64 ~ not one `const READ` in its place",
        ),
        (
            IMAGES,
            r"
            /// The CPU of ~ const CHECK: u64 = 0x8001;\n/// The CPU of ~ not one `const CHECK` in its place
            ",
        ),
        (
            PROGRAMS,
            "
            pub const CHECK: u64 = 0x8001; ~ mod old { const CHECK: u64 = 0x8001; } ~ not one `const CHECK` in its place
            ",
        ),
        (
            TABLE,
            r"
            pub(crate) fn syscall(immediate: u16, registers: &[u64; 9]) ~ mod old { fn syscall() {} }\npub(crate) fn decode() ~ not one `fn syscall` in its place
            ",
        ),
        (
            STATUSES,
            r"
            fn of_ledger(error: LedgerError) ~ skip! { fn of_ledger() {} }\nfn ledger() ~ not one `fn of_ledger` in its place
            impl Status { ~ impl Old for Status { ~ not one `impl Status {` in its place
            const fn code(self) ~ const fn value(self) ~ not one `fn code` in its place
            ",
        ),
        (
            RIGHTS,
            r"
            /// A handle: ~ const ALL: Rights = Rights(31);\n/// A handle: ~ a right outside `impl Rights`
            ",
        ),
    ];
    for (file, table) in tables {
        for [from, to, what] in rows(table) {
            let problem = Err(format!("{file}: {what}"));
            assert_eq!(check(&edited(&[(file, &from, &to)])), problem, "{to}");
        }
    }
    let arrow = "CreationError::Ipc(error) =>";
    let given = check(&edited(&[(STATUSES, arrow, "CreationError::Ipc(error)")]));
    let problem = "a file ends, and its source has `=>`";
    assert_eq!(given, Err(problem.into()));
}

#[test]
fn a_row_that_no_place_follows_fails_in_each() {
    let tree = edited(&[(INVENTORY, "number = 0x0010", "number = 0x0014")]);
    let differs = "`0x0010`, and its source has `0x0014`";
    let problems = [
        format!("{INVENTORY}: 0x0010 is published as copy since 1"),
        format!("{}: {differs}", place(&tree, TABLE, "(1, 0x0010)", 0)),
        format!("{}: {differs}", place(&tree, ABI, "COPY: u64", 0)),
    ];
    assert_eq!(check(&tree), Err(problems.join("\n")));
    // The number of a class, of a slot and of a public value, in the core and in
    // `krepi-abi`.
    let table = r#"
        "CONTROL", value = 2 ~ "CONTROL", value = 3 ~ 2 => Ok ~ CONTROL: u64 ~ `2`, and its source has `3`
        "THREAD_SLOT", value = 1 ~ "THREAD_SLOT", value = 5 ~ THREAD_SLOT: u64 ~ THREAD_SLOT: u64 ~ `1`, and its source has `5`
        "WAIT_SET_SOURCES", value = 4 ~ "WAIT_SET_SOURCES", value = 5 ~ WAIT_SET_SOURCES: usize ~ WAIT_SET_SOURCES: u64 ~ `4`, and its source has `5`
        "TRANSFER_MOVE", value = 0x1_0000_0000 ~ "TRANSFER_MOVE", value = 0x2_0000_0000 ~ TRANSFER_MOVE: u64 ~ TRANSFER_MOVE: u64 ~ `32`, and its source has `33`
    "#;
    let files = [CLASSES, SLOTS, WAITS, MESSAGES];
    for ([from, to, core, abi, differs], file) in rows(table).into_iter().zip(files) {
        let tree = edited(&[(INVENTORY, &from, &to)]);
        let problems = [(file, core), (ABI, abi)];
        let problems =
            problems.map(|(file, text)| format!("{}: {differs}", place(&tree, file, &text, 0)));
        assert_eq!(check(&tree), Err(problems.join("\n")), "{to}");
    }
    // The status of an outcome, in the row of each operation that has it.
    let edit = (INVENTORY, "status = \"TIMED_OUT\"", "status = \"REVOKED\"");
    let tree = edited(&[edit; 4]);
    let at = place(&tree, STATUSES, "Outcome::Timeout =>", 0);
    let problem = format!("{at}: `TimedOut`, and its source has `Revoked`");
    assert_eq!(check(&tree), Err(problem));
}

/// Another number in the row of a value of `query` or `watch` fails in the core and in
/// `krepi-abi`, so each of the 21 is compared with both.
#[test]
fn each_public_value_of_a_process_is_compared_with_the_core() {
    let text = std::fs::read_to_string(repo::root().join(INVENTORY)).expect("the inventory");
    let inventory: Inventory = toml::from_str(&text).expect("an inventory");
    let values = &inventory.value[2..];
    assert_eq!((&*values[0].name, values.len()), ("WATCH_SLOTS", 21));
    for Named { name, value } in values {
        let other = value + 7000;
        let [from, to] = [*value, other].map(|value| format!("\"{name}\", value = {value}"));
        let problems = check(&edited(&[(INVENTORY, &from, &to)])).expect_err("the step fails");
        let [core, abi] = Vec::from_iter(problems.lines())[..] else {
            panic!("{name}: {problems}");
        };
        assert!(core.starts_with("kernel/src/lifecycle"), "{core}");
        assert!(core.contains(&other.to_string()), "{core}");
        let differs = format!("`{value}`, and its source has `{other}`");
        assert!(abi.starts_with(ABI) && abi.ends_with(&differs), "{abi}");
    }
}

/// The first problem of the inventory after `edits`.
fn first_problem(edits: &[Edit]) -> String {
    let problems = check(&edited(edits)).expect_err("the step fails");
    let first = problems.lines().next().expect("a line");
    let what = first.strip_prefix("kernel/abi/inventory.toml: ");
    what.expect(&problems).to_string()
}

#[test]
fn a_number_or_a_value_that_every_place_has_fails_in_the_inventory() {
    for (number, what) in [
        ("0x0000", "revoke: 0x0000 is above 0x7fff or 0"),
        ("0x8000", "revoke: 0x8000 is above 0x7fff or 0"),
        ("0x0012", "the operation 0x0012 is there twice"),
        ("0x0014", "0x0013 is published as revoke since 1"),
        ("0x7fff", "0x0013 is published as revoke since 1"),
    ] {
        let edits = [
            (INVENTORY, "number = 0x0013", &*format!("number = {number}")),
            (TABLE, "(1, 0x0013)", &*format!("(1, {number})")),
            (
                ABI,
                "REVOKE: u64 = 0x0013",
                &*format!("REVOKE: u64 = {number}"),
            ),
        ];
        assert_eq!(first_problem(&edits), what);
    }
    for value in ["14", "12"] {
        let edits = [
            (INVENTORY, "value = 15", &*format!("value = {value}")),
            (STATUSES, "Revoked => 15", &*format!("Revoked => {value}")),
            (
                ABI,
                "REVOKED: u64 = 15",
                &*format!("REVOKED: u64 = {value}"),
            ),
        ];
        let what = format!("the status {value} is there twice");
        assert_eq!(first_problem(&edits), what);
    }
}

#[test]
fn a_wrong_row_of_the_inventory_fails() {
    // What a change replaces and by what, and the first problem.
    let table = r#"
        name = "revoke" ~ name = "undo" ~ 0x0013 is published as revoke since 1
        name = "create_endpoint" ~ name = "endpoint" ~ 0x0020 is published as create_endpoint since 1
        number = 0x0021 ~ number = 0x0027 ~ 0x0021 is published as create_notification since 1
        name = "spawn_begin" ~ name = "begin" ~ 0x0022 is published as spawn_begin since 1
        number = 0x0024 ~ number = 0x0027 ~ 0x0024 is published as spawn_grant since 1
        number = 0x0025 ~ number = 0x0027 ~ 0x0025 is published as spawn_commit since 1
        name = "spawn_abort" ~ name = "abort" ~ 0x0026 is published as spawn_abort since 1
        name = "reserve" ~ name = "hold" ~ 0x0050 is published as reserve since 1
        number = 0x0030 ~ number = 0x0037 ~ 0x0030 is published as call since 1
        number = 0x0031 ~ number = 0x0037 ~ 0x0031 is published as receive since 1
        name = "reply" ~ name = "answer" ~ 0x0032 is published as reply since 1
        name = "signal" ~ name = "notify" ~ 0x0040 is published as signal since 1
        number = 0x0041 ~ number = 0x0047 ~ 0x0041 is published as wait since 1
        name = "wait_set_add" ~ name = "add" ~ 0x0042 is published as wait_set_add since 1
        name = "wait_set_remove" ~ name = "remove" ~ 0x0043 is published as wait_set_remove since 1
        number = 0x0044 ~ number = 0x0047 ~ 0x0044 is published as wait_set_wait since 1
        number = 0x0051 ~ number = 0x0057 ~ 0x0051 is published as commit since 1
        name = "decommit" ~ name = "uncommit" ~ 0x0052 is published as decommit since 1
        number = 0x0053 ~ number = 0x0057 ~ 0x0053 is published as mprotect since 1
        name = "release" ~ name = "free" ~ 0x0054 is published as release since 1
        number = 0x0013\nsince = 1 ~ number = 0x0013\nsince = 0 ~ revoke: no version 0
        number = 0x0013\nsince = 1 ~ number = 0x0013\nsince = 2 ~ revoke: no version 2
        reserved_statuses = [12] ~ reserved_statuses = [] ~ the status 12 is not reserved
        name = "close" ~ name = "copy" ~ the operation copy is there twice
        name = "UNSUPPORTED_VERSION" ~ name = "DEADLOCK" ~ the status DEADLOCK is there twice
        name = "TRANSFER_MOVE" ~ name = "WAIT_SET_SOURCES" ~ the value WAIT_SET_SOURCES is there twice
        operation = "sleep" ~ operation = "nap" ~ Success of nap: no such operation
        operation = "sleep" ~ operation = "wait" ~ the outcome Success of wait is there twice
        outcome = [ ~ outcome = [{ operation = "call", outcome = "Cancelled", status = "OK" }, ~ Cancelled of call: no thread gets this outcome
        status = "PEER_CLOSED" ~ status = "GONE" ~ PeerClosed of call has no defined status
        status = "TIMED_OUT" ~ status = "REVOKED" ~ Timeout of receive has another status than before
        "INTERACTIVE", value = 1 ~ "INTERACTIVE", value = 0 ~ the class 0 is there twice
        errors = ["QuotaExceeded"] ~ errors = ["QuotaExceeded", "PoolExhausted"] ~ the error objects.PoolExhausted is there twice
        ["QuotaExceeded"], status = "OVERFLOW" ~ ["QuotaExceeded"], status = "QUOTA" ~ objects.QuotaExceeded has neither a defined status nor `wraps`
        ["QuotaExceeded"], status = "OVERFLOW" ~ ["QuotaExceeded"] ~ objects.QuotaExceeded has neither a defined status nor `wraps`
        "capabilities", wraps = ~ "capabilities", status = "OVERFLOW", wraps = ~ capabilities.Object has neither a defined status nor `wraps`
        "capabilities", wraps = ~ "capabilities", status = "QUOTA", wraps = ~ capabilities: a row of neither kind
        "capabilities", wraps = ~ "capabilities", operation = "copy", wraps = ~ capabilities: a row of neither kind
        "capabilities", wraps = ~ "capabilities", internal = true, wraps = ~ capabilities: a row of neither kind
        "capabilities", wraps = ~ "capabilities", errors = ["Full"], wraps = ~ capabilities: a row of neither kind
        "capabilities", wraps = { Object = "objects" } ~ "capabilities", status = "OVERFLOW" ~ capabilities: a row of neither kind
        x0 = "deadline" ~ x1 = "deadline" ~ sleep: a register not from x0 on
        x4 = "flags" ~ x4 = "flags", x5 = "a", x6 = "b" ~ spawn_segment: a register not from x0 on
        { x1 = "handle" }\nrights = { source = ["GRANT"] } ~ { x0 = "handle" }\nrights = {} ~ copy: a register not from x1 on
    "#;
    for [from, to, what] in rows(table) {
        assert_eq!(first_problem(&[(INVENTORY, &from, &to)]), what);
    }
    // A version that the ABI has, but not that of the published operation.
    let [from, to] = [1, 2].map(|since| format!("number = 0x0013\nsince = {since}"));
    let edits = [
        (INVENTORY, "\nversion = 1", "\nversion = 2"),
        (INVENTORY, &*from, &*to),
    ];
    let what = "0x0013 is published as revoke since 1";
    assert_eq!(first_problem(&edits), what);
    // Names that an operation cannot use: as an argument with rights, a name that
    // is none and a right; as a right, an operation and an error; as an error, an
    // argument, a right, and errors in no row, from no program, of another
    // operation and of a component.
    let table = r#"
        { handle = [] } ~ { slot = [] } ~ close: slot is no argument
        { handle = [] } ~ { GRANT = [] } ~ close: GRANT is no argument
        ["REVOKE"] ~ ["COPY"] ~ revoke: COPY is no right or argument
        ["REVOKE"] ~ ["capabilities.NoCapability"] ~ revoke: capabilities.NoCapability is no right or argument
        ["waits.GenerationExhausted"] ~ ["deadline"] ~ sleep: deadline is no error for a program
        ["waits.GenerationExhausted"] ~ ["GRANT"] ~ sleep: GRANT is no error for a program
        ["waits.GenerationExhausted"] ~ ["waits.Exhausted"] ~ sleep: waits.Exhausted is no error for a program
        ["waits.GenerationExhausted"] ~ ["waits.WrongPool"] ~ sleep: waits.WrongPool is no error for a program
        ["waits.GenerationExhausted"] ~ ["loader.Capacity"] ~ sleep: loader.Capacity is no error for a program
        ["waits.GenerationExhausted"] ~ ["ipc.Waits"] ~ sleep: ipc.Waits is no error for a program
    "#;
    for [from, to, what] in rows(table) {
        assert_eq!(first_problem(&[(INVENTORY, &from, &to)]), what);
    }
    // A field that lacks, one that the format does not have, and a component
    // without a function.
    let table = r#"
        number = 0x0013\nsince = 1 ~ number = 0x0013 ~ missing field `since`
        value = 15 ~ value = 15, note = 1 ~ unknown field `note`
        value = [ ~ value = [{ name = "STATE_LOST", value = 3 }, ~ no arm for `Lost`
        value = [ ~ value = [{ name = "CAUSE_LOST", value = 10 }, ~ no arm for `Lost`
        value = [ ~ value = [{ name = "QUERY_LOST", value = 2 }, ~ not one `if selector == 20 {
        error = [ ~ error = [{ component = "futexes", errors = ["Full"], status = "OVERFLOW" }, ~ status.rs: no function of_futexes
        error = [ ~ error = [{ component = "outcome", errors = ["Timeout"], status = "OVERFLOW" }, ~ an error in the place of an outcome
    "#;
    for [from, to, what] in rows(table) {
        let problems = check(&edited(&[(INVENTORY, &from, &to)])).expect_err("the step fails");
        assert!(problems.contains(&what), "{problems}");
    }
}

/// The committed files with `count` more operations, which every place has.
fn with_more(count: usize) -> Tree {
    let (mut rows, mut arms, mut constants) = (String::new(), String::new(), String::new());
    for number in 0x7000..0x7000 + count {
        rows += &format!(
            "[[operation]]\nname = \"more_{number}\"\nnumber = {number}\nsince = 1\n\
             arguments = {{ x0 = \"at\" }}\nresults = {{}}\nrights = {{}}\nerrors = []\n"
        );
        arms += &format!(
            "(1, {number:#06x}) => {{ let at = registers[0]; \
             accept(registers, 1, Call::More{number} {{ at }}) }}\n"
        );
        constants += &format!("pub const MORE_{number}: u64 = {number:#06x};\n");
    }
    let mut tree = edited(&[
        (TABLE, "_ => Err(", &format!("{arms}_ => Err(")),
        (
            ABI,
            "}\n\n/// The statuses",
            &format!("{constants}}}\n\n/// The statuses"),
        ),
    ]);
    let text = tree.text(INVENTORY).expect("a text").to_string() + &rows;
    tree.insert(INVENTORY, repo::Entry::File(text.into()));
    tree
}

#[test]
fn the_inventory_may_grow_to_40_operations_but_loses_none() {
    let count = check(&edited(&[])).expect("the committed files pass");
    assert_eq!(check(&with_more(1)), Ok(count + 1));
    assert_eq!(check(&with_more(40 - count)), Ok(40));
    let problem = format!("{INVENTORY}: more than 40 operations");
    assert_eq!(check(&with_more(41 - count)), Err(problem));
    // Without the row of `close`, which every other place lacks as well.
    let mut tree = edited(&[
        (ABI, "pub const CLOSE: u64 = 0x0012;", ""),
        (
            TABLE,
            "(1, 0x0012) => {\n            let handle = registers[0];\n            \
             accept(registers, 1, Call::Close { handle })\n        }",
            "",
        ),
    ]);
    let text = tree.text(INVENTORY).expect("a text");
    let rows = text.split_inclusive("[[operation]]\n");
    let kept = rows.filter(|row| !row.starts_with("name = \"close\""));
    let kept = String::from_iter(kept);
    tree.insert(INVENTORY, repo::Entry::File(kept.into()));
    let problem = format!("{INVENTORY}: 0x0012 is published as close since 1");
    assert_eq!(check(&tree), Err(problem));
}
