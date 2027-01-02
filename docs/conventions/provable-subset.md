# Provable Rust subset

This convention states how the code of the modules that proofs are to cover
is written: which constructs to avoid because the pinned extraction tools
reject them, leave them unproved or fail on them in Lean, which names and
shapes near them translate, what to write instead, and the design rules that
keep the code provable.
[Formal verification](../formal-verification.md) describes the tools, the
qualification of code shapes and the proof gate. The
[SMP design rules](smp.md) bind these modules as they bind all code.

## Scope

The convention binds the code of the following modules. They are modules
of the provable core, the root package of the kernel workspace, whose
library is in `kernel/src/`; the
[module order](../architecture.md#module-order-in-the-core) of the core
names the module of each role. Each is named here by its role, and the
`paths` block of its component's `contract.md` fixes its source paths, also
that of a module whose source is outside `kernel/src/`
([mechanical checks](#mechanical-checks)).

| Module | Role |
| --- | --- |
| fdt | Bounded parsing of the device tree that the firmware hands to the kernel |
| Page-table logic | Building and changing translation tables: descriptors, attributes, address arithmetic and how each write changes the mapping; the stores into live tables and the barrier, cache and TLB instructions are in adapters |
| Objects | The object table: slots, generations, boot-time capacities, metadata quotas and write-set transactions |
| Address spaces | The ASIDs of the address spaces of processes with their release plans, the table pool, the EL0 layout and the range check of user buffers, the classes of exceptions and user faults, and the boot-bundle directory with the plan of the root and its boot information; the entry from EL0, the return to it and the register writes are in adapters |
| Context | The saved user context of a thread: its layout, its initial value, its validation before the kernel restores it and the write of the results of a call; the save and restore of its FP/SIMD and TLS registers are in adapters |
| Scheduling ledger | The budget ledger of scheduling: budgets, charges and replenishment, apart from run-queue selection and preemption |
| Capabilities | Per-process capability tables: lookup, copy, delegation and revocation |
| IPC | Call, receive and reply, one-shot reply rights, capability transfer and budget lending |
| Waits and notifications | Notifications, timeouts and wait sets |
| ABI dispatch | The dispatch of system calls from operation numbers to their handlers |
| Loader `validate` | The validation of a segment description before the kernel maps it |
| Creation | The creation of endpoints, notifications and child processes, with the charge to the caller's metadata quota |
| VM | VM objects of a single thread: `reserve`, `commit`, `decommit`, `mprotect` and `release` |
| Lifecycle state machine | The life of a process: alive, dying, dead and reaped |

- The rules apply from the first change of such a module, whether or not a
  proof target is registered for it, and to new, ported and redesigned code
  alike ([porting](porting.md#rules-for-a-port)).
- The list holds the components for which the project's verification plan,
  kept in its coordination records, plans a specification, and it changes
  when that plan changes.
- The `Extractability` section of each component's `contract.md` states
  which of its code follows this convention and lists its source paths,
  which the [mechanical checks](#mechanical-checks) read
  ([component documents](documentation.md#component-documents)). The
  change that adds or moves a module of the list writes its paths there.
  Every `.rs` file below `kernel/src/` that production code reaches is
  listed in the `paths` block of some contract, and the `manifests` step of
  `cargo xtask check` fails on one that is not.

## Constructs and alternatives

With the pinned tools, the constructs below stop extraction, leave unproved
declarations or fail in Lean, but for two: the reduced shape of R5
translates, and R6 states which names two targets may share. Each item
states what the tools do with it, a minimal example, the alternative to
write instead and its qualification reference. Paths in the prototype tree
are at `prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e`, and paths in
the CAS project at `cas-project@bc5e9dea08b4b8ae5e7a4f72c56ca20b311544e6`.

**Tool versions.** The outcomes are those of the tools that krepi pins
([tools](../formal-verification.md#tools)), as its qualification cases record
them, unless an item says otherwise. Two sources with earlier tools are named
where they are used: the prototype tree, and the qualification cases and the
Code shapes section of the CAS project. Both ran Lean 4.31.0, Charon
`798016509139eb51f0d764645f76d068d34ba5f6` and Aeneas
`d119a474f852781f8ae88a85424f2f8ba8407b82` with reviewed patches; the
prototype pins them in `verification/object-waits/toolchain.json` and
`verification/object-waits/lean-toolchain`, the CAS project in
`verification/toolchain.json`. The rejection of the stop path of the
prototype (R5) was observed with those tools alone. Other pins can change an
outcome, and qualification checks again only the shapes that its cases
record.

**Qualification references.** Each item names the case of krepi's
`verification/qualification/cases.json` that records it with the pinned
tools ([tools](../formal-verification.md#tools)), from
`r1-function-item-value` to `r9-lean-keyword-binding`. The case `cfg-shape`
records the violation of [rule 7](#7-no-shape-changing-cfg), and
`const-generic` a const generic parameter.
[Code shapes](../formal-verification.md#code-shapes-and-the-provable-subset)
of the formal verification page lists these and the other cases that krepi
adds to those of the CAS project, among them the cases that the last four
points of
[constructs the tools do not support](#constructs-the-tools-do-not-support)
name. A case expects what the pinned tools give; an item whose outcome comes
from other tools says so. Each item also names the nearest cases, where there
are any, of `verification/qualification/cases.json` and the rules of the
section "Code shapes" of `docs/formal-verification.md` in the CAS project.
None of the nine items has a corresponding case there, and each item says so.

**Loop shapes.** The alternatives replace adapters and callbacks with loops,
and the tools accept only some loop shapes. Following the Code shapes
section, every alternative below keeps to these:

- A function has at most one loop; a nested loop goes into a helper
  function.
- Returning from inside the loop is accepted (`series-summer`).
- A function whose loop uses `?` leaves before the loop only through `?`,
  and the loop sits at the top level of its body, not inside an `if`,
  `if let` or `match` arm. Checks and shortcuts that return early stay in a
  function without a loop that calls the helper holding the loop
  (`return-before-loop`, `flag-before-loop` and `loop-in-branch` are
  rejected; `returns-then-helper` translates).
- Slices are walked by index loops (`index-loop`), and a loop condition
  calls a function rather than a macro such as `matches!`. The tools of the
  CAS project place the loop of a `matches!` condition in the file of the
  macro, where it has no inventory key; the pinned tools place it in the
  file of its function in the extraction that the tests of
  `xtask/src/formal/classify.rs` read, and no qualification case records it.
- `match` takes the place of combinators with closures.

R1 to R3 use the types below. Their integer keys, like the slot indices of
R5, keep the examples small; in the listed modules such relations are the
references of [rule 3](#3-flat-relations-and-one-kernel-root).

```rust
#[derive(Clone, Copy)]
pub struct Activation {
    pub key: u64,
    pub legacy: bool,
}

pub struct Thread {
    pub process: u64,
    pub alive: bool,
}
```

### R1 Function items as values

A function item passed as a value when its signature has a late-bound
lifetime, which makes it higher-ranked: for example `Option::is_some`, with
the signature `for<'a> fn(&'a Option<T>) -> bool`, given to `Iterator::any`.

**Outcome.** Rejected by Aeneas. It stops with an error at an unsupported
constraint between the higher-ranked lifetime and a free lifetime, and the
function that contains the call is left without its body. This stopped the
extraction of the activation entries in the prototype's
`src/objects/activation.rs`. A closure in the place of the function item
translates, but `any` remains (R2) and the closure is R4.

**Example.**

```rust
pub fn any_active(active: &[Option<Activation>]) -> bool {
    active.iter().any(Option::is_some)
}
```

**Alternative.** Methods are called directly, dispatch is a `match`, and no
function is bound to a local or passed as a value.

```rust
pub fn any_active(active: &[Option<Activation>]) -> bool {
    let mut index = 0;
    while index < active.len() {
        match active[index] {
            Some(_) => return true,
            None => index += 1,
        }
    }
    false
}
```

**Qualification.** In krepi, the case `r1-function-item-value`. In the CAS
project, no corresponding case. Nearest: `function-pointers` (rejected). The
Code shapes rule that a method is called directly, not through a local bound
to it, notes that no case records this shape.

### R2 `Iterator::any`

**Outcome.** Translated with an unproved external declaration. The library
of the tools has no model of `any`, so the call becomes a call of an
external function, which the generated Lean declares as an axiom. A theorem
must hold for every interpretation of such a function
([trusted boundary](../formal-verification.md#trusted-boundary)), so no
property that depends on the result of `any` can be proved unless a reviewed
model of it is registered, which adds a trusted item; the alternative needs
none. The prototype searched its activation and thread tables with it, in
`src/objects/activation.rs` and `src/objects/lifecycle.rs`. An array repeat
expression of an `Option`, `[None; N]`, brings `Option::clone` into the
extraction as such a declaration, though nothing calls it; its elements are
written out, `[None, None]`.

**Example.** The closure is R4.

```rust
pub fn has_survivor(threads: &[Thread], process: u64) -> bool {
    threads.iter().any(|thread| thread.process == process && thread.alive)
}
```

**Alternative.**

```rust
pub fn has_survivor(threads: &[Thread], process: u64) -> bool {
    let mut index = 0;
    while index < threads.len() {
        if threads[index].process == process && threads[index].alive {
            return true;
        }
        index += 1;
    }
    false
}
```

**Qualification.** In krepi, the case `r2-iterator-any`; no case records the
array repeat expression, which an extraction of the module `waits` met. In
the CAS project, no corresponding case. Nearest: `iterator-adapters`
(ill-typed: the library has no model of `map` and `collect`) and its index
form `index-loop` (translated). Code shapes: index loops instead of iterator
adapters.

### R3 `Iterator::flatten`

**Outcome.** Lean-side failure. The library of the tools has no `flatten` in
its model of `Iterator`, as it has no `map` and no `collect`: Aeneas
translates the loop with `flatten` and the `next` of the iterators that it
builds as external functions, and the generated Lean does not type-check.
The prototype skipped the empty slots of its activation table with it, in
`src/objects/activation.rs` and `src/objects/lifecycle.rs`; its extractions
whose roots call it stopped earlier, at R1 and R5.

**Example.**

```rust
pub fn holds_legacy(active: &[Option<Activation>]) -> bool {
    for activation in active.iter().flatten() {
        if activation.legacy {
            return true;
        }
    }
    false
}
```

**Alternative.** Each element is matched in an index loop.

```rust
pub fn holds_legacy(active: &[Option<Activation>]) -> bool {
    let mut index = 0;
    while index < active.len() {
        match active[index] {
            Some(activation) => {
                if activation.legacy {
                    return true;
                }
            }
            None => {}
        }
        index += 1;
    }
    false
}
```

**Qualification.** In krepi, the case `r3-iterator-flatten` (ill-typed). In
the CAS project, no corresponding case. Nearest: `iterator-adapters` and
`index-loop`; `iterator-arena` (translated) writes nested iteration as
stages over an explicit stack, without closures. Code shapes: index loops
instead of iterator adapters, and nested iterators as stages in one vector.

### R4 Closures as callbacks

A closure given to a combinator such as `Option::filter`,
`Option::is_some_and` or `Result::map_err`, to an iterator adapter, or to a
parameter of an `Fn`, `FnMut` or `FnOnce` type.

**Outcome.** Translated. A combinator that the library of the tools does not
model, such as `Option::filter`, is an unproved external declaration; one that
it models, such as `Result::map_err`, is not. Either way each closure becomes a
function of its own without an inventory key, so a target can neither prove it
nor list it as unclosed. A parameter of type `impl FnOnce(&mut Self) -> T` is a
Lean-side failure: the generated Lean does not type-check. The prototype used
such closures in the table searches of R2 and R3 and in combinators such as
`map_err`, in `src/objects/activation.rs`.

**Example.**

```rust
pub fn slot_below(slot: Option<usize>, capacity: usize) -> Option<usize> {
    slot.filter(|&index| index < capacity)
}
```

**Alternative.**

```rust
pub fn slot_below(slot: Option<usize>, capacity: usize) -> Option<usize> {
    match slot {
        Some(index) if index < capacity => Some(index),
        _ => None,
    }
}
```

A callback becomes a generic parameter bounded by a crate-private trait
whose `&mut self` methods the function calls, or the caller drives the loop
and the callee returns what it needs next.

**Qualification.** In krepi, the case `r4-closure-callback`, a closure given
to `Result::map_err` (translated, without external declarations). In the CAS
project, no corresponding case. Nearest: `option-combinators` (translated;
`Option::filter` is an external declaration), `closure-parameter`
(ill-typed), and for callbacks `series-summer` and `iterator-arena`
(translated). Code shapes: `match` rather than combinators with closures, no
`FnOnce(&mut Self)` parameters, shared interfaces as crate-private traits,
and iterator stages that hand a call back to their driver.

### R5 Borrow joins on the stop path

The borrow join at the conditional update of the prototype's stop path, and
shapes like it: a function that holds a mutable borrow of a table entry
across an early return and a write to another field of `self`, and then
updates an entry of another table through a mutable borrow inside a branch
whose arms meet again before further code.

**Outcome.** Rejected by Aeneas in the prototype. In `stop_thread` in its
`src/objects/lifecycle.rs`, Aeneas cannot match the borrow contexts at the
conditional update of the process state, as the prototype's
`verification/group-stop/README.md` records; this stopped the extraction of
the entries that reach it, such as those that terminate a process. The record
locates the failure only in that function, which reached the entries through
`as_mut().unwrap()`. The reduced shape below does not fail on its own: the
pinned tools translate it, and its generated Lean type-checks, so no
qualification case reproduces the rejection.

**Example.** The shape of that function, reduced:

```rust
impl Pool {
    fn stop_thread(&mut self, index: usize, reason: ExitReason) {
        let entry = &mut self.threads[index];
        if entry.state == ThreadState::Dead {
            return;
        }
        entry.exit = Some(reason);
        self.stopped += 1;
        let process = entry.process;
        if !self.has_survivor(process) {
            let owner = &mut self.processes[process];
            if owner.state == ProcessState::Alive {
                owner.state = ProcessState::Dying;
            }
        }
        self.finish_thread(index);
    }
}
```

**Alternative.** `Copy` values are read into locals, every write indexes the
table again, and the conditional update moves into a helper whose `match`
arms all end the helper.

```rust
impl Pool {
    fn stop_thread(&mut self, index: usize, reason: ExitReason) {
        let process = match self.threads[index].state {
            ThreadState::Dead => return,
            _ => self.threads[index].process,
        };
        self.threads[index].exit = Some(reason);
        self.stopped += 1;
        if !self.has_survivor(process) {
            self.close_admission(process);
        }
        self.finish_thread(index);
    }

    fn close_admission(&mut self, process: usize) {
        match self.processes[process].state {
            ProcessState::Alive => {
                self.processes[process].state = ProcessState::Dying;
            }
            _ => {}
        }
    }
}
```

The reviewed Aeneas patch that the pins carry translates
`Option<&mut T>::unwrap` for a borrow-free `T`; the alternative needs
neither that nor the join. Because the failing shape is not isolated, the
alternative is the conservative form: it keeps to the accepted shapes, but
no case confirms it.

**Qualification.** In krepi, the case `r5-stop-path-borrow-join`, the
reduced shape (translated). In the CAS project, no corresponding case.
Nearest: `moving-if-join` (rejected by the tools of that project, translated
by the pinned tools: after an earlier branch of the same kind, a branch whose
arms meet again, one arm moving an owned value and the other borrowing it for
a call with `?`) and `moving-if-helper` (translated: that later branch in a
helper whose arms both return). Code shapes: the later of two such branches
goes into a helper whose arms both return.

### R6 Enumeration names across targets

**Outcome.** Translated. Two targets may each define an enumeration of the
same name, and two targets may extract the same enumeration: a Lean module
can import the generated definitions of both. Every enumeration has a
`Discriminant` instance, which the reviewed patch of the pinned Aeneas names
`<enumeration>.instDiscriminant`, inside the generated namespace of its
target. The tools of the CAS project name it at the root after the last
component of the path, such as `instDiscriminantErrorIsize` for two
enumerations `Error`, and the import fails.

Two targets may still not both reach one external item, which the generated
Lean declares without a definition
([extraction](../formal-verification.md#extraction)): an item of the
standard library that the Aeneas library does not model, or a local one that
the target cuts. Each target declares it at the root under its Rust path,
such as `core.str.Str.as_bytes`, so a Lean module that imports both
declarations fails. Keeping the two targets apart in the Lean modules that
import them is not enough: the merge of the gate checks the public constants
of the base rounds of all lanes together
([shards and merge](../formal-verification.md#shards-and-merge)), so the two
declarations clash there even when no proof imports both.

**Example.** Two enumerations of one name, each in a target of its own.

```rust
pub mod objects {
    pub enum Error {
        Stale,
        Exhausted,
    }
}

pub mod capabilities {
    pub enum Error {
        Stale,
        RightsExceeded,
    }
}
```

**Alternative.** None is needed for the name of an enumeration. An external
item is reached by one target alone: the code of the other avoids it, as the
alternative of R2 avoids `any`; or one target extracts the functions of both
that call it; or one of the two cuts the function that calls it, lists that
function as `unclosed` and states its theorems in terms of it
([proof targets](../formal-verification.md#proof-targets)).

**Qualification.** In krepi, the cases `r6-same-enum-name`, which imports
the definitions of two such modules together, and `enum-in-two-parts`, in
which two parts each extract the one enumeration of a module and a Lean
module imports the definitions of both. In the CAS project, no corresponding
case. Nearest: `series-summer` and `series-summer-owned` (translated, with
proofs), whose enumerations `Halt` and `SeriesStop` have distinct names. The
paragraph of the Code shapes section on `Discriminant` instances and
external declarations describes the tools of that project.

### R7 Private enumerations in Lean

**Outcome.** Lean-side failure. The `discriminant` attribute of the Aeneas
library, which generated code puts on every enumeration, does not support an
enumeration that is private in Lean: its declaration fails with
`invalid scope`, and Lean's error recovery leaves `sorryAx` in the
declarations that depend on it. The prototype's
`verification/group-stop/README.md` records private enumerations as
unsupported. Generated code declares no enumeration private, since it puts
its declarations in a `public section`; the construct arises in hand-written
Lean that generated code uses, such as models and reviewed external
declarations. In a Lean `module` file, a declaration outside a
`public section` that is not marked `public` is private as well (Lean
4.31.0, `src/Lean/Elab/DeclModifiers.lean`).

**Example.**

```lean
module
public import Aeneas

namespace Model

@[discriminant isize]
private inductive Phase where
  | idle
  | running

end Model
```

**Alternative.** The enumeration is public: in a `module` file it is
declared inside a `public section`, as the hand-written models of the CAS
project are (`verification/Casxi/Models/Arc.lean`).

```lean
module
public import Aeneas

@[expose] public section

namespace Model

@[discriminant isize]
inductive Phase where
  | idle
  | running

end Model
```

**Qualification.** In krepi, the case `r7-private-enum`. In the CAS project,
no corresponding case and no near one: no case and no Lean file of the CAS
project declares an enumeration `private`, and the Code shapes section has
no rule for it.

### R8 Variants named like a type of Lean

**Outcome.** Lean-side failure. Charon and Aeneas translate the code, and
the generated Lean does not type-check. Aeneas puts the methods of an
enumeration and its implementations of traits, derived ones included, in the
namespace of the enumeration, and writes `Bool` for the Rust type `bool` and
`Result` around the type that every function returns. In that namespace Lean
takes a name that is also the name of a variant for its constructor, and
reports an `Application type mismatch`. With a variant `Bool`, a derived
`PartialEq` is enough, since its `eq` returns a `bool`; with a variant
`Result`, any method is. The failure appears only in a target that reaches
such a function: the enumeration itself translates, and so do functions
outside its namespace.

**Example.**

```rust
#[derive(PartialEq)]
pub enum Key {
    Bool(bool),
    Number(u64),
}

pub fn same(one: &Key, other: &Key) -> bool {
    one == other
}
```

**Alternative.** In new code the variant has another name, such as `Truth`
or `Outcome`. In merged code that keeps the name, the roots of the target do
not reach such a function; or the target cuts it, lists it as `unclosed`, a
derived method such as `eq` as `derived`, and states its theorems in terms of
it ([proof targets](../formal-verification.md#proof-targets)).

**Qualification.** In krepi, the cases `r8-variant-named-bool` and
`r8-variant-named-result` (ill-typed). In the CAS project, no corresponding
case and no near one.

### R9 Bindings named like a keyword of Lean

**Outcome.** Lean-side failure in some places. Aeneas writes a parameter, a
local or a name bound by a pattern that is a keyword of Lean between
quotation marks, such as `«at»`, and indents too far a block that starts
after it on the same line. Where an arm of a `match` binds such a name and
its body, of two or more statements in Lean, is short enough to start on the
line of the pattern, Lean reads the second statement as further arguments of
the first and reports `Function expected`. Whether a body starts on that line
depends on its length, so an edit that changes no name can bring the failure
about. Elsewhere such names translate, as the registered targets show, and a
name after a `.`, such as that of a field that is read, is not quoted.

**Example.** `items` is an array of structures with a field `count`.

```rust
pub fn current(changes: &Changes, place: Option<usize>) -> u64 {
    match place {
        Some(at) => changes.items[at].count,
        None => 0,
    }
}
```

**Alternative.** A new binding takes another name, such as `index`, `place`,
`stop` or `first`. The names to avoid are those of the list
`src/extract/LeanKeywords.ml` of the pinned Aeneas; those that Rust code is
likely to use are `at`, `attribute`, `by`, `calc`, `catch`, `class`, `end`,
`exists`, `export`, `extends`, `from`, `have`, `include`, `initialize`,
`instance`, `lemma`, `local`, `matches`, `meta`, `name`, `notation`, `only`,
`opaque`, `open`, `partial`, `prefix`, `private`, `public`, `repeat`,
`section`, `show`, `structure`, `syntax`, `then`, `to`, `until`, `using`,
`variable` and `with`. Three more names fail as names of parameters, `given`,
`requires` and `ensures`: Lean 4.35.0 forbids these words in the signature of a
`def`, and since the list of Aeneas does not hold them, it does not quote them.
No case records this. The rule binds new code alone: merged code that
translates keeps its names. No mechanical check looks for them; the gate
rejects a target whose generated Lean does not type-check.

**Qualification.** In krepi, the case `r9-lean-keyword-binding` (ill-typed).
In the CAS project, no corresponding case.

## Provable design rules

Each rule has a statement, a violation with the reason why it fails, and the
alternative form.

### 1. Check, then execute

Every check of an operation completes before its first write. The write
phase fails only with the failures that the contract lists, capacity and
quota, and such a failure restores the state from before the operation. The
rule follows the checking and executing phases of seL4, whose execution
phase never fails (Klein et al. 2014).

**Violation.**

```rust
pub fn copy_cap(
    table: &mut CapTable,
    from: usize,
    to: usize,
    rights: u32,
) -> Result<(), Error> {
    let source = table.get(from)?;
    table.set(to, source.with_rights(rights));
    if source.rights & rights != rights {
        return Err(Error::RightsExceeded);
    }
    Ok(())
}
```

The rights check runs after the write, so a refused copy leaves a capability
with more rights than its source.

**Alternative.**

```rust
pub fn copy_cap(
    table: &mut CapTable,
    from: usize,
    to: usize,
    rights: u32,
) -> Result<(), Error> {
    let source = table.get(from)?;
    if source.rights & rights != rights {
        return Err(Error::RightsExceeded);
    }
    if table.is_occupied(to) {
        return Err(Error::SlotOccupied);
    }
    table.set(to, source.with_rights(rights)); // the only write
    Ok(())
}
```

### 2. No allocation at run time

Capacities are fixed at boot. An operation takes its storage from a pool of
that capacity and charges the metadata it uses to the quota of the calling
domain. The seL4 kernel likewise allocates nothing dynamically and hands
memory to user level as untyped memory (Klein et al. 2014).

**Violation.**

```rust
pub fn create_endpoint(kernel: &mut Kernel) -> Result<usize, Error> {
    kernel.endpoints.push(Box::new(Endpoint::new()));
    Ok(kernel.endpoints.len() - 1)
}
```

The endpoint comes from a heap that grows at run time and is charged to no
one, so neither a capacity bound nor the conservation of quotas can be
stated.

**Alternative.** `ObjectRef` is the reference of rule 3. Object creation
first reserves the caller's metadata quota
([kernel objects](../architecture.md#kernel-objects-and-capabilities)): the
check of the caller's own quota comes before the check of the shared
capacity, and the quota is charged before the slot is taken.

```rust
pub fn create_endpoint(
    kernel: &mut Kernel,
    caller: ObjectRef,
) -> Result<usize, Error> {
    kernel.quotas.check(caller, ENDPOINT_METADATA)?; // checks the generation
    let slot = match kernel.endpoints.free_slot() {
        Some(slot) => slot,
        None => return Err(Error::Capacity),
    };
    kernel.quotas.charge(caller, ENDPOINT_METADATA); // the first write
    kernel.endpoints.occupy(slot, Endpoint::new(), caller);
    Ok(slot)
}
```

### 3. Flat relations and one kernel root

Objects refer to each other only by `(pool, slot, generation)` indices.
Structural invariants are statements quantified over whole tables, and every
operation has a lemma that it preserves well-formedness, separate from its
functional theorem. An entry that composes the entries of several
components, one of `creation`, `lifecycle` or `dispatch`, receives the one
`&mut` reference to the kernel root. It only lends the parts that its work
needs, once and in one call, to a function that holds its body; no function
below such an entry takes the root, neither by `&mut` nor by `&`
([constructs the tools do not support](#constructs-the-tools-do-not-support)).
An entry of one component takes by reference only the parts of the state that
it reads and writes, each an argument of its own, which its composer passes
on. The listed modules use no `static mut`. Atmosphere keeps the permissions
of a subsystem in one flat table in the same way and proves a preservation
lemma for each operation apart from the functional proof (Chen et al. 2025).

**Violation.**

```rust
pub struct Process {
    pub live_threads: u32,
}

pub struct Thread {
    pub process: *mut Process,
}

pub fn exit_thread(thread: &Thread) {
    unsafe { (*thread.process).live_threads -= 1 };
}
```

The relation is a pointer: the write reaches the process past the kernel
root and the tables that the invariants quantify over, and nothing rejects
the pointer after the process slot is reused.

**Alternative.** `PoolId` and `Generation` stand for the pool and generation
types of the object table, whose widths the kernel design fixes.

```rust
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ObjectRef {
    pub pool: PoolId,
    pub slot: u32,
    pub generation: Generation,
}

pub struct Thread {
    pub process: ObjectRef,
}

pub fn exit_thread(
    root: &mut KernelRoot,
    thread: ObjectRef,
) -> Result<(), Error> {
    exit(&root.threads, &mut root.processes, thread)
}

fn exit(
    threads: &Threads,
    processes: &mut Processes,
    thread: ObjectRef,
) -> Result<(), Error> {
    let process = threads.get(thread)?.process; // checks the generation
    let entry = processes.get_mut(process)?;
    entry.live_threads -= 1;
    Ok(())
}
```

### 4. Bounded work per entry

The contract states a bound for every loop of every entry. A long
operation, such as cascading revocation or the destruction of a process,
runs in steps of bounded work; its progress is stored in the object it works
on, and the next step continues from there. seL4 keeps long operations
consistent in the same way, with their progress in the objects (Klein et al.
2014).

**Violation.**

```rust
pub fn revoke(table: &mut CapTable, slot: usize) {
    while let Some(child) = table.first_child(slot) {
        revoke(table, child);
        table.clear(child);
    }
}
```

One call removes the whole derivation tree below `slot`, so the work of the
entry has no bound that the contract could state.

**Alternative.**

```rust
/// Removes at most `REVOKE_BATCH` capabilities derived from `slot`.
/// `next_leaf` returns the leaf below `slot` that the traversal order of the
/// contract removes next and scans at most `CAP_CAPACITY` slots, so a step
/// visits at most `REVOKE_BATCH * CAP_CAPACITY` slots; the capabilities that
/// remain below `slot` are the progress, stored in the table.
pub fn revoke_step(table: &mut CapTable, slot: usize) -> Progress {
    let mut removed = 0;
    while removed < REVOKE_BATCH {
        match table.next_leaf(slot) {
            Some(leaf) => table.clear(leaf),
            None => return Progress::Complete,
        }
        removed += 1;
    }
    Progress::Pending
}
```

### 5. Abstract information in concrete fields

Information that a proof needs about the state, such as the derivation
relation, generations and the owner of a quota charge, exists in concrete
fields; otherwise the theorem takes it as an explicit parameter together
with its relation to the state.

**Violation.**

```rust
pub struct Capability {
    pub object: ObjectRef,
    pub rights: u32,
}
```

Revocation withdraws everything derived from a grant, but no field records
from which capability this one was derived, and the translation holds only
the fields that exist.

**Alternative.**

```rust
pub struct Capability {
    pub object: ObjectRef,
    pub rights: u32,
    pub parent: Option<CapRef>,
    pub charged_to: ObjectRef,
}
```

### 6. Compile-time guards

Premises that a proof needs and that the translation does not show, such as
a handle type that is neither `Clone` nor `Copy`, or a constructor that other
modules cannot call, are fixed at compile time: by an assertion that fails
the build once the premise breaks, and by private fields that leave the
constructor to the defining module. Theseus guards the premises of its
proofs with such assertions (Ijaz et al. 2024).

**Violation.**

```rust
#[derive(Clone, Copy)]
pub struct ReplyRight {
    pub slot: u32,
    pub generation: Generation,
}
```

The proof that a reply completes at most once assumes that a reply right
cannot be duplicated, but `Copy` duplicates it silently and public fields
let any module forge one; the translation shows neither.

**Alternative.**

```rust
pub struct ReplyRight {
    slot: u32,
    generation: Generation,
}

// Does not compile once `ReplyRight` implements `Clone`, and so `Copy`.
const _: () = {
    trait AmbiguousIfClone<A> {
        const CHECK: () = ();
    }
    impl<T: ?Sized> AmbiguousIfClone<()> for T {}
    impl<T: ?Sized + Clone> AmbiguousIfClone<u8> for T {}
    <ReplyRight as AmbiguousIfClone<_>>::CHECK
};
```

### 7. No shape-changing `cfg`

Platforms are not told apart by a `cfg` that changes the shape of the code.
A platform difference is a value of the boot-time configuration that the
code branches on, and numeric configuration consists of named constants that
proofs do not unfold. seL4 replaced `#ifdef` by `if` so that one proof
covers both cases, and gives numeric configuration symbolic names that its
proofs do not unfold (Klein 2025).

**Violation.**

```rust
pub fn map_ram(tables: &mut Tables, ram: Range) -> Result<(), Error> {
    #[cfg(board = "pi5")]
    return map_blocks(tables, ram);
    #[cfg(not(board = "pi5"))]
    return map_pages(tables, ram);
}
```

Each board's image compiles a different body, so a proof of one extraction
says nothing about the other.

**Alternative.**

```rust
pub fn map_ram(
    tables: &mut Tables,
    ram: Range,
    layout: &Layout,
) -> Result<(), Error> {
    if layout.block_mappings {
        map_blocks(tables, ram)
    } else {
        map_pages(tables, ram)
    }
}
```

### 8. No interior mutability

The listed modules use no interior mutability. Per-CPU state comes in by an
explicit `&mut` argument. Finding the state of the executing CPU and masking
interrupts happen in an adapter outside the proof target, which the
component lists among its open obligations. Aeneas spares memory reasoning
only for code without interior mutability and `unsafe` (Ho and Protzenko
2022).

**Violation.**

```rust
use core::cell::Cell;

pub struct Ledger {
    pub charged: Cell<u64>,
}

pub fn charge(ledger: &Ledger, amount: u64) {
    ledger.charged.set(ledger.charged.get() + amount);
}
```

The update goes through a shared reference, which the translation does not
follow, and the signature hides that `charge` changes the ledger.

**Alternative.**

```rust
pub struct Ledger {
    pub charged: u64,
}

/// An entry that composes several components, in the proof target: it
/// receives the kernel root, as rule 3 states, and the ledger of the
/// executing CPU.
pub fn tick(root: &mut KernelRoot, ledger: &mut Ledger, amount: u64) {
    root.ticks += 1;
    ledger.charged += amount;
}

/// The adapter, outside the proof target.
pub fn tick_entry(root: &mut KernelRoot, amount: u64) {
    let mut cpu = percpu::enter_masked();
    tick(root, cpu.ledger_mut(), amount);
}
```

`enter_masked` masks local interrupts and returns the only token of the
executing CPU, and `ledger_mut(&mut self)` lends the ledger for no longer
than the token lives, so no second reference to it can exist.

### 9. Unsafe sites

Every `unsafe` site that a listed module contains or calls is an open
obligation of its component, and its row in the `Open obligations` section
of the contract states whether the site reads or writes state that a proof
covers.

**Violation.**

```rust
/// Stores a descriptor that the page-table logic computed into a live
/// translation table.
///
/// # Safety
///
/// `table` points to a live table of `ENTRIES` descriptors, and
/// `index < ENTRIES`.
pub unsafe fn store_descriptor(
    table: *mut u64,
    index: usize,
    descriptor: u64,
) {
    // SAFETY: the caller guarantees the table and the index.
    unsafe { table.add(index).write_volatile(descriptor) };
}
```

The site writes the translation tables, whose contents the proofs of the
page-table logic describe, but nothing records it, so a proof that relies on
the tables changing only as the proved code computes rests on a premise that
nobody checks.

**Alternative.** The same site, with its row in `Open obligations`; Aeneas
does not translate it, so the row names what covers it outside the
sequential refinement:

```markdown
| Obligation | Kind | Verified state | Carrier | Stage |
| --- | --- | --- | --- | --- |
| `kernel/arch/src/mmu.rs#store_descriptor` | `unsafe` volatile write | Writes the translation tables that the page-table logic describes | Lifted when the architecture layer proves translation-table stores | 0.2 |
```

## Constructs the tools do not support

- This convention covers the constructs of the list, the shape rules
  stated above, such as the loop shapes, and the constructs of the last
  four points below. They are coding rules: new code avoids the listed
  constructs and follows the shape rules, code taken from the prototype
  tree is brought to them in the change that ports it, and merged code is
  brought to them as the next two points state.
- The alternatives of R1 to R3 and R5, and the R4 alternative for a closure
  given to a combinator or an iterator adapter, are local: they change only
  function bodies, may add private helper functions to the same module, and
  keep the signatures, data representations, return values, error codes,
  state changes and loop bounds that the contract states. The R4
  alternative for a callback parameter, a generic parameter bounded by a
  crate-private trait or a loop that the caller drives, changes the
  interface between caller and callee: new code is written that way from
  the start, and in merged code it is a design change. R6 leaves the name of
  an enumeration free: new code need not take one that is unique among the
  targets. A rename in merged code changes no value and no representation,
  but every signature and proof statement that names the type changes with
  it, so it is a design change. R7 concerns hand-written Lean only, and a
  change under it is a change of the statements or proofs that contain the
  enumeration. A rename under R8 in merged code is a design change, as one
  under R6 is. The alternative of R9 is local: it changes only the names of
  parameters and of bindings in function bodies. A change that needs another
  data representation, object relation or interface is a design change, not
  a rewrite under this convention.
- A rewrite of merged code preserves behaviour. It brings code to a local
  form that this convention covers, such as a local alternative of the list
  or a loop shape above, or makes a local change that a named proof
  obligation needs, such as moving a loop into a helper function to state
  its invariant. It is a change of its own and changes no specification,
  proof statement, external declaration, axiom or proof. It changes only
  the bodies of the functions that it names and may add private helper
  functions of the same module that only those functions call. The function
  bodies from before the rewrite are copied verbatim into a `#[cfg(test)]`
  child module of the module that defines them, with only their names
  changed and the calls among the copies renamed to the copies.
  Differential tests run the rewritten code and the copy on the same
  inputs, which reach every branch of both bodies, run every loop zero
  times, once and as often as the contract bound allows, and include the
  frozen legacy test vectors of the contract; they compare return values,
  error codes and the changes of the state fields that the contract lists.
  They show that the old and the new code agree, not that either is correct
  ([testing](testing.md#independent-evidence)). Regression tests check
  inputs against expected values from an independent source, such as the
  frozen legacy test vectors of the contract, and never take an output of
  the copy as an expected value. When the rewritten code and the copy
  disagree, the result that the specification gives for the input decides:
  if it agrees with the copy, the rewrite is wrong; otherwise the old
  behaviour breaks the contract, and its fix changes behaviour and is not a
  rewrite. After the affected target is first proved, a change that changes
  no proof removes the copy and the differential tests; the regression
  tests stay.
- A rejection that this convention does not cover, and an external
  declaration without a model that this convention does not cover and that a
  proof needs, are first checked against the tool configuration: versions,
  sysroot, MIR and builtins. If one remains, it keeps its diagnostic and is
  reported, and the change stops there without working around it. For each
  such construct, one of three choices is made and recorded in the project's
  coordination records: the tools are repaired and pass qualification again;
  the construct joins this list with its alternative and a qualification
  case; or, where a proof of merged code meets it and no local alternative
  exists, a design change removes it.
- Two constructs came under this convention in this way when the port of the
  device-tree module met them. The pinned tools
  ([tools](../formal-verification.md#tools)) reject them. The alternative of
  the first is local, as those of R1 to R3 and R5 are, also for an entry,
  which keeps its interface; that of the second is local only where the
  function that returns the literal is a private helper:
  - A `match` on an `Option<&[u8]>` whose arms give the borrowed payload or
    an empty slice, unless the function builds the value that it returns
    from the joined slice right after the `match`: any computation before
    the value is built, such as a check with `?`, another call, also one in
    the expression that builds the value, a branch or a cast, is rejected.
    Aeneas reports `Nested borrows are not supported yet` where the empty
    slice is a `const`, and `Unimplemented: found a loan and its
    corresponding borrow in the same region abstraction` where it is `&[]`,
    observed with a check alone, and leaves the function without its body.
    Alternative: each arm checks its own slice and builds its own value; or
    a private function holds the `match` and returns the joined slice at
    once, and its caller makes the checks and builds the value.
    Qualification: `option-slice-join`, `option-slice-call-in-value` and
    `option-slice-literal-check` (rejected), and `option-slice-literal`,
    `option-slice-arms` and `option-slice-helper` (translated).
  - A byte-string literal returned as `&'static [u8]`, also from the arms
    of a `match`. Aeneas reports `There should be no bottoms in the value`
    and leaves the function without its body. Alternative: the literal is
    an argument of the function that uses it, with a `match` whose arms
    each give their own literal where a value chooses it; for an entry that
    returns a literal, the alternative changes its interface and is a
    design change. Qualification: `byte-string-return` (rejected) and
    `byte-string-slice` (translated).
- Three constructs came under it in this way when the port of the
  page-table module met them. The pinned tools translate the first two, but
  their generated code does not type-check in Lean, so their qualification
  cases expect type errors; Aeneas rejects the third. Their alternatives
  are local, as those of R1 to R3 and R5 are:
  - A chain of `||` that ends in a comparison, wherever it is not the
    condition of an `if` or the value that the function returns: bound by a
    `let` and then tested by an `if` or used in a `&&`, passed as an
    argument, or stored in a field and tested. Lean takes the value for a
    proposition and reports `failed to synthesize Decidable` where it is
    tested, or `Application type mismatch` where it is passed. The chain
    translates as the condition of an `if` and in the value that the
    function returns, also through a `let`, in a tuple or from an arm of an
    `if`. Alternative: the chain is the value of a helper function that
    returns `bool`, called in the condition. Qualification: `or-chain-let`
    (ill-typed) and `or-chain-helper` (translated).
  - A `bool` that the arms of a `match` give, alone or in a tuple, where an
    arm gives a comparison or a negation and the others a literal or a
    comparison, then bound to a local and tested by an `if`, or passed as an
    argument. Lean reports `failed to synthesize Decidable` at the test,
    or `Application type mismatch` at the call. The value of such a `match`
    translates when the function returns it, and so does a `bool` that the
    arms of an `if` give. Alternative: the `match` gives no value, and the
    comparison or the negation is the condition of an `if` itself.
    Qualification: `negation-flag` (ill-typed) and `negation-in-condition`
    (translated).
  - A `match` or an `if let` that binds the fields of a variant of an
    enumeration at a place reached through an array index, such as
    `match self.extents[index].holding` or `match holds[i]`, whether the
    array is reached through `&self` or `&mut self`, is a reference
    parameter or a local, or is a field of a structure passed by value, also
    when it binds integer fields alone. Aeneas reports `Not allowed to
    expand enumerations with several variants` and leaves the function
    without its body. Alternative: the enumeration is passed by value to a
    function that matches on it. Qualification: `element-enum-match`
    (rejected) and `element-enum-by-value` (translated).
- Four constructs came under it in this way when the object-table and
  capabilities modules were written. Each is a branch or a loop in a
  function that holds a shared reference, through `&self` or a parameter, to
  a structure with a field that is a mutable borrow, such as a table that
  holds a `&'a mut [T]` slice for each pool. The pinned tools
  ([tools](../formal-verification.md#tools)) reject every branch whose arms
  meet again in such a function, a chain of `&&` and an `if` that returns
  before the end of the body included, whether or not the branch reads the
  structure: Aeneas leaves the function without its body. Reads without a
  branch translate, and so do branches in a function that takes copies of
  the fields and the slices reborrowed shared in place of the structure, and
  branches and loops in a function that holds the structure by `&mut` and
  lends it by `&` (`mut-table-lent-shared`). Their alternatives are local,
  as those of R1 to R3 and R5 are:
  - An entry that reads an element of such a slice through `&self` or a
    parameter after a check of the index or of the element, such as a
    lookup that returns a copy of a slot. Aeneas reports `Unreachable`.
    Alternative: the entry keeps its signature and holds no branch; it
    passes the slice, reborrowed shared as a `&[T]`, with copies of the
    fields that it needs, to a private function that holds the checks,
    which takes the entry's other arguments too, such as a buffer by
    `&mut`. Where that function needs several slices, new code may instead
    pass them, with the copies, in a structure private to the module,
    which the entry builds and the function takes by value. That structure
    is a private type, not a private helper function, so this variant is
    not local as the second point of this section defines it, although it
    keeps every signature, data representation, return value, error code,
    state change and loop bound; a rewrite of merged code passes the
    slices and the copies as separate arguments. Qualification:
    `shared-table-read` (rejected) and `table-of-mut-slices` (translated).
  - A method that takes the structure by `&` and branches in its own body
    after it reads a field, also a field that holds no borrow: a value that
    the arms of an `if` give, one arm reading fields of a field of the
    structure, or checks that return an error before the end of the body.
    Aeneas reports
    `Mutable borrows inside shared borrows are not supported yet` or
    `Unreachable`. Alternative: the method copies the fields that it needs
    and passes the copies, with its other arguments, to a private function
    that holds the branches and does not take the structure. Qualification:
    `shared-table-join` (rejected) and `table-of-mut-slices` (translated).
  - The lengths of such slices compared in a chain of `&&` through a shared
    reference to a structure that holds them, such as a check that each
    slice of the storage given to a constructor holds its capacity. Aeneas
    reports `Unreachable`. Alternative: the constructor takes the structure
    by value, reads the lengths into an array, and a function that takes
    the array compares them. Qualification: `shared-storage-lengths`
    (rejected) and `table-of-mut-slices` (translated).
  - A loop in a function that takes the structure by `&`, also one whose
    turns read it only through a method without a branch. Aeneas reports
    `Joining region abstractions containing shared loans whose shared value
    contains borrows is not supported yet`. Alternative: a private function
    that takes the slice, reborrowed shared, in place of the structure holds
    the loop. Qualification: `shared-table-loop` (rejected) and
    `link-walk-through-tables` (translated).
- Three constructs came under it in this way, two when the kernel root was
  written and the last when a commit staged one more item. The alternatives of
  the first and the last change the private functions below an entry, and that
  of the second the order of the fields of a structure; none changes an entry
  or a value:
  - A structure with several fields that borrow for one lifetime beside more
    that do not, as the kernel root, lent whole by `&mut` again and again in
    one function. Aeneas reports nothing: the definition that gives the
    borrows back nests what the calls give back and repeats the inside once
    for each such field, so for the kernel root, which had three then, it grew
    threefold with each call, until the extraction ran out of memory. A function
    with four such calls took 817 MB, and an extraction with a function of six
    passed the 16 GB of a CI runner. The object table may be lent so, but
    not often (the last construct below). Alternative: only the entry takes the
    structure, and it lends its parts apart, once and in one call; every
    function below it takes the parts that it uses
    ([rule 3](#3-flat-relations-and-one-kernel-root)). So written, the two
    entries of `creation` took 1.6 GB. Qualification: `root-lent-in-parts`
    (translated).
  - A field of any structure with the name of a module of the crate, before a
    field whose type comes from that module. In the generated structure the
    name of a field stands for the field in the types of the fields after it,
    so there it hides the namespace of the module, and `Types.lean` does not
    type-check (`Invalid field`). Aeneas renames parameters and locals that
    would clash, so they need no care. Alternative: every other field whose
    type comes from the module stands before the field with its name, as
    `capacities` stands before `objects` in `KernelRoot`. The extraction of
    the target `creation` met it. The
    type check of `Types.lean` in every extraction refuses such a structure.
    Qualification: `field-named-as-module` (ill-typed).
  - The object table given back in more than five steps by one function that
    takes it by `&mut`. The steps are counted on the path through the function
    that has the most: each call that takes the table by `&mut` is one, and one
    more is added when, after the last of them, a call takes the table by `&`,
    or when the last of them returns `()` itself. A call that takes the table
    by `&` before the last of them adds none. Aeneas reports nothing, and the
    generated definition grows by a few lines alone, but the memory of the tool
    grows up to sixfold with each step, since each of the six fields of the
    table that borrow first repeats all the steps inside. The function `create`
    of `creation::commit` had five calls that took the table by `&mut`. When it
    staged one more item after the last of them, the extraction of the target
    `creation` took 10.9 GB of the 16 GB of a CI runner; with three to five
    steps in it, that extraction took 2.5 to 2.9 GB. New code stays at four, so
    that one more step still fits; `write` of the same module has five. There
    are three alternatives:
    - A function whose calls all take the table by `&` is written without a
      branch, so that it takes it by `&` too and is no step: it makes its
      calls, the later ones also after one that failed, and gives their results
      to a function that takes no table and gives the first error. A later call
      may therefore change only what the caller discards after an error, as the
      copies of a write set. The occupation of a slot, written so, took two
      steps from `create`.
    - A call that takes the table by `&` comes before the last that takes it by
      `&mut`, where the order is free: an item of a write set can be staged
      earlier.
    - A private function makes some of the calls, which are then one step of
      its caller.

    No qualification case records it: the tool translates both forms, and the
    result of a case does not hold the memory that it took.
- Two constructs came under it in this way when the process lifecycle was
  written:
  - A method that takes a structure by `&mut` and gives back a borrow out of a
    field that is itself a mutable borrow, as one of `Segments` would to lend
    the tables of a process out of its `&'s mut [Segment]`. Aeneas reports
    `Could not find var for symbolic value` with a number and leaves the
    function without its body. Alternative: the method takes the structure by
    value and gives the borrow for as long as the field had it, as
    `Segments::into_tables`; a caller that needs the structure again lends its
    parts apart. Qualification: `borrow-lent-through-borrow` (rejected) and
    `borrow-lent-by-value` (translated).
  - A structure, taken by value, with a field that is a `&mut` to a type that
    borrows itself, as `&'r mut vm::Pool<'a>`, whose metadata is a borrowed
    slice. Aeneas reports `Unimplemented` and leaves the function without its
    body. Alternative: each of the fields is a parameter of its own, as the
    steps of a destruction take the ASIDs, the page pool and the segments.
    Qualification: `borrower-lent-in-field` (rejected) and
    `phase-of-many-parts` (translated).

## Mechanical checks

The `subset` step of `cargo xtask check`, in `xtask/src/subset.rs`
([testing](testing.md#entry-points)), checks the listed modules by their
source paths, which the `paths` blocks of the `Extractability` sections of
the contracts list
([component documents](documentation.md#component-documents)). It reads
each listed `.rs` file with `syn`, apart from test code: a file that, for
the inventory of `cargo xtask formal check`, only test code, a root that is
not a production root or a build script reaches
([legacy inventory and admission](../formal-verification.md#legacy-inventory-and-admission)),
and the content of a module with `#[cfg(test)]`. A listed file must be a
UTF-8 regular file that parses, and the step fails with the line of each
place where it has

1. a `static mut` item, wherever it is, in a function body or an `extern`
   block as well;
2. an interior-mutability type, found by name: a path with a segment
   `Cell`, `RefCell`, `UnsafeCell` or `OnceCell`, or with a segment `cell`
   or `atomic` before another one, such as `core::cell::LazyCell` or
   `core::sync::atomic::AtomicUsize`, and a `use` tree with any of these six
   names, so that importing `core::cell`, `core::sync::atomic` or an item of
   either fails as well. A krepi type or module with one of these names
   fails too;
3. a `cfg` attribute, outer or inner, on any item, field, statement or
   expression, outside the allowlist. The allowlist has one entry:
   `#[cfg(test)]`, in exactly this form, on a module, which is how
   [testing](testing.md#layout) places unit-test modules next to the code.
   The content of such a module is test code and is not checked; its other
   attributes are. Widening the allowlist changes this item and the step
   together;
4. a macro whose tokens hold one of the six names of item 2, `cfg` or
   `static`, at any depth, since the checks do not see what a macro expands
   to, and a macro can join a `static` and a `mut` that it is given apart.
   A macro that holds such a name for another purpose, such as a variable
   named `cell`, a lifetime `'static` or a `static` item without `mut`,
   fails as well.

The step also runs the compile-fail cases of the compile-time guards of
rule 6. A case is a TOML file in a directory named `compile-fail` below
`kernel/`, with these four strings and no other field:

| Field | Content |
| --- | --- |
| `file` | The repository path of a tracked file of the kernel workspace |
| `find` | Text that occurs exactly once in that file |
| `replace` | The text that takes its place |
| `error` | The rustc error code, such as `E0283`, of a diagnostic of the failing build |

When there is a case, the step first builds a copy of the tracked files of
the kernel workspace, unchanged, and fails when that build fails. For each
case, it copies the same files, makes the change in the copy, and builds
it. Each copy lies in a directory below `artifacts/subset/`, which the
step removes after the build, and is built by
`cargo check --locked --offline --color never --workspace --target-dir target`
with the Cargo of the other steps, from that directory below the
repository root, so that the build's output lies in the copy whatever
`CARGO_TARGET_DIR` or the Cargo setting `build.target-dir` names. The
case fails when `find` does not occur exactly once, when the build
succeeds, or when no line of the standard error of the build starts with
`error[`, the code and `]`, so that a quoted source line or a build that
fails for another reason does not count. A case of the guard of rule 6,
for example, replaces `pub struct ReplyRight {` by `#[derive(Clone)]` and
the same line and expects `E0283`, the error that the two implementations
of `AmbiguousIfClone` give once the handle implements `Clone`.

Review applies rules 3 and 6 to 8 to what the checks do not see: a type that
wraps an `UnsafeCell` under another name, a `cfg_attr` attribute, the `cfg!`
macro outside the tokens of another macro, a guard without a compile-fail
case, and a module of the core that a `#[path]` attribute takes from outside
`kernel/src/`, which the `manifests` step does not count, for which review
checks that the contract of its component lists its path. The checks read
names, so they also do not see what a listed file takes from code that no
contract lists: a type alias, a re-export or a name defined there, a macro
defined there whose expansion holds a refused construct, and a file that
`include!` reads, which the inventory of `cargo xtask formal check` refuses.

## References

- X. Chen, Z. Li, J. Zhang, V. Narayanan, A. Burtsev. "Atmosphere: Practical
  Verified Kernels with Rust and Verus." SOSP 2025.
  <https://mars-research.github.io/doc/2025-sosp-atmo.pdf>
- S. Ho, J. Protzenko. "Aeneas: Rust Verification by Functional
  Translation." Proceedings of the ACM on Programming Languages 6 (ICFP),
  Article 116, 2022. <https://arxiv.org/abs/2206.07185>
- R. Ijaz, K. Boos, L. Zhong. "Combining Type Checking and Formal
  Verification for Lightweight OS Correctness." arXiv:2501.00248, 2024.
  <https://arxiv.org/pdf/2501.00248>
- G. Klein. "The Next 700 Verified seL4 Platforms." seL4 Summit 2025.
  <https://sel4.systems/Summit/2025/slides/next-700.pdf>
- G. Klein, J. Andronick, K. Elphinstone, T. Murray, T. Sewell, R. Kolanski,
  G. Heiser. "Comprehensive Formal Verification of an OS Microkernel." ACM
  Transactions on Computer Systems 32(1), 2014.
  <https://trustworthy.systems/publications/nicta_full_text/7371.pdf>
- Lean 4, version 4.31.0. Source file `src/Lean/Elab/DeclModifiers.lean`,
  the visibility of declarations.
  <https://github.com/leanprover/lean4/blob/v4.31.0/src/Lean/Elab/DeclModifiers.lean>
