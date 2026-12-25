---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/objects/tests.rs
  - src/objects/tests/activations.rs
  - src/smp/tests.rs
destination:
  - kernel/src/objects.rs
  - kernel/src/objects
treatment: redesigned
features:
  - krepi.kernel.object-table
---

# Porting record: kernel/src/objects.rs

## Summary

The module `objects` of the provable core `krepi-kernel`, the object table
of the [objects contract](../domains/objects-capabilities/objects/contract.md):
the pools with their slots and generations, the object part of the capacity
record with its checks and allocations, the quota records and the
write-set buffer. It is new code, written from the contract in the
[provable Rust subset](../conventions/provable-subset.md) and the code
shapes of the [proof path](../domains/objects-capabilities/objects/proof.md);
no code of the prototype's object pool is taken. What the prototype gives
are the rules that the contract takes as clauses of its own, with their
[references](../domains/objects-capabilities/objects/contract.md#references),
and the host tests of the three paths above, which the contract freezes as
its [legacy test vectors](../domains/objects-capabilities/objects/contract.md#legacy-test-vectors)
and whose replay is in `kernel/src/objects/tests/results.rs`.

| Legacy path | krepi path |
| --- | --- |
| `src/objects/tests.rs`: 13 tests frozen as vectors | `kernel/src/objects/tests/results.rs` |
| `src/objects/tests/activations.rs`: 10 tests, each expanded in two modules | `kernel/src/objects/tests/results.rs` |
| `src/smp/tests.rs`: 3 tests | None: not applicable, below |

## Changes

- **Design.** The module is written from the contract, not from the
  prototype's pool: the contract's
  [behaviour changes](../domains/objects-capabilities/objects/contract.md#legacy-test-vectors)
  and its error table list what differs from the prototype, among them a
  generation of each slot in place of a counter of the pool, references
  without rights, no counters of failures, an allocation class as an
  argument, and a fault-injection point of a test build in place of the
  preparation callback.
- **Layout.** The types are defined in `kernel/src/objects.rs`, and the
  files below `kernel/src/objects` hold their behaviour: the capacity
  record in `capacities.rs`, the table in `table.rs`, the quota records in
  `quota.rs` and the buffer in `write_set.rs`.
- **Per-CPU state.** The write-set buffer and the audit counters of a CPU
  come in by `&mut`; the module has no global state.

## Tests carried over

The vector file
`verification/vectors/objects-capabilities/objects.vectors` holds the 27
vectors that this component replays, in 224 cases; each has a test of its
own in `kernel/src/objects/tests/results.rs`, which asserts the expected
output of each case and writes the results for the comparison with the
specification. The expected outputs are those of the contract, which
differ from the prototype's assertions where its behaviour changes say so:
the generations of `objects-3`, `objects-10` and `objects-11` and the
dropped counts of failures of `objects-1`, `objects-3`, `objects-4` and
`objects-11`.

Not replayed here:

- `objects-7`, the rights of references: the capabilities component holds
  the rights and replays it.
- `objects-9` and `objects-12`, waits: replayed with the vectors of the
  [waits](waits.md#tests-carried-over), in
  `kernel/src/ipc/tests/waits_results.rs`.
- `objects-13`, activation: the scheduler replays it.
- The wait ticket of `objects-8`: replayed with those two; its two resolutions
  are replayed here.
- `activation-legacy-7` and `activation-parallel-7`: a slot keeps no copy
  of its slot number, so the damaged field does not exist.
- `smp-1`, `smp-2` and `smp-3`: no entry of this component takes a CPU
  number, since per-CPU state comes in by `&mut`.

The owner vectors test four kinds of invalid input of the prototype's
activation:

| Kind | Here |
| --- | --- |
| A missing owner or an owner beyond the pool | Applies: `resolve` gives `StaleReference` for a free slot and for a slot number at or beyond the capacity (`activation-legacy-1`, `-3`, `-4` and their `activation-parallel` counterparts) |
| An owner key that names another pool, slot or generation | Applies: `resolve` gives `WrongPool` for another pool number and `StaleReference` for another generation or another slot (`activation-legacy-5`, `-6`, `-8` to `-10` and their counterparts); a damaged copy of the slot number in the slot does not exist (`-7`) |
| A pool of no process slot | Applies: `validate_capacities` refuses a record of no process with `InvalidConfiguration`, and `resolve` gives `StaleReference` on a process pool of no slot that a test builds without `ObjectTable::new` (`activation-legacy-2` and its counterpart) |
| A CPU number outside the activation array | Does not apply: no entry takes a CPU number (`smp-1` to `smp-3`) |

## Behaviour changes

Each behaviour change of the contract is fixed by the vector that it
changes, in `kernel/src/objects/tests/results.rs`, and by the tests of the
module: a slot at the largest generation retires
(`kernel/src/objects/tests/generations.rs`); a failure counts nothing and
changes nothing (`kernel/src/objects/tests/errors.rs`); a fault-injection
point stops the write phase only in test builds
(`kernel/src/objects/tests/transactions.rs` and the compile-fail case
`kernel/compile-fail/objects-armed-point-outside-tests.toml`); and a record
with fewer threads than processes is refused
(`kernel/src/objects/tests/capacities.rs`).

## Hardware evidence to re-obtain

None from the prototype: its object pool was host-tested only. The QEMU
boot that builds the table with the default record of the board, and the
boot that stops with `InsufficientMemory`, are krepi's own evidence of the
boot wiring.

## Not carried over

- The prototype's object pool itself, its activation entries, its control
  tokens of pools, its sixteen errors and its counters of failed requests:
  the contract's error table states what each became.
- The tests of `src/objects/tests.rs` that the contract does not freeze
  here: the seven of the lifetimes of processes and threads, exit,
  termination, quiescence and reclamation, which are vectors of the
  lifecycle component.
- The activation tests of `src/objects/tests/activations.rs` and the tests
  of `src/smp/tests.rs` that the contract does not freeze, for the reasons
  that its
  [legacy test vectors](../domains/objects-capabilities/objects/contract.md#legacy-test-vectors)
  give.
