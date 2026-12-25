---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/arch/aarch64/context.rs
  - src/arch/aarch64/context
  - src/execution/context.rs
  - src/execution/tests/context.rs
  - src/execution/tests/returns.rs
destination:
  - kernel/src/context.rs
  - kernel/src/context
treatment: ported
features:
  - krepi.kernel.context
---

# Porting record: kernel/src/context.rs

## Summary

The module `context` of the provable core `krepi-kernel`, the code of the
[context contract](../domains/boot-platform/context/contract.md): the
layout of the saved user context with the constants of its offsets, the
constants of its values, the initial context, the bounds of a thread, the
validation of a context against them and the write of the results of a
call. It takes the prototype's saved user context of
`src/arch/aarch64/context.rs`, an area that
[porting](../conventions/porting.md#classification-of-the-legacy-areas)
classifies as ported: the layout, the initial value, the five rules of the
validation, their order and their errors are kept except for the changes
below, and the code is written again in the
[provable Rust subset](../conventions/provable-subset.md), in the code
shapes of the [proof path](../domains/boot-platform/context/proof.md#code-shapes).
The two write entries take the rule of the prototype's execution manager
in `src/execution/context.rs`, which validated the whole context before it
published the results, without the manager. The host tests of the
prototype's context and of the parts of its execution manager that read or
write a saved context are frozen as the contract's
[legacy test vectors](../domains/boot-platform/context/contract.md#legacy-test-vectors);
those that have a case of this component are replayed in
`kernel/src/context/tests/results.rs`.

| Legacy path | krepi path |
| --- | --- |
| `src/arch/aarch64/context.rs`: `UserContext` with its constant assertions, `USER_PSTATE`, `NZCV_MASK`, `ContextError`, `UserContext::new` and `UserContext::validate` | `kernel/src/context.rs`: `Context` with its offset constants and constant assertions, `USER_PSTATE`, `NZCV_MASK`, `DEFAULT_FPCR`, `DEFAULT_FPSR`, `ContextError`, `Bounds`, `Context::new`, `Bounds::new` and `Context::validate` |
| `src/execution/context.rs`: the rule of `set_return_values` and `set_return_registers` | `kernel/src/context.rs`: `Context::set_return_values` and `Context::set_return_registers` |
| `src/arch/aarch64/context/tests.rs`: 11 tests, `cx-01` to `cx-11` | `kernel/src/context/tests/results.rs` |
| `src/execution/tests/context.rs`: 9 tests, `cx-12` to `cx-20` | `kernel/src/context/tests/results.rs`, but the vectors without a case, below |
| `src/execution/tests/returns.rs`: 9 tests, `cx-21` to `cx-29` | `kernel/src/context/tests/results.rs`, but the vectors without a case, below |

The fields keep their order and their offsets; `regs`, `tpidr_el0`,
`tpidrro_el0` and `vectors` are named `x`, `tpidr`, `tpidrro` and `q`.

## Changes

- **Offset constants.** The prototype asserted the offsets of its fields
  with literals, and its assembly repeated the literals. Here each offset is
  a constant `OFFSET_<NAME>`, from which the assembly of the architecture
  crate takes it, and 11 constant assertions hold the size, the alignment
  and each constant to the layout of the type.
- **Bounds.** The prototype's `validate(code_start, code_len, stack_start,
  stack_len)` checked the two ranges at every call. Here `Bounds::new`
  checks them once, by rules 1 and 2, and `Bounds` keeps its fields
  private, so every value meets both rules; `validate(&bounds)` then checks
  rules 3, 4 and 5 alone. The order of the five checks and their errors
  are those of the prototype.
- **Initial FPCR and FPSR.** The literal 0 that the prototype's initial
  context wrote into FPCR and FPSR is the constants `DEFAULT_FPCR` and
  `DEFAULT_FPSR`, both 0. `Context::new` is not a `const fn`.
- **Write entries.** The prototype's execution manager wrote the results
  into a copy of the saved context of a domain, validated the copy with
  the bounds that the domain kept and stored it, after it had checked the
  state of the domain and its wait. Here `set_return_values` and
  `set_return_registers` are entries of the context: they validate it
  with the bounds that the caller gives and then write `x0` and `x1`, or
  `x0` to `x5`, by index. The state of the thread and of its wait is not
  checked here.
- **Derived traits.** `Context` derives `Clone` and `Copy` alone; the
  prototype also derived `Debug`, `PartialEq` and `Eq`, which no entry
  uses. The tests compare contexts field by field.
- **Code shapes.** Each rule of the validation is a function that returns
  `bool`; an end that may pass 64 bits is checked with `checked_add` taken
  apart with `match`, where the prototype used `filter`, `ok_or` and
  `is_none_or`; alignment is tested with `%`, and the results are written
  by constant index, where the prototype copied a slice.

## Tests carried over

The vector file `verification/vectors/boot-platform/context.vectors` holds
the 19 vectors that have a case of this component, in 128 cases. Each has
a test of its own in `kernel/src/context/tests/results.rs`, named after the
prototype's test, which asserts the expected output of each case and
writes the results for the comparison with the specification; a refused
write must also leave every field as it was. The expected outputs are
those of the contract's rows: the prototype's `validate` with four ranges
is `Bounds::new` followed by `validate`, and the tests of the execution
manager keep only their calls of this component, with the error of the
broken rule in place of the manager's `InvalidContext`.

| Vector | Test |
| --- | --- |
| `cx-01` | `cx_01_initial_context_has_no_inherited_register_or_extension_state` |
| `cx-02` | `cx_02_assembly_layout_covers_every_field_and_all_vector_lanes` |
| `cx-03` | `cx_03_captured_gprs_sp_pc_and_condition_flags_are_valid` |
| `cx-04` | `cx_04_copied_context_owns_all_128_bits_of_every_vector` |
| `cx-05` | `cx_05_every_condition_flag_combination_preserves_el0_entry_policy` |
| `cx-06` | `cx_06_any_non_condition_pstate_change_is_rejected` |
| `cx-07` | `cx_07_program_counter_must_name_a_whole_aligned_instruction` |
| `cx-08` | `cx_08_stack_pointer_accepts_aligned_bounds_but_not_guard_or_other_pages` |
| `cx-09` | `cx_09_malformed_or_wrapping_code_ranges_are_rejected` |
| `cx-10` | `cx_10_malformed_or_wrapping_stack_ranges_are_rejected` |
| `cx-11` | `cx_11_tls_registers_are_opaque_values_and_do_not_trigger_dereferences` |
| `cx-13` | `cx_13_contexts_preserve_distinct_registers` |
| `cx-14` | `cx_14_malformed_configuration_is_refused` |
| `cx-15` | `cx_15_invalid_suspension_is_refused` |
| `cx-19` | `cx_19_new_context_does_not_inherit_old_context` |
| `cx-21` | `cx_21_return_values_change_only_x0_and_x1` |
| `cx-23` | `cx_23_malformed_saved_context_prevents_partial_return_value_publication` |
| `cx-25` | `cx_25_six_register_completion_preserves_every_other_context_field` |
| `cx-28` | `cx_28_six_register_publication_validates_the_complete_context_before_mutation` |

A name that would claim a part of the prototype's test that is not
replayed here drops that part: the capture of `cx-03`, the alternation,
the backing and the charges of `cx-13`, the publication of `cx-14`, the
ownership and the fault handling of `cx-15`, the reuse of `cx-19` and the
wait of `cx-21`.

Replayed in part, as the contract's rows state:

- `cx-03`: its case is `validate` of the context that an entry from EL0
  saves, with the general registers, `sp`, `elr` and NZCV of the
  prototype's exception frame. The capture of those registers at the
  entry, and of the FP/SIMD and TLS registers, which equal the registers at
  the entry and are 0 in its case, is the entry's and `__fpsimd_save`'s,
  open obligations of the contract, and is to be shown on a CPU by the
  QEMU test of two processes of its
  [testing obligations](../domains/boot-platform/context/contract.md#testing-obligations).
- `cx-13`: its cases are the four contexts of the domain with FP/SIMD,
  each read back bit for bit as a value. The save and the restore between
  the turns of two threads on a CPU are to be shown by the same QEMU test.
  The domain without FP/SIMD does not apply, and the backing, the address
  space identifier, the states of the process and of the thread and the
  charges belong to other components.
- `cx-19`: its case is `Context::new` of the new thread, equal to that of
  `cx-01`, so the new thread has no value of the destroyed one. The
  handles and the reuse of the slot belong to the objects, lifecycle and
  address-space components, and the domain without FP/SIMD does not apply.
- `cx-28`: its case is the context with FP/SIMD whose `elr` is moved by a
  page. The case of a domain without FP/SIMD does not apply.

Without a case, as the contract's rows state:

- `cx-12`, `cx-22` and `cx-26`: the owner of a saved context and the state
  of a thread belong to the address-space and lifecycle components, and a
  thread gets its initial context when it is created, so a configuration
  that may happen once does not exist.
- `cx-16`: an entry from EL0 saves into the current thread of its CPU and
  names no other.
- `cx-17`: not applicable, since every thread at EL0 has FP/SIMD access.
- `cx-18`: the state of a thread belongs to the lifecycle component.
- `cx-20` and `cx-24`: the reclamation belongs to the lifecycle and
  address-space components, and the invalidation of an address space
  identifier cannot fail.
- `cx-27`: a completed wait that its thread has not consumed does not exist,
  as the waits contract states.
- `cx-29`: the state of a thread and the reclamation belong to the
  lifecycle and address-space components.

## Behaviour changes

- **FP/SIMD for every thread.** The prototype chose FP/SIMD for each
  domain and refused a context without it whose vector registers, FPCR or
  FPSR were not 0. Here every thread at EL0 has FP/SIMD access, and
  `validate` reads `elr`, `sp` and `spsr` alone (`cx-11` and
  `validate_reads_no_other_field` of
  `kernel/src/context/tests/rules.rs`).
- **The save at an entry.** The prototype's capture took the stack pointer
  of the exception frame and left the TLS and FP/SIMD fields 0. By the
  contract, an entry from EL0 stores the FP/SIMD and TLS registers and
  takes the stack pointer from `SP_EL0`. This module captures no register;
  the `fpsimd` adapter of the architecture crate saves the FP/SIMD and TLS
  registers ([its porting record](fpsimd.md)), and the contract's open
  obligations name its tests.
- **Refusal before the return.** The prototype refused an invalid context
  when a domain was suspended and kept the earlier one. Here every entry
  saves the context that EL0 left, and `validate` refuses it before the
  return (`cx-15`); the prototype's check at the configuration of a domain
  is `validate` of the initial context when a thread is created (`cx-14`).
- **Errors.** `validate` and the write entries return the error of the
  broken rule, where the prototype's execution manager returned
  `InvalidContext` for each (`cx-14`, `cx-15`, `cx-23`, `cx-28`).
- **Writes without the manager.** A write entry checks the context against
  the bounds that its caller gives, not against the state of a domain; a
  refused write changes no field, and a write changes its result registers
  alone (`cx-21`, `cx-23`, `cx-25`, `cx-28`, and
  `a_refused_write_changes_no_field` and
  `the_write_entries_change_their_result_registers_alone` of
  `kernel/src/context/tests/rules.rs`).

## Hardware evidence to re-obtain

The prototype's entry to EL0 and capture of a context ran on its own
images. krepi is to obtain its own evidence on QEMU virt with a
Cortex-A76, the machine of `cargo xtask qemu`, through the QEMU tests of
the contract's
[testing obligations](../domains/boot-platform/context/contract.md#testing-obligations):
two processes that interleave by a yield and by timer interrupts and
compare every saved register in each round, the registers of a new process
at its first instruction, the trap of an FP/SIMD instruction in EL1 after
an entry from EL0, and the three contexts with an illegal PC, SP or PSTATE
that the return does not restore. Each board result needs a run on the
Raspberry Pi 5 with a configuration of the
[firmware and lab registry](../../hil/registry.toml).

## Not carried over

- `src/arch/aarch64/context/hardware.rs`, with `enter`, `capture` and
  `return_address`, and `src/arch/aarch64/context/entry.S`: the entry from
  EL0 and the return to it are those of the `el0` adapter of the
  architecture crate, whose assembly takes the offsets from the constants
  of this module, and the save and restore of the FP/SIMD and TLS
  registers with the switch of `CPACR_EL1.FPEN` belong to its `fpsimd`
  adapter, whose [record](fpsimd.md) takes the store and load sequences of
  `entry.S`.
- The per-CPU continuation of `src/arch/aarch64/local.rs`, which
  `hardware.rs` used, and the prototype's `src/cpu_local.rs` and
  `src/arch/aarch64/transaction.rs`: the entry saves into, and the return
  restores from, the context of the current thread that the address-space
  component records, so no per-CPU record and no shared transaction is
  needed.
- `UserContext::from_exception`, which built a context from the exception
  frame of an entry: the entry from EL0 of the architecture crate stores
  into a context of this layout.
- The choice of FP/SIMD for each domain, with the zero FP/SIMD state of a
  context without it.
- The execution manager of `src/execution/context.rs`, apart from the
  rule of its two write methods: its domains, `configure_context`,
  `saved_context` and `suspend`, and the checks of the state of a domain
  and of its wait, which belong to the address-space, lifecycle and waits
  components.
