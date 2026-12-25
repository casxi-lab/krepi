module

public import Krepi.Spec.Creation.Boot
public import Krepi.Spec.Creation.Witnesses.Commit

/-!
# Creation: witnesses of the boot, of `acknowledge` and of the nine entries

Theorems that witness, on concrete states, that `boot_root` and `acknowledge` succeed, with the
whole state that they leave, and give each of their errors; what the plans of the boot are, and
that a staging lasts until the last `acknowledge`; that each of the nine entries accepts a call and
refuses one, and what an armed fault-injection point does; and that the states of the witnesses are
states that the entries reach from the state before the boot
(`docs/domains/objects-capabilities/creation/contract.md`, `The boot of the root`, `Child
processes`, `Quotas and admission` and `Errors`). Every expected value is a literal worked out from
the contract, never computed by the specification; each is proved by evaluation.
-/

@[expose] public section

namespace Krepi.Spec.Creation.Witnesses

open Krepi.Spec.Context (Context)

/-! ## The states -/

/-- The state before the boot of the root with tables of `slots` slots, as the entries of the boot
build it from the capacities, the parameters of the ledger, its frequency and the time 1000, with
32 free frames; none when one of them refuses. -/
def start (slots : UInt32) : Option State := do
  let caps := { CAPS with record.capabilitySlots := slots }
  let t ← (Objects.ObjectTable.new caps 1 ⟨4, 8, 4, 4, 1⟩).toOption
  let tables ← (Capabilities.Tables.new caps (4 * slots.toNat)).toOption
  let l ← (BudgetLedger.Ledger.new ⟨100, 20, 50, 20, 10⟩ 1000000 1000).toOption
  pure (State.init (.init t tables) (.init t l) 32 DIRECTORY LIMITS)

/-- The plan of the root: the page of the boot information, the page of its instructions in the
boot bundle, its two pages for writing, the 16 pages of its stack and the 8 pages of the boot
bundle; its entry is the first address of its instructions. -/
def ROOT_PLAN : RootPlan :=
  ⟨[⟨0x4000000000, 1, .privatePage 0, .readOnly⟩, ⟨0x4000001000, 1, .bundle 4096, .readExecute⟩,
    ⟨0x4000002000, 2, .privatePage 1, .readWrite⟩, ⟨0x40001F0000, 16, .privatePage 3, .readWrite⟩,
    ⟨0x4000200000, 8, .bundle 0, .readOnly⟩], 0x4000001000⟩

/-- `booted` before the last `acknowledge` of the boot, at the step `step`. -/
def booting (step : Nat) : State :=
  world { booted with contexts := List.replicate 8 none }
    ⟨none, some ⟨R, 0x4000001000, step, some ROOT_PLAN⟩⟩

/-- The state in which the plan of the step `step` of the commit of Q is in flight, while P has a
staged creation. -/
def flying (step : Nat) : State :=
  { world twoChildren default with
    records := [⟨some (held [SEGMENT_RX] []), none⟩, .empty, .empty,
      ⟨some (held [SEGMENT_RX, SEGMENT_RW] [⟨65536, 5, 7⟩]),
        some ⟨Q, 0x4020000010, step, none⟩⟩] }

/-! ## `acknowledge` and `boot_root` -/

/-- For a commit: a call before the last gives the next plan and advances the cursor alone; the
last writes the context of the thread of the child, at the entry and at the end of the window,
empties the whole record and gives the handles, that of the child first. For the boot of the root
the last writes the context of its thread, at the end of its own stack, empties the record and
gives no value. -/
theorem acknowledgeOk :
    (flying 0).acknowledge R =
        .ok (flying 1, .plan (.map 0x4020000000 (.bundle 12288) .readExecute)) ∧
      (world twoChildren ⟨some (held [SEGMENT_RX, SEGMENT_RW] []),
          some ⟨Q, 0x4020000010, 5, none⟩⟩).acknowledge R =
        .ok (world { twoChildren with contexts :=
            [some (Context.new 0x4020000000 0x4020010000),
              some (Context.new 0x4020000010 0x4020010000), none, none, none, none, none,
              some (Context.new 0x4000001000 0x4000200000)] } ⟨none, none⟩,
          .child 65540 65543) ∧
      (booting 28).acknowledge R = .ok (world booted ⟨none, none⟩, .root) := by
  decide +kernel

/-- With tables of 2 slots: the root is the process of the reserved slot 3, its thread that of slot
7, both of the kernel domain; it has its two capabilities, with every right of their kinds, the
class and the ceiling control and every holding, its ASID, 1, its limits and its usage, 18 private
pages and 2 capability slots; the root flag is set; and the record of the root has the cursor of
the boot, whose first plan is the copy of the lower kernel set. -/
theorem bootRootOk :
    (start 2).map (·.bootRoot 128 ROOT_PLAN 1000 false) =
      some (.ok (world
        { short booted 2 with
          caps.kernel.table.pools.process := ⟨[FREE, FREE, FREE, KERNELS (quota ⟨3, 0, 0⟩ ⟨3, 0, 0⟩
            ⟨3, 0, 0⟩ ⟨2, 2, 0⟩ ⟨128, 0, 0⟩ ⟨64, 18, 0⟩ ⟨1, 1, 0⟩)], ⟨3, 1, 0⟩⟩
          ledger.state.table.caps.record.capabilitySlots := 2
          contexts := List.replicate 8 none }
        ⟨none, some ⟨R, 0x4000001000, 0, some ROOT_PLAN⟩⟩, .plan .cloneKernel)) := by
  decide +kernel

/-- R has an empty record, and a staged creation without a cursor; another call after the last of a
commit and of the boot; and a stale reference of the process that has the cursor. -/
theorem acknowledgeInvalidState :
    (idle parent).acknowledge R = .error .invalidState ∧
      (prepared parent).acknowledge R = .error .invalidState ∧
      ((flying 5).acknowledge R).map (·.1.acknowledge R) = .ok (.error .invalidState) ∧
      ((booting 28).acknowledge R).map (·.1.acknowledge R) = .ok (.error .invalidState) ∧
      (flying 0).acknowledge ⟨1, 3, 2⟩ = .error .invalidState := by decide +kernel

/-- Tables of 1 slot. -/
theorem bootRootRootSlots :
    (start 1).map (·.bootRoot 128 ROOT_PLAN 1000 false) = some (.error .rootSlots) := by
  decide +kernel

/-- A second boot, once the root has booted. -/
theorem bootRootAdmissionRejected :
    (idle booted).bootRoot 128 ROOT_PLAN 1000 false = .error .amountRejected := by decide +kernel

/-- **The order of `boot_root`.** `RootSlots` and `AdmissionRejected`. -/
theorem bootRootOrder :
    (idle (short booted 1)).bootRoot 128 ROOT_PLAN 1000 false = .error .rootSlots := by
  decide +kernel

/-! ## The nine entries -/

/-- For each entry, a state and a call that succeeds; and a state, a call that is refused and its
error. -/
def accepted : EntryPoint → State × Call
  | .createEndpoint => (idle parent, .createEndpoint R 65536 65539 4)
  | .createNotification => (idle parent, .createNotification R 65536 4)
  | .spawnBegin => (idle parent, .spawnBegin R 65536 SLOTS PAGES OBJECTS 1)
  | .spawnSegment => (fresh, .spawnSegment R SEGMENT_RX)
  | .spawnGrant => (fresh, .spawnGrant R 65536 1 6)
  | .spawnCommit =>
    (prepared parent, .spawnCommit DECODE R RT ⟨65536, 0x4020000000, 0x0201, ⟨0, 12, 3⟩⟩ 1000)
  | .spawnAbort => (fresh, .spawnAbort R)
  | .acknowledge => (flying 0, .acknowledge R)
  | .bootRoot => ((start 8).getD default, .bootRoot 128 ROOT_PLAN 1000)
@[inherit_doc accepted] def refused : EntryPoint → State × Call × Error
  | .createEndpoint => (idle parent, .createEndpoint R 65544 65539 4, .invalidHandle)
  | .createNotification => (idle parent, .createNotification R 65536 8, .invalidSlot)
  | .spawnBegin => (fresh, .spawnBegin R 65536 SLOTS PAGES OBJECTS 1, .staged)
  | .spawnSegment => (idle parent, .spawnSegment R SEGMENT_RX, .notStaged)
  | .spawnGrant => (fresh, .spawnGrant R 65536 1 0, .slotTaken)
  | .spawnCommit =>
    (fresh, .spawnCommit DECODE R RT ⟨65536, 0x4020000000, 0x0201, ⟨0, 12, 3⟩⟩ 1000, .noSegment)
  | .spawnAbort => (idle parent, .spawnAbort R, .notStaged)
  | .acknowledge => (idle parent, .acknowledge R, .invalidState)
  | .bootRoot => (idle booted, .bootRoot 128 ROOT_PLAN 1000, .amountRejected)

/-- No entry refuses every call: each accepts one. -/
theorem notAlwaysRejecting (e : EntryPoint) :
    (accepted e).2.entry = e ∧ ((accepted e).1.apply (accepted e).2).isOk = true := by
  cases e <;> decide +kernel

/-- No entry accepts every call: each refuses one, with the error of the contract. -/
theorem notAlwaysSucceeding (e : EntryPoint) :
    (refused e).2.1.entry = e ∧
      (refused e).1.apply (refused e).2.1 = .error (refused e).2.2 := by
  cases e <;> decide +kernel

/-! ## The usage, and the injected faults -/

/-- **The usage of the other creations.** `create_endpoint` and `create_notification` charge one of
their item and one capability slot to R, and no limit changes; the boot charges the root to the
control usage of the kernel domain alone, gives the root its limits, and charges to it its 18
private pages of loaded images and its 2 capability slots, as many as its filled entries. -/
theorem createAndBootUsageFields :
    (parent.createEndpoint R 65536 65539 4 false).map (·.1.caps.kernel.table.pools.process) =
        .ok (processes (quota ⟨3, 1, 0⟩ ⟨2, 1, 0⟩ ⟨2, 0, 0⟩ ⟨8, 5, 0⟩ ⟨124, 0, 0⟩ ⟨56, 18, 0⟩
          ⟨1, 1, 0⟩)) ∧
      (parent.createNotification R 65536 4 false).map (·.1.caps.kernel.table.pools.process) =
        .ok (processes (quota ⟨3, 1, 0⟩ ⟨2, 0, 0⟩ ⟨2, 1, 0⟩ ⟨8, 5, 0⟩ ⟨124, 0, 0⟩ ⟨56, 18, 0⟩
          ⟨1, 1, 0⟩)) ∧
      (start 8).map (fun s => (s.bootRoot 128 ROOT_PLAN 1000 false).map fun (s, _) =>
          (s.core.table.kernel, s.core.table.pools.process, s.core.caps.state.filledIn 3)) =
        some (.ok (quota ⟨0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
          ⟨[FREE, FREE, FREE, KERNELS (quota ⟨3, 0, 0⟩ ⟨3, 0, 0⟩ ⟨3, 0, 0⟩ ⟨8, 2, 0⟩ ⟨128, 0, 0⟩
            ⟨64, 18, 0⟩ ⟨1, 1, 0⟩)], ⟨3, 1, 0⟩⟩, 2)) := by
  decide +kernel

/-- The state after a call whose fault-injection point is armed, or its error; `acknowledge` has
none. -/
def armed (s : State) : Call → Except Error State
  | .createEndpoint p c t i => (s.createEndpoint p c t i true).map (·.1)
  | .createNotification p c i => (s.createNotification p c i true).map (·.1)
  | .spawnBegin p c r1 r2 r3 i => s.spawnBegin p c r1 r2 r3 i true
  | .spawnSegment p t => s.spawnSegment p t true
  | .spawnGrant p g r i => s.spawnGrant p g r i true
  | .spawnCommit d p t a now => (s.spawnCommit d p t a now true).map (·.1)
  | .spawnAbort p => s.spawnAbort p true
  | .acknowledge p => (s.acknowledge p).map (·.1)
  | .bootRoot m p now => (s.bootRoot m p now true).map (·.1)

/-- **Injected faults.** Each of the eight entries with a fault-injection point gives
`InjectedFault` where the same call succeeds without it (`notAlwaysRejecting`), with no state and
no plan, so the state from before the call stays; and a check that fails gives its own error first.
-/
theorem faultInjection (e : EntryPoint) (h : e ≠ .acknowledge) :
    armed (accepted e).1 (accepted e).2 = .error .injectedFault ∧
      armed (refused e).1 (refused e).2.1 = .error (refused e).2.2 := by
  cases e <;> first | exact absurd rfl h | decide +kernel

/-! ## The plans of the boot, and the cursor of a commit -/

/-- What the boot of the root gives: the copy of the lower kernel set, the page of the boot
information, the page of the instructions, the two pages for writing, the 16 pages of the stack and
the 8 pages of the boot bundle, none of them a copy of bytes; and then the result. -/
def BOOT_STEPS : List Step :=
  [.plan .cloneKernel, .plan (.map 0x4000000000 (.privatePage 0) .readOnly),
    .plan (.map 0x4000001000 (.bundle 4096) .readExecute),
    .plan (.map 0x4000002000 (.privatePage 1) .readWrite),
    .plan (.map 0x4000003000 (.privatePage 2) .readWrite)] ++
  ([(0x40001F0000, 3), (0x40001F1000, 4), (0x40001F2000, 5), (0x40001F3000, 6),
    (0x40001F4000, 7), (0x40001F5000, 8), (0x40001F6000, 9), (0x40001F7000, 10),
    (0x40001F8000, 11), (0x40001F9000, 12), (0x40001FA000, 13), (0x40001FB000, 14),
    (0x40001FC000, 15), (0x40001FD000, 16), (0x40001FE000, 17), (0x40001FF000, 18)].map
      fun (a, n) => Step.plan (.map a (.privatePage n) .readWrite)) ++
  ([(0x4000200000, 0), (0x4000201000, 4096), (0x4000202000, 8192), (0x4000203000, 12288),
    (0x4000204000, 16384), (0x4000205000, 20480), (0x4000206000, 24576), (0x4000207000, 28672)].map
      fun (a, n) => Step.plan (.map a (.bundle n) .readOnly)) ++ [.root]

/-- **The plans of the boot of the root**, one at a time in this order; no other call follows the
result. -/
theorem bootPlansInOrder :
    (start 8).map (fun s => (s.bootRoot 128 ROOT_PLAN 1000 false).toOption.map
        fun (s, step) => step :: acknowledged s R 40) = some (some BOOT_STEPS) := by
  decide +kernel

/-- The state before the commit of `spawnCommitOk`, in which P has staged a creation as well. -/
def bothStaged : State :=
  { prepared { parent with dispatch := some ⟨RT, RT, 1210⟩ } [⟨65536, 5, 7⟩, ⟨65538, 3, 2⟩] with
    records := [⟨some (held [SEGMENT_RX] []), none⟩, .empty, .empty,
      ⟨some (held [SEGMENT_RX, SEGMENT_RW] [⟨65536, 5, 7⟩, ⟨65538, 3, 2⟩]), none⟩] }

/-- **A staging lasts until the last `acknowledge`.** The commit of R writes the record of R alone:
what P, the former last child of R, has staged stays. Each call before the last advances the cursor
and changes nothing else, so the record keeps what was staged and P its own record; in each of
these states `spawn_begin` finds a staged creation, and the other operations of a child none; and
the last call empties the record of R alone, after which `spawn_begin` succeeds again. -/
theorem cursorInFlight :
    (bothStaged.spawnCommit DECODE R RT ⟨65536, 0x4020000010, 0x0202, ⟨5, 12, 3⟩⟩ 1325 false).map
        (·.1) =
      .ok { world twoChildren default with
        records := bothStaged.records.set 3 ⟨some (held [SEGMENT_RX, SEGMENT_RW]
          [⟨65536, 5, 7⟩, ⟨65538, 3, 2⟩]), some ⟨Q, 0x4020000010, 0, none⟩⟩ } ∧
    (∀ k ∈ [0, 1, 2, 3, 4], ((flying k).acknowledge R).map (·.1) = .ok (flying (k + 1))) ∧
      (∀ k ∈ [0, 1, 2, 3, 4, 5], BeginRefused .staged (flying k) ∧
        SegmentRefused .notStaged (flying k) 4096 4096 0x4020001000 4096 4 ∧
        GrantRefused .notStaged (flying k) ∧ CommitRefused .notStaged (commit (flying k)) ∧
        (flying k).spawnAbort R false = .error .notStaged) ∧
      ((flying 5).acknowledge R).map (fun (s, _) => (s.records,
          (s.spawnBegin R 65536 0x1FF_0006_0005 0x3_0000_0000 0 1 false).isOk)) =
        .ok ([⟨some (held [SEGMENT_RX] []), none⟩, ⟨none, none⟩, ⟨none, none⟩, ⟨none, none⟩],
          true) := by
  decide +kernel

/-! ## The states of the witnesses are reached -/

/-- The state after calls, none when one of them is refused. -/
def calls (s : State) : List Call → Option State
  | [] => some s
  | c :: cs => (s.apply c).toOption.bind (calls · cs)

/-- **The states of the witnesses.** From the state before the boot, the boot of the root with its
29 plans reaches `booted`; and from there the staging of P, its two segments, its commit and its 6
plans reach `parent`, each with an empty record. -/
theorem fixtureReached :
    (start 8).bind (calls · (.bootRoot 128 ROOT_PLAN 1000 :: List.replicate 29 (.acknowledge R))) =
        some (idle booted) ∧
      calls (idle booted) ([.spawnBegin R 65536 0x1FF_0003_0002 0x8_0000_0004 0x400_0020_0000 1,
          .spawnSegment R SEGMENT_RX, .spawnSegment R SEGMENT_RW,
          .spawnCommit DECODE R RT ⟨65536, 0x4020000000, 0x0201, ⟨0, 30, 10⟩⟩ 1000] ++
            List.replicate 6 (.acknowledge R)) =
        some (idle parent) := by
  decide +kernel

end Krepi.Spec.Creation.Witnesses
