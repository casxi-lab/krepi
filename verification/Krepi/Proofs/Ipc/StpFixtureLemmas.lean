module

public import Krepi.SpecTests.Ipc.Stp
import Mathlib.Util.CountHeartbeats

/-!
# IPC: literal states of the specification tests

The kernel decides a specification test by evaluating its steps from the
fixture. A step after the creation of an endpoint, unevaluated (the fixture
`F` ends with one), costs it far more than the same step from the evaluated
state, so the costliest tests are decided from literal states:

- `LF` and `LF10`, the fixtures `F` and `F10` (`F_eq`, `F10_eq`);
- `LC2` and `LN2`, `F` after the two endpoints of `CYCLE` and of `NESTED`
  (`cycle_ok`, `nested_ok`);
- `K1` to `K9`, `F10` after each link of the chain of nested calls of
  `LendingRejected`, each written as the change of the one before
  (`chain_ok1` to `chain_ok9`), with `lendChain_run`, the chain as a list of
  steps;
- `obs_run`, `obs_run1` and `obs_run2`: what a case gives after leading steps
  whose state is known.

Each literal is checked by one kernel decision. Mathlib is imported so that
the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.StpFixtureLemmas

open Krepi.Spec Krepi.Spec.Ipc Krepi.SpecTests.Ipc

/-- Equality of two `Except` values, decided by their constructors and
payloads, so that the kernel decides the equations of states below. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## Steps with a known state -/

/-- The state after the steps `l` from `s`, or the error of the first that
fails. -/
def run (s : State) (l : List Step) : Except IpcError State := l.foldlM (fun s g => g s) s

/-- What a case gives after leading steps `l₁` whose state is `s'`. -/
theorem obs_run {α : Type} {s s' : State} {l₁ l₂ : List Step} {f : State → Except IpcError α}
    (h : run s l₁ = .ok s') : obs s (l₁ ++ l₂) f = obs s' l₂ f := by
  simp only [obs, run] at h ⊢; rw [List.foldlM_append, h]; rfl

/-- `obs_run` for one leading step. -/
theorem obs_run1 {α : Type} {s s' : State} {g : Step} {l : List Step}
    {f : State → Except IpcError α} (h : run s [g] = .ok s') : obs s (g :: l) f = obs s' l f :=
  obs_run (l₂ := l) h

/-- `obs_run` for two leading steps. -/
theorem obs_run2 {α : Type} {s s' : State} {g₁ g₂ : Step} {l : List Step}
    {f : State → Except IpcError α} (h : run s [g₁, g₂] = .ok s') :
    obs s (g₁ :: g₂ :: l) f = obs s' l f :=
  obs_run (l₂ := l) h

/-- The receive and the call of the link `j + 1` of `lendChain`, after its
endpoint. -/
def chainTail (s : State) (j : Nat) : Except IpcError State := do
  let (s, _) ← receiveBy s (j + 2) (h 0 1) 0 2 3 (UInt64.ofNat (2 * j + 2))
  pure (← callBy s (j + 1) (h 1 1) ⟨0, 0⟩ 0 (UInt64.ofNat (2 * j + 3))).1

/-- The steps of `lendChain s k`. -/
def chain (k : Nat) : List Step :=
  (List.range k).flatMap fun j => [(link · (j + 1)), (chainTail · j)]

/-- `lendChain` runs the steps of `chain`. -/
theorem lendChain_run (s : State) (k : Nat) : lendChain s k = run s (chain k) := by
  unfold lendChain run chain
  induction List.range k generalizing s with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldlM_cons, List.flatMap_cons, List.foldlM_append, List.foldlM_nil, ih,
      chainTail, bind_assoc, bind_pure, pure_bind]

/-- A case whose first step is `lendChain` runs the steps of `chain`. -/
theorem obs_lendChain {α : Type} {s : State} {k : Nat} {l : List Step}
    {f : State → Except IpcError α} : obs s ((lendChain · k) :: l) f = obs s (chain k ++ l) f := by
  simp only [obs, List.foldlM_cons, List.foldlM_append, lendChain_run, run, bind_assoc]

/-! ## Literal states -/

/-- A slot of the kernel domain with `n` capability slots of which `used`
are used, as the process slots of the fixtures hold. -/
def pslot (n used : UInt64) : Objects.Slot :=
  ⟨.allocated .kernel, 1, ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨n, used, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
    ⟨1, 1, 0⟩⟩⟩⟩

/-- A slot owned by the process of process slot `i`. -/
def owned (i : UInt32) : Objects.Slot := ⟨.allocated (.process ⟨1, i, 1⟩), 1, .zero⟩

/-- A usable capability of the kind `k` with the rights `r` to `o` with the
badge `b`, at generation 1. -/
def cap (k : Objects.Kind) (r : UInt8) (o : Objects.ObjectRef) (b : UInt64) :
    Capabilities.Entry :=
  ⟨.usable, 1, 1, k, r, .clear, o, b, .none, [], .none, .none, .none, .none⟩

/-- The budget record of a created thread, on the context `src`. -/
def brec (src : Option BudgetLedger.Source) : BudgetLedger.Record :=
  ⟨.interactive, .interactive, ⟨0, 4, 0⟩, 0, 0, 0, src, .interactive, 0⟩

/-- The fixture `F`. -/
def LF : State :=
  ⟨⟨⟨⟨⟨6, 6, 3, 1, 1, 12, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩, 1, ⟨⟨([.fresh] ++ List.replicate 4
    (pslot 12 1) ++ [pslot 12 0]), ⟨1, 5, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩, owned 1, owned 2,
    owned 3, owned 4, owned 5], ⟨0, 6, 0⟩⟩, ⟨[owned 5, .fresh, .fresh], ⟨2, 1, 0⟩⟩,
    ⟨[.fresh], ⟨1, 0, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩], ⟨0, 1, 0⟩⟩, ⟨[.fresh], ⟨1, 0, 0⟩⟩⟩,
    .zero⟩, [List.replicate 12 Capabilities.Entry.fresh,
    ([cap .endpoint 5 ⟨3, 0, 1⟩ 0] ++ List.replicate 11 Capabilities.Entry.fresh),
    ([cap .endpoint 5 ⟨3, 0, 1⟩ 0] ++ List.replicate 11 Capabilities.Entry.fresh),
    ([cap .endpoint 2 ⟨3, 0, 1⟩ 0] ++ List.replicate 11 Capabilities.Entry.fresh),
    ([cap .endpoint 5 ⟨3, 0, 1⟩ 0] ++ List.replicate 11 Capabilities.Entry.fresh),
    List.replicate 12 Capabilities.Entry.fresh], ⟨List.replicate 6 0, List.replicate 6 0, [4, 0, 0],
    [0], [0], [0]⟩⟩, ⟨⟨⟨0, 100, ⟨20, 50, 20⟩, 10, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0, 0⟩, true⟩,
    ([⟨.control, .control, ⟨20, 30, 20⟩, 0, 0, 0, none, .control, 0⟩] ++ List.replicate 5
    (brec none)), ⟨⟨⟨6, 6, 3, 1, 1, 12, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩, 1,
    ⟨⟨List.replicate 6 Objects.Slot.fresh, ⟨6, 0, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩, owned 1,
    owned 2, owned 3, owned 4, owned 5], ⟨0, 6, 0⟩⟩, ⟨List.replicate 3 Objects.Slot.fresh,
    ⟨3, 0, 0⟩⟩, ⟨[.fresh], ⟨1, 0, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩], ⟨0, 1, 0⟩⟩,
    ⟨[.fresh], ⟨1, 0, 0⟩⟩⟩, .zero⟩⟩, ([none] ++ List.replicate 5 (some 0)), List.replicate 6 none⟩,
    [⟨⟨2, 3, 1⟩, none, none, none⟩, .cleared, .cleared], List.replicate 6 ThreadSlot.fresh, none⟩

/-- The fixture `F10`. -/
def LF10 : State :=
  ⟨⟨⟨⟨⟨11, 11, 9, 1, 1, 4, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩, 1, ⟨⟨([.fresh] ++ List.replicate 10
    (pslot 4 0)), ⟨1, 10, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩, owned 1, owned 2, owned 3, owned 4,
    owned 5, owned 6, owned 7, owned 8, owned 9, owned 10], ⟨0, 11, 0⟩⟩,
    ⟨List.replicate 9 Objects.Slot.fresh, ⟨9, 0, 0⟩⟩, ⟨[.fresh], ⟨1, 0, 0⟩⟩,
    ⟨[⟨.allocated .kernel, 1, .zero⟩], ⟨0, 1, 0⟩⟩, ⟨[.fresh], ⟨1, 0, 0⟩⟩⟩, .zero⟩, List.replicate 11
    (List.replicate 4 Capabilities.Entry.fresh), ⟨List.replicate 11 0, List.replicate 11 0,
    List.replicate 9 0, [0], [0], [0]⟩⟩, ⟨⟨⟨0, 100, ⟨20, 50, 20⟩, 10, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
    ⟨0, 0, 0⟩, true⟩, ([⟨.control, .control, ⟨20, 10, 20⟩, 0, 0, 0, none, .control,
    0⟩] ++ List.replicate 10 (brec none)), ⟨⟨⟨11, 11, 9, 1, 1, 4, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩, 1,
    ⟨⟨List.replicate 11 Objects.Slot.fresh, ⟨11, 0, 0⟩⟩, ⟨[⟨.allocated .kernel, 1, .zero⟩, owned 1,
    owned 2, owned 3, owned 4, owned 5, owned 6, owned 7, owned 8, owned 9, owned 10], ⟨0, 11, 0⟩⟩,
    ⟨List.replicate 9 Objects.Slot.fresh, ⟨9, 0, 0⟩⟩, ⟨[.fresh], ⟨1, 0, 0⟩⟩,
    ⟨[⟨.allocated .kernel, 1, .zero⟩], ⟨0, 1, 0⟩⟩, ⟨[.fresh], ⟨1, 0, 0⟩⟩⟩, .zero⟩⟩,
    ([none] ++ List.replicate 10 (some 0)), List.replicate 11 none⟩,
    List.replicate 9 Endpoint.cleared, List.replicate 11 ThreadSlot.fresh, none⟩

/-- `F` after the two endpoints of `CYCLE`. -/
def LC2 : State :=
  { LF with
    caps.objects.pools.process := ⟨[.fresh, pslot 12 3, pslot 12 2, pslot 12 2, pslot 12 1,
      pslot 12 0], ⟨1, 5, 0⟩⟩,
    caps.objects.pools.endpoint := ⟨List.replicate 3 (owned 5), ⟨0, 3, 0⟩⟩,
    caps.tables := (((LF.caps.tables.set 1 (((LF.caps.tables.getD 1 default).set 3
      (cap .endpoint 2 ⟨3, 2, 1⟩ 0)).set 4 (cap .endpoint 5 ⟨3, 1, 1⟩ 0))).set 2
      ((LF.caps.tables.getD 2 default).set 3 (cap .endpoint 2 ⟨3, 1, 1⟩ 0))).set 3
      ((LF.caps.tables.getD 3 default).set 4 (cap .endpoint 5 ⟨3, 2, 1⟩ 0))),
    caps.counts.endpoint := [4, 2, 2],
    endpoints := ((LF.endpoints.set 1 ⟨⟨2, 2, 1⟩, none, none, none⟩).set 2
      ⟨⟨2, 1, 1⟩, none, none, none⟩) }

/-- `F` after the two endpoints of `NESTED`. -/
def LN2 : State :=
  { LF with
    caps.objects.pools.process := ⟨([.fresh] ++ List.replicate 4 (pslot 12 2) ++ [pslot 12 0]),
      ⟨1, 5, 0⟩⟩,
    caps.objects.pools.endpoint := ⟨List.replicate 3 (owned 5), ⟨0, 3, 0⟩⟩,
    caps.tables := ((((LF.caps.tables.set 1 ((LF.caps.tables.getD 1 default).set 3
      (cap .endpoint 2 ⟨3, 1, 1⟩ 0))).set 2 ((LF.caps.tables.getD 2 default).set 4
      (cap .endpoint 5 ⟨3, 1, 1⟩ 0))).set 3 ((LF.caps.tables.getD 3 default).set 4
      (cap .endpoint 5 ⟨3, 2, 1⟩ 0))).set 4 ((LF.caps.tables.getD 4 default).set 3
      (cap .endpoint 2 ⟨3, 2, 1⟩ 0))),
    caps.counts.endpoint := [4, 2, 2],
    endpoints := ((LF.endpoints.set 1 ⟨⟨2, 1, 1⟩, none, none, none⟩).set 2
      ⟨⟨2, 4, 1⟩, none, none, none⟩) }

/-- `F10` after the link 1 of the chain. -/
def K1 : State :=
  { LF10 with
    caps.objects.pools.process := ⟨([.fresh, pslot 4 1, pslot 4 1] ++ List.replicate 8 (pslot 4 0)),
      ⟨1, 10, 0⟩⟩,
    caps.objects.pools.endpoint := ⟨([owned 2] ++ List.replicate 8 Objects.Slot.fresh), ⟨8, 1, 0⟩⟩,
    caps.tables := ((LF10.caps.tables.set 1 [.fresh, cap .endpoint 5 ⟨3, 0, 1⟩ 0, .fresh,
      .fresh]).set 2 ((LF10.caps.tables.getD 2 default).set 0 (cap .endpoint 2 ⟨3, 0, 1⟩ 0))),
    caps.counts.endpoint := ([2] ++ List.replicate 8 0),
    endpoints := (LF10.endpoints.set 0 ⟨⟨2, 2, 1⟩, none, none, none⟩) }

/-- `F10` after the links 1 to 2 of the chain. -/
def K2 : State :=
  { K1 with
    caps.objects.pools.process := ⟨([.fresh, pslot 4 1, pslot 4 3, pslot 4 1] ++ List.replicate 7
      (pslot 4 0)), ⟨1, 10, 0⟩⟩,
    caps.objects.pools.endpoint := ⟨([owned 2, owned 3] ++ List.replicate 7 Objects.Slot.fresh),
      ⟨7, 2, 0⟩⟩,
    caps.tables := ((K1.caps.tables.set 2 [cap .endpoint 2 ⟨3, 0, 1⟩ 0, cap .endpoint 5 ⟨3, 1, 1⟩ 0,
      cap .reply 1 ⟨2, 1, 1⟩ 1, .fresh]).set 3 ((K1.caps.tables.getD 3 default).set 0
      (cap .endpoint 2 ⟨3, 1, 1⟩ 0))),
    caps.counts.endpoint := ([2, 2] ++ List.replicate 7 0),
    ledger.state.records := (K1.ledger.state.records.set 2 (brec (some ⟨⟨2, 1, 1⟩, 1⟩))),
    ledger.lentTo := (K1.ledger.lentTo.set 1 (some 2)),
    endpoints := (K1.endpoints.set 1 ⟨⟨2, 3, 1⟩, none, none, none⟩),
    threads := ((K1.threads.set 1 ⟨⟨1, .delivered, 0, ⟨0, 0⟩, none, none, none⟩, ⟨.call, ⟨3, 0, 1⟩,
      [⟨1, 1, 1, 1⟩], 1, 0, none, none, none⟩, .blocked, none⟩).set 2 ⟨⟨1, .none, 0, ⟨0, 0⟩, none,
      none, some 1⟩, ⟨.none, ⟨3, 0, 1⟩, [⟨2, 1, 0, 1⟩], 1, 0, none, none, none⟩, .ready, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩) }

/-- `F10` after the links 1 to 3 of the chain. -/
def K3 : State :=
  { K2 with
    caps.objects.pools.process := ⟨([.fresh, pslot 4 1, pslot 4 3, pslot 4 3,
      pslot 4 1] ++ List.replicate 6 (pslot 4 0)), ⟨1, 10, 0⟩⟩,
    caps.objects.pools.endpoint :=
      ⟨([owned 2, owned 3, owned 4] ++ List.replicate 6 Objects.Slot.fresh), ⟨6, 3, 0⟩⟩,
    caps.tables := ((K2.caps.tables.set 3 [cap .endpoint 2 ⟨3, 1, 1⟩ 0, cap .endpoint 5 ⟨3, 2, 1⟩ 0,
      cap .reply 1 ⟨2, 2, 1⟩ 1, .fresh]).set 4 ((K2.caps.tables.getD 4 default).set 0
      (cap .endpoint 2 ⟨3, 2, 1⟩ 0))),
    caps.counts.endpoint := (K2.caps.counts.endpoint.set 2 2),
    ledger.state.records := (K2.ledger.state.records.set 3 (brec (some ⟨⟨2, 1, 1⟩, 2⟩))),
    ledger.lentTo := (K2.ledger.lentTo.set 2 (some 3)),
    endpoints := (K2.endpoints.set 2 ⟨⟨2, 4, 1⟩, none, none, none⟩),
    threads := ((K2.threads.set 2 ⟨⟨1, .delivered, 0, ⟨0, 0⟩, none, none, some 1⟩, ⟨.call,
      ⟨3, 1, 1⟩, [⟨2, 1, 1, 1⟩], 2, 0, none, none, none⟩, .blocked, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩).set 3 ⟨⟨1, .none, 0, ⟨0, 0⟩, none, none, some 2⟩, ⟨.none,
      ⟨3, 1, 1⟩, [⟨3, 1, 0, 1⟩], 1, 0, none, none, none⟩, .ready, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩) }

/-- `F10` after the links 1 to 4 of the chain. -/
def K4 : State :=
  { K3 with
    caps.objects.pools.process.slots := ((K3.caps.objects.pools.process.slots.set 4
      (pslot 4 3)).set 5 (pslot 4 1)),
    caps.objects.pools.endpoint := ⟨([owned 2, owned 3, owned 4,
      owned 5] ++ List.replicate 5 Objects.Slot.fresh), ⟨5, 4, 0⟩⟩,
    caps.tables := ((K3.caps.tables.set 4 [cap .endpoint 2 ⟨3, 2, 1⟩ 0, cap .endpoint 5 ⟨3, 3, 1⟩ 0,
      cap .reply 1 ⟨2, 3, 1⟩ 1, .fresh]).set 5 ((K3.caps.tables.getD 5 default).set 0
      (cap .endpoint 2 ⟨3, 3, 1⟩ 0))),
    caps.counts.endpoint := (K3.caps.counts.endpoint.set 3 2),
    ledger.state.records := (K3.ledger.state.records.set 4 (brec (some ⟨⟨2, 1, 1⟩, 3⟩))),
    ledger.lentTo := (K3.ledger.lentTo.set 3 (some 4)),
    endpoints := (K3.endpoints.set 3 ⟨⟨2, 5, 1⟩, none, none, none⟩),
    threads := ((K3.threads.set 3 ⟨⟨1, .delivered, 0, ⟨0, 0⟩, none, none, some 2⟩, ⟨.call,
      ⟨3, 2, 1⟩, [⟨3, 1, 1, 1⟩], 2, 0, none, none, none⟩, .blocked, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩).set 4 ⟨⟨1, .none, 0, ⟨0, 0⟩, none, none, some 3⟩, ⟨.none,
      ⟨3, 2, 1⟩, [⟨4, 1, 0, 1⟩], 1, 0, none, none, none⟩, .ready, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩) }

/-- `F10` after the links 1 to 5 of the chain. -/
def K5 : State :=
  { K4 with
    caps.objects.pools.process.slots := ((K4.caps.objects.pools.process.slots.set 5
      (pslot 4 3)).set 6 (pslot 4 1)),
    caps.objects.pools.endpoint := ⟨([owned 2, owned 3, owned 4, owned 5,
      owned 6] ++ List.replicate 4 Objects.Slot.fresh), ⟨4, 5, 0⟩⟩,
    caps.tables := ((K4.caps.tables.set 5 [cap .endpoint 2 ⟨3, 3, 1⟩ 0, cap .endpoint 5 ⟨3, 4, 1⟩ 0,
      cap .reply 1 ⟨2, 4, 1⟩ 1, .fresh]).set 6 ((K4.caps.tables.getD 6 default).set 0
      (cap .endpoint 2 ⟨3, 4, 1⟩ 0))),
    caps.counts.endpoint := (K4.caps.counts.endpoint.set 4 2),
    ledger.state.records := (K4.ledger.state.records.set 5 (brec (some ⟨⟨2, 1, 1⟩, 4⟩))),
    ledger.lentTo := (K4.ledger.lentTo.set 4 (some 5)),
    endpoints := (K4.endpoints.set 4 ⟨⟨2, 6, 1⟩, none, none, none⟩),
    threads := ((K4.threads.set 4 ⟨⟨1, .delivered, 0, ⟨0, 0⟩, none, none, some 3⟩, ⟨.call,
      ⟨3, 3, 1⟩, [⟨4, 1, 1, 1⟩], 2, 0, none, none, none⟩, .blocked, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩).set 5 ⟨⟨1, .none, 0, ⟨0, 0⟩, none, none, some 4⟩, ⟨.none,
      ⟨3, 3, 1⟩, [⟨5, 1, 0, 1⟩], 1, 0, none, none, none⟩, .ready, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩) }

/-- `F10` after the links 1 to 6 of the chain. -/
def K6 : State :=
  { K5 with
    caps.objects.pools.process.slots := ((K5.caps.objects.pools.process.slots.set 6
      (pslot 4 3)).set 7 (pslot 4 1)),
    caps.objects.pools.endpoint := ⟨([owned 2, owned 3, owned 4, owned 5, owned 6,
      owned 7] ++ List.replicate 3 Objects.Slot.fresh), ⟨3, 6, 0⟩⟩,
    caps.tables := ((K5.caps.tables.set 6 [cap .endpoint 2 ⟨3, 4, 1⟩ 0, cap .endpoint 5 ⟨3, 5, 1⟩ 0,
      cap .reply 1 ⟨2, 5, 1⟩ 1, .fresh]).set 7 ((K5.caps.tables.getD 7 default).set 0
      (cap .endpoint 2 ⟨3, 5, 1⟩ 0))),
    caps.counts.endpoint := (K5.caps.counts.endpoint.set 5 2),
    ledger.state.records := (K5.ledger.state.records.set 6 (brec (some ⟨⟨2, 1, 1⟩, 5⟩))),
    ledger.lentTo := (K5.ledger.lentTo.set 5 (some 6)),
    endpoints := (K5.endpoints.set 5 ⟨⟨2, 7, 1⟩, none, none, none⟩),
    threads := ((K5.threads.set 5 ⟨⟨1, .delivered, 0, ⟨0, 0⟩, none, none, some 4⟩, ⟨.call,
      ⟨3, 4, 1⟩, [⟨5, 1, 1, 1⟩], 2, 0, none, none, none⟩, .blocked, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩).set 6 ⟨⟨1, .none, 0, ⟨0, 0⟩, none, none, some 5⟩, ⟨.none,
      ⟨3, 4, 1⟩, [⟨6, 1, 0, 1⟩], 1, 0, none, none, none⟩, .ready, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩) }

/-- `F10` after the links 1 to 7 of the chain. -/
def K7 : State :=
  { K6 with
    caps.objects.pools.process := ⟨([.fresh, pslot 4 1] ++ List.replicate 6 (pslot 4 3) ++
      [pslot 4 1, pslot 4 0, pslot 4 0]), ⟨1, 10, 0⟩⟩,
    caps.objects.pools.endpoint := ⟨[owned 2, owned 3, owned 4, owned 5, owned 6, owned 7, owned 8,
      .fresh, .fresh], ⟨2, 7, 0⟩⟩,
    caps.tables := ((K6.caps.tables.set 7 [cap .endpoint 2 ⟨3, 5, 1⟩ 0, cap .endpoint 5 ⟨3, 6, 1⟩ 0,
      cap .reply 1 ⟨2, 6, 1⟩ 1, .fresh]).set 8 ((K6.caps.tables.getD 8 default).set 0
      (cap .endpoint 2 ⟨3, 6, 1⟩ 0))),
    caps.counts.endpoint := (List.replicate 7 2 ++ [0, 0]),
    ledger.state.records := (K6.ledger.state.records.set 7 (brec (some ⟨⟨2, 1, 1⟩, 6⟩))),
    ledger.lentTo := (K6.ledger.lentTo.set 6 (some 7)),
    endpoints := (K6.endpoints.set 6 ⟨⟨2, 8, 1⟩, none, none, none⟩),
    threads := ((K6.threads.set 6 ⟨⟨1, .delivered, 0, ⟨0, 0⟩, none, none, some 5⟩, ⟨.call,
      ⟨3, 5, 1⟩, [⟨6, 1, 1, 1⟩], 2, 0, none, none, none⟩, .blocked, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩).set 7 ⟨⟨1, .none, 0, ⟨0, 0⟩, none, none, some 6⟩, ⟨.none,
      ⟨3, 5, 1⟩, [⟨7, 1, 0, 1⟩], 1, 0, none, none, none⟩, .ready, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩) }

/-- `F10` after the links 1 to 8 of the chain. -/
def K8 : State :=
  { K7 with
    caps.objects.pools.process := ⟨([.fresh, pslot 4 1] ++ List.replicate 7 (pslot 4 3) ++
      [pslot 4 1, pslot 4 0]), ⟨1, 10, 0⟩⟩,
    caps.objects.pools.endpoint := ⟨[owned 2, owned 3, owned 4, owned 5, owned 6, owned 7, owned 8,
      owned 9, .fresh], ⟨1, 8, 0⟩⟩,
    caps.tables := ((K7.caps.tables.set 8 [cap .endpoint 2 ⟨3, 6, 1⟩ 0, cap .endpoint 5 ⟨3, 7, 1⟩ 0,
      cap .reply 1 ⟨2, 7, 1⟩ 1, .fresh]).set 9 ((K7.caps.tables.getD 9 default).set 0
      (cap .endpoint 2 ⟨3, 7, 1⟩ 0))),
    caps.counts.endpoint := (List.replicate 8 2 ++ [0]),
    ledger.state.records := (K7.ledger.state.records.set 8 (brec (some ⟨⟨2, 1, 1⟩, 7⟩))),
    ledger.lentTo := (K7.ledger.lentTo.set 7 (some 8)),
    endpoints := (K7.endpoints.set 7 ⟨⟨2, 9, 1⟩, none, none, none⟩),
    threads := ((K7.threads.set 7 ⟨⟨1, .delivered, 0, ⟨0, 0⟩, none, none, some 6⟩, ⟨.call,
      ⟨3, 6, 1⟩, [⟨7, 1, 1, 1⟩], 2, 0, none, none, none⟩, .blocked, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩).set 8 ⟨⟨1, .none, 0, ⟨0, 0⟩, none, none, some 7⟩, ⟨.none,
      ⟨3, 6, 1⟩, [⟨8, 1, 0, 1⟩], 1, 0, none, none, none⟩, .ready, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩) }

/-- `F10` after the links 1 to 9 of the chain. -/
def K9 : State :=
  { K8 with
    caps.objects.pools.process := ⟨([.fresh, pslot 4 1] ++ List.replicate 8 (pslot 4 3) ++
      [pslot 4 1]), ⟨1, 10, 0⟩⟩,
    caps.objects.pools.endpoint := ⟨[owned 2, owned 3, owned 4, owned 5, owned 6, owned 7, owned 8,
      owned 9, owned 10], ⟨0, 9, 0⟩⟩,
    caps.tables := ((K8.caps.tables.set 9 [cap .endpoint 2 ⟨3, 7, 1⟩ 0, cap .endpoint 5 ⟨3, 8, 1⟩ 0,
      cap .reply 1 ⟨2, 8, 1⟩ 1, .fresh]).set 10 ((K8.caps.tables.getD 10 default).set 0
      (cap .endpoint 2 ⟨3, 8, 1⟩ 0))),
    caps.counts.endpoint := List.replicate 9 2,
    ledger.state.records := (K8.ledger.state.records.set 9 (brec (some ⟨⟨2, 1, 1⟩, 8⟩))),
    ledger.lentTo := (K8.ledger.lentTo.set 8 (some 9)),
    endpoints := (K8.endpoints.set 8 ⟨⟨2, 10, 1⟩, none, none, none⟩),
    threads := ((K8.threads.set 8 ⟨⟨1, .delivered, 0, ⟨0, 0⟩, none, none, some 7⟩, ⟨.call,
      ⟨3, 7, 1⟩, [⟨8, 1, 1, 1⟩], 2, 0, none, none, none⟩, .blocked, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩).set 9 ⟨⟨1, .none, 0, ⟨0, 0⟩, none, none, some 8⟩, ⟨.none,
      ⟨3, 7, 1⟩, [⟨9, 1, 0, 1⟩], 1, 0, none, none, none⟩, .ready, some
      ⟨.success, 65538, 0, 0, 0, 0⟩⟩) }

/-! ## The decisions -/

/-- The fixture `F` is the literal state `LF`. -/
theorem F_eq : F = LF := by decide +kernel

/-- The fixture `F10` is the literal state `LF10`. -/
theorem F10_eq : F10 = LF10 := by decide +kernel

/-- The two endpoints of `CYCLE` give `LC2`. -/
theorem cycle_ok : run LF [es O B [A], es O A [S]] = .ok LC2 := by decide +kernel

/-- The two endpoints of `NESTED` give `LN2`. -/
theorem nested_ok : run LF [es O A [B], es O D [S]] = .ok LN2 := by decide +kernel

/-- The first link of the chain gives `K1`. -/
theorem chain_ok1 : run LF10 [(link · 1)] = .ok K1 := by decide +kernel
/-- The rest of the first link and the second link give `K2`. -/
theorem chain_ok2 : run K1 [(chainTail · 0), (link · 2)] = .ok K2 := by decide +kernel
/-- The rest of the link 2 and the link 3 give `K3`. -/
theorem chain_ok3 : run K2 [(chainTail · 1), (link · 3)] = .ok K3 := by decide +kernel
/-- The rest of the link 3 and the link 4 give `K4`. -/
theorem chain_ok4 : run K3 [(chainTail · 2), (link · 4)] = .ok K4 := by decide +kernel
/-- The rest of the link 4 and the link 5 give `K5`. -/
theorem chain_ok5 : run K4 [(chainTail · 3), (link · 5)] = .ok K5 := by decide +kernel
/-- The rest of the link 5 and the link 6 give `K6`. -/
theorem chain_ok6 : run K5 [(chainTail · 4), (link · 6)] = .ok K6 := by decide +kernel
/-- The rest of the link 6 and the link 7 give `K7`. -/
theorem chain_ok7 : run K6 [(chainTail · 5), (link · 7)] = .ok K7 := by decide +kernel
/-- The rest of the link 7 and the link 8 give `K8`. -/
theorem chain_ok8 : run K7 [(chainTail · 6), (link · 8)] = .ok K8 := by decide +kernel
/-- The rest of the link 8 and the link 9 give `K9`. -/
theorem chain_ok9 : run K8 [(chainTail · 7), (link · 9)] = .ok K9 := by decide +kernel

/-- The first conjunct of `LendingRejected`: the ninth nested delivery gives
`LoanDepth`. -/
theorem lendingChain : obs F10 [(lendChain · 8), (link · 9), rs 10 (h 0 1) 0 18]
    (fun s => (callBy s 9 (h 1 1) ⟨0, 0⟩ 0 19).map (·.2)) = .error .loanDepth := by
  rw [F10_eq, obs_lendChain]
  show obs LF10 [(link · 1), (chainTail · 0), (link · 2), (chainTail · 1), (link · 3),
    (chainTail · 2), (link · 4), (chainTail · 3), (link · 5), (chainTail · 4), (link · 6),
    (chainTail · 5), (link · 7), (chainTail · 6), (link · 8), (chainTail · 7), (link · 9),
    rs 10 (h 0 1) 0 18] _ = _
  rw [obs_run1 chain_ok1, obs_run2 chain_ok2, obs_run2 chain_ok3, obs_run2 chain_ok4,
    obs_run2 chain_ok5, obs_run2 chain_ok6, obs_run2 chain_ok7, obs_run2 chain_ok8,
    obs_run2 chain_ok9]
  decide +kernel

end Krepi.Proofs.Ipc.StpFixtureLemmas
