module

public import Krepi.Proofs.Waits.Refinement.CapsValuesLemmas
public import Krepi.Proofs.Waits.Refinement.PlacesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: an entry of a capability table and its 92 words

The functions of `kernel/src/capabilities/entry.rs` that read an entry of a table from its 92
words, against `Caps.EntryRepr`: one equation for each on any words, whose right side is a pure
definition (`referenceAt`, `pathAt`, `standingIn`, `decodeIn`, `clearedIn`); and for words that
stand for an entry the lemmas `.._repr`, which say what the functions read of it.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind)
open Krepi.Statements Krepi.Statements.Waits Krepi.Statements.Waits.Caps
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.CopiesLemmas (fill fill_val loop_each update_eq)

namespace Krepi.Proofs.Waits.Refinement.CapsLemmas

/-! ## An entry of the code -/

/-- An entry has 92 words. Stated first and public, so that the definitions on
words below do not name an auxiliary proof of a private lemma. -/
theorem words_length (w : Array U64 92#usize) : w.val.length = 92 := w.property

/-- An entry of the code as one of the specification, by its fields; its path
is the 16 references that it holds. -/
def entryOf (e : capabilities.Entry) : Entry where
  state := entryStateOf e.state
  generation := word64 e.generation
  epoch := word64 e.epoch
  kind := kindOf e.kind
  rights := byte e.rights
  revocation := markOf e.revocation
  object := refOf e.object
  badge := word64 e.badge
  moving := entryRefOf e.moving
  path := e.path.val.map entryRefOf
  previous := entryRefOf e.previous
  next := entryRefOf e.next
  firstChild := entryRefOf e.first_child
  lastChild := entryRefOf e.last_child

/-- A path filled up with none to 16 references. -/
def pad16 (l : List EntryRef) : List EntryRef := l ++ List.replicate (16 - l.length) .none

/-- An entry with its path filled up with none to 16 references. -/
def padded (E : Entry) : Entry := { E with path := pad16 E.path }

/-- The entry `e` of the code stands for `E`, whose path fits the 16
references that `e` holds. -/
def EntryVal (e : capabilities.Entry) (E : Entry) : Prop :=
  entryOf e = padded E ∧ E.path.length ≤ 16

theorem pad16_length {l : List EntryRef} (h : l.length ≤ 16) : (pad16 l).length = 16 := by
  rw [pad16, List.length_append, List.length_replicate]; omega

/-- A path and its padding hold the same reference at each place. -/
theorem pad16_getD (l : List EntryRef) (k : Nat) : (pad16 l).getD k .none = l.getD k .none := by
  rw [pad16, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge k l.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_eq_none h, List.getElem?_replicate]
    split <;> rfl

theorem pad16_eq_range {l : List EntryRef} (h : l.length ≤ 16) :
    pad16 l = (List.range 16).map fun k => l.getD k .none := by
  apply List.ext_getElem (by rw [pad16_length h, List.length_map, List.length_range])
  intro k h1 _
  rw [List.getElem_map, List.getElem_range, ← pad16_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, Option.getD_some]

variable {e : capabilities.Entry} {x : objects.CapabilityEntry} {E : Entry} (w : Array U64 92#usize)

namespace EntryVal

variable (h : EntryVal e E)
include h

theorem kind : kindOf e.kind = E.kind := congrArg Entry.kind h.1

theorem object : refOf e.object = E.object := congrArg Entry.object h.1
theorem badge : word64 e.badge = E.badge := congrArg Entry.badge h.1

end EntryVal

/-- An entry stands for `E` when each of its fields does. -/
theorem entryVal_of_fields (hs : entryStateOf e.state = E.state)
    (hg : word64 e.generation = E.generation) (he : word64 e.epoch = E.epoch)
    (hk : kindOf e.kind = E.kind) (hr : byte e.rights = E.rights)
    (hm : markOf e.revocation = E.revocation) (ho : refOf e.object = E.object)
    (hb : word64 e.badge = E.badge) (hv : entryRefOf e.moving = E.moving)
    (hp : e.path.val.map entryRefOf = pad16 E.path) (hl : E.path.length ≤ 16)
    (hpr : entryRefOf e.previous = E.previous) (hn : entryRefOf e.next = E.next)
    (hf : entryRefOf e.first_child = E.firstChild)
    (hla : entryRefOf e.last_child = E.lastChild) : EntryVal e E := by
  refine ⟨?_, hl⟩
  simp only [entryOf, padded, hs, hg, he, hk, hr, hm, ho, hb, hv, hp, hpr, hn, hf, hla]

/-! ## Machine words -/

/-- The 64-bit word of a number. -/
def wordOf (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩

/-- The byte of a number. -/
def numberByte (n : Nat) : U8 := ⟨BitVec.ofNat _ n⟩

theorem wordOf_val {n : Nat} (h : n < 2 ^ 64) : (wordOf n).val = n :=
  (BitVec.toNat_ofNat n 64).trans (Nat.mod_eq_of_lt h)

theorem numberByte_val (n : Nat) : (numberByte n).val = n % 2 ^ 8 := BitVec.toNat_ofNat n 8

/-- The word `x` without its low `n` bits, shifted down. -/
private def words_down (x : U64) (n : Nat) : U64 := wordOf (x.val / 2 ^ n)

/-- The word `x` shifted up by `n` bits. -/
private def words_up (x : U64) (n : Nat) : U64 := ⟨BitVec.ofNat _ (x.val * 2 ^ n)⟩

private theorem words_down_val (x : U64) (n : Nat) : (words_down x n).val = x.val / 2 ^ n :=
  wordOf_val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u64_lt x))

private theorem words_shr (x : U64) {y : I32} (n : Nat) (h0 : 0 ≤ y.val) (h1 : y.val < 64)
    (hn : IScalar.toNat y = n) : x >>> y = ok (words_down x n) := by
  obtain ⟨z, hz, hv, -⟩ := spec_iff.mp (U64.ShiftRight_IScalar_spec x y h0 h1)
  rw [hz]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [hv, hn, Nat.shiftRight_eq_div_pow, words_down_val]

private theorem words_shl (x : U64) {y : I32} (n : Nat) (h0 : 0 ≤ y.val) (h1 : y.val < 64)
    (hn : IScalar.toNat y = n) : x <<< y = ok (words_up x n) := by
  obtain ⟨z, hz, hv, -⟩ := spec_iff.mp (U64.ShiftLeft_IScalar_spec x y h0 h1)
  rw [hz]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [hv, hn, Nat.shiftLeft_eq, u64_size]
  exact (BitVec.toNat_ofNat _ 64).symm

private theorem words_shifts (x : U64) :
    x >>> 8#i32 = ok (words_down x 8) ∧ x >>> 16#i32 = ok (words_down x 16) ∧
      x <<< 8#i32 = ok (words_up x 8) ∧ x <<< 16#i32 = ok (words_up x 16) :=
  ⟨words_shr x 8 (by decide) (by decide) (by decide),
    words_shr x 16 (by decide) (by decide) (by decide),
    words_shl x 8 (by decide) (by decide) (by decide),
    words_shl x 16 (by decide) (by decide) (by decide)⟩

private theorem words_cast8 (x : U64) : UScalar.cast .U8 x = numberByte x.val :=
  UScalar.eq_of_val_eq ((UScalar.cast_val_eq .U8 x).trans (numberByte_val _).symm)

/-- A sum of places does not overflow. -/
private theorem words_add {a b : Usize} (h : a.val + b.val < 2 ^ 16) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val :=
  spec_iff.mp (Usize.add_spec (by scalar_tac))

/-! ## The numbers of the enumerations -/

/-- The state of a number: retired for each number that no state has. -/
def numberState : Nat → capabilities.EntryState
  | 0 => .Empty
  | 1 => .Usable
  | 2 => .ReservedCopy
  | 3 => .ReservedMove
  | _ => .Retired

/-- The revocation mark of a number: removing for each number but 0. -/
def numberMark : Nat → capabilities.RevocationMark
  | 0 => .Clear
  | _ => .Removing

/-- The kind of a number: the VM region, which no capability names, for each
number that no kind has. -/
def numberKind : Nat → objects.ObjectKind
  | 0 => .Process
  | 1 => .Thread
  | 2 => .Endpoint
  | 3 => .Reply
  | 4 => .Notification
  | 6 => .DeviceDirectory
  | 7 => .DeviceGrant
  | _ => .VmRegion

theorem state_of_eq (n : U8) : capabilities.entry.state_of n = ok (numberState n.val) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := n
  rcases n with _ | _ | _ | _ | n <;> rfl

theorem mark_of_eq (n : U8) : capabilities.entry.mark_of n = ok (numberMark n.val) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := n
  rcases n with _ | n <;> rfl

theorem kind_of_eq (n : U8) : capabilities.entry.kind_of n = ok (numberKind n.val) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := n
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> rfl

theorem kind_number_eq (k : objects.ObjectKind) :
    capabilities.kind_number k = ok (numberByte (kindNumber (kindOf k))) := by
  cases k <;> rfl

private theorem words_markNumber_lt (m : RevocationMark) : markNumber m < 2 := by
  cases m <;> decide

private theorem words_kindNumber_lt (k : Kind) : kindNumber k < 8 := by
  cases k <;> decide

private theorem words_mark_back (m : RevocationMark) :
    markOf (numberMark (markNumber m)) = m := by cases m <;> rfl

private theorem words_kind_back (k : Kind) : kindOf (numberKind (kindNumber k)) = k := by
  cases k <;> rfl

/-! ## The words of a storage -/

/-- The word `i` of the words of an entry. -/
def wordAt (i : Nat) : U64 := w.val.getD i 0#u64

/-- The reference in the four words from `i` on: the low 32 bits of the
first as the process slot, the epoch, the low 16 bits of the third as the slot,
and the generation. -/
def referenceAt (i : Nat) : capabilities.EntryRef :=
  ⟨UScalar.cast .U32 (wordAt w i), wordAt w (i + 1), UScalar.cast .U16 (wordAt w (i + 2)),
    wordAt w (i + 3)⟩

private theorem words_index (i : Usize) :
    w.index_usize i = if i.val < 92 then ok (wordAt w i.val) else fail .arrayOutOfBounds := by
  have hl : w.val.length = 92 := w.property
  rw [Array.index_usize, Array.getElem?_Usize_eq, wordAt, List.getD_eq_getElem?_getD]
  by_cases h : i.val < 92
  · rw [List.getElem?_eq_getElem (by omega), ite_eq_left h]; rfl
  · rw [List.getElem?_eq_none (by omega), ite_eq_right h]

/-- The places that the code names, as numbers. -/
private theorem words_places : capabilities.entry.STATE.val = 0 ∧
    capabilities.entry.GENERATION.val = 1 ∧ capabilities.entry.EPOCH.val = 2 ∧
    capabilities.entry.TRAITS.val = 3 ∧ capabilities.entry.OBJECT.val = 4 ∧
    capabilities.entry.BADGE.val = 7 ∧ capabilities.entry.MOVING.val = 8 ∧
    capabilities.entry.PATH.val = 12 ∧ capabilities.entry.PREVIOUS.val = 76 ∧
    capabilities.entry.NEXT.val = 80 ∧ capabilities.entry.FIRST_CHILD.val = 84 ∧
    capabilities.entry.LAST_CHILD.val = 88 ∧ capabilities.entry.REFERENCE_WORDS.val = 4 ∧
    capabilities.MAX_DEPTH.val = 16 := by
  unfold capabilities.entry.STATE capabilities.entry.GENERATION capabilities.entry.EPOCH
    capabilities.entry.TRAITS capabilities.entry.OBJECT capabilities.entry.BADGE
    capabilities.entry.MOVING capabilities.entry.PATH capabilities.entry.PREVIOUS
    capabilities.entry.NEXT capabilities.entry.FIRST_CHILD capabilities.entry.LAST_CHILD
    capabilities.entry.REFERENCE_WORDS capabilities.MAX_DEPTH
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem words_object :
    capabilities.entry.OBJECT + 1#usize = ok 5#usize ∧ (5#usize : Usize).val = 5 ∧
      capabilities.entry.OBJECT + 2#usize = ok 6#usize ∧ (6#usize : Usize).val = 6 := by
  have h4 : capabilities.entry.OBJECT.val = 4 := by simp only [words_places]
  have h {a c : Usize} (h : 4 + a.val = c.val) (ha : a.val < 3) :
      capabilities.entry.OBJECT + a = ok c := by
    obtain ⟨b, hb, vb⟩ := words_add (a := capabilities.entry.OBJECT) (b := a) (by omega)
    rw [hb]; exact congrArg ok (UScalar.eq_of_val_eq (by rw [vb, h4, h]))
  exact ⟨h rfl (by decide), rfl, h rfl (by decide), rfl⟩

/-- The three places after `i`. -/
private theorem words_next {i : Usize} (h : i.val + 3 < 92) :
    ∃ a b c, i + 1#usize = ok a ∧ i + 2#usize = ok b ∧ i + 3#usize = ok c ∧
      a.val = i.val + 1 ∧ b.val = i.val + 2 ∧ c.val = i.val + 3 := by
  obtain ⟨a, ha, va⟩ := words_add (a := i) (b := 1#usize) (show i.val + 1 < 2 ^ 16 by omega)
  obtain ⟨b, hb, vb⟩ := words_add (a := i) (b := 2#usize) (show i.val + 2 < 2 ^ 16 by omega)
  obtain ⟨c, hc, vc⟩ := words_add (a := i) (b := 3#usize) (show i.val + 3 < 2 ^ 16 by omega)
  exact ⟨a, b, c, ha, hb, hc, va, vb, vc⟩

theorem reference_eq (i : Usize) (h : i.val + 3 < 92) :
    capabilities.entry.reference w i = ok (referenceAt w i.val) := by
  obtain ⟨a, b, c, ha, hb, hc, va, vb, vc⟩ := words_next h
  have h0 : i.val < 92 := by omega
  have h1 : i.val + 1 < 92 := by omega
  have h2 : i.val + 2 < 92 := by omega
  unfold capabilities.entry.reference referenceAt
  simp only [words_index, ha, hb, hc, va, vb, vc, h0, h1, h2, h, lift, bind_ok, ↓reduceIte]

/-! ## The path of a storage -/

/-- The 16 references of the path, in the words 12 to 75. -/
def pathAt : Array capabilities.EntryRef 16#usize :=
  .from ((List.range 16).map fun k => referenceAt w (12 + 4 * k))
    (by rw [List.length_map, List.length_range]; rfl)

theorem words_length_flatMap {α β : Type} {f : α → List β} (hf : ∀ a, (f a).length = 4)
    (l : List α) : (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; omega

/-- The first word of the reference `i` of the path. -/
private theorem words_path_place {i : Usize} (h : i.val < 16) :
    ∃ a b c, capabilities.entry.REFERENCE_WORDS * i = ok a ∧
      capabilities.entry.PATH + a = ok b ∧ i + 1#usize = ok c ∧
      b.val = 12 + 4 * i.val ∧ c.val = i.val + 1 := by
  obtain ⟨-, -, -, -, -, -, -, hp, -, -, -, -, hr, -⟩ := words_places
  obtain ⟨a, ha, va⟩ := spec_iff.mp
    (Usize.mul_spec (x := capabilities.entry.REFERENCE_WORDS) (y := i)
      (by rw [hr]; scalar_tac))
  rw [hr] at va
  obtain ⟨b, hb, vb⟩ := words_add (a := capabilities.entry.PATH) (b := a) (by omega)
  obtain ⟨c, hc, vc⟩ := words_add (a := i) (b := 1#usize) (show i.val + 1 < 2 ^ 16 by omega)
  exact ⟨a, b, c, ha, hb, hc, by rw [vb, hp, va], vc⟩

theorem reads_max_depth (i : Usize) : i < capabilities.MAX_DEPTH ↔ i.val < 16 := by
  unfold capabilities.MAX_DEPTH
  exact UScalar.lt_equiv i 16#usize

/-- `entry::path` from the position `i` on: the places below `i` keep what the array holds. -/
theorem path_loop_eq (p : Array capabilities.EntryRef 16#usize) (i : Usize) :
    capabilities.entry.path_loop w p i =
      ok (fill p i.val fun k => referenceAt w (12 + 4 * k)) := by
  unfold capabilities.entry.path_loop
  refine (loop_each (n := 16) (by decide) (fun p i => (p, i)) (fun _ => True)
    (fun (p : Array capabilities.EntryRef 16#usize) k =>
      p.set (scalarOf .Usize k) (referenceAt w (12 + 4 * k))) id
    (fun p i _ h => ⟨?_, trivial⟩) (fun p i _ h => ?_) trivial i).1
  · obtain ⟨a, b, c, ha, hb, hc, vb, vc⟩ := words_path_place h
    rw [← eq_scalarOf (x := i) rfl, ← eq_scalarOf vc, ← vb]
    show capabilities.entry.path_loop.body w p i = _
    simp only [capabilities.entry.path_loop.body, reads_max_depth, h, ha, hb, hc,
      reference_eq w b (by omega), update_eq p (show i < 16#usize from h), bind_ok, ↓reduceIte]
  · show capabilities.entry.path_loop.body w p i = _
    simp only [capabilities.entry.path_loop.body, reads_max_depth, Nat.not_lt.mpr h, ↓reduceIte,
      id]

theorem path_eq : capabilities.entry.path w = ok (pathAt w) :=
  (path_loop_eq w _ 0#usize).trans (congrArg ok (Aeneas.Std.Array.ext _ _
    ((fill_val (by decide) _ _).trans (Array.from_val _ _).symm)))

/-! ## The functions on any words -/

/-- The five links of an entry, each a reference in four of its words. -/
inductive EntryLink where
  | Moving
  | Previous
  | Next
  | FirstChild
  | LastChild

/-- The first word of a link. -/
def linkPlace : EntryLink → Nat
  | .Moving => 8
  | .Previous => 76
  | .Next => 80
  | .FirstChild => 84
  | .LastChild => 88

section Functions

variable (x : objects.CapabilityEntry) (f : EntryLink)

/-- The link `f` of the words `x`. -/
def linkIn : capabilities.EntryRef := referenceAt x.words (linkPlace f)

/-- What `standing` reads of the words `x`. -/
def standingIn : capabilities.entry.Standing where
  state := numberState ((wordAt x.words 0).val % 2 ^ 8)
  generation := wordAt x.words 1
  epoch := wordAt x.words 2
  revocation := numberMark ((wordAt x.words 3).val / 2 ^ 16 % 2 ^ 8)

/-- The entry of the words `x`, whatever they hold: the state, the kind and the
mark by the low byte of their numbers. -/
def decodeIn : capabilities.Entry where
  state := numberState ((wordAt x.words 0).val % 2 ^ 8)
  generation := wordAt x.words 1
  epoch := wordAt x.words 2
  kind := numberKind ((wordAt x.words 3).val % 2 ^ 8)
  rights := numberByte ((wordAt x.words 3).val / 2 ^ 8)
  revocation := numberMark ((wordAt x.words 3).val / 2 ^ 16 % 2 ^ 8)
  object := ⟨wordAt x.words 4, UScalar.cast .U32 (wordAt x.words 5), wordAt x.words 6⟩
  badge := wordAt x.words 7
  moving := linkIn x .Moving
  path := pathAt x.words
  previous := linkIn x .Previous
  next := linkIn x .Next
  first_child := linkIn x .FirstChild
  last_child := linkIn x .LastChild

theorem path_of_eq : capabilities.entry.path_of x = ok (pathAt x.words) := path_eq x.words

theorem epoch_eq : capabilities.entry.epoch x = ok (wordAt x.words 2) := by
  simp only [capabilities.entry.epoch, words_index, words_places, Nat.reduceLT, ↓reduceIte]

theorem standing_eq : capabilities.entry.standing x = ok (standingIn x) := by
  simp only [capabilities.entry.standing, words_index, words_places, Nat.reduceLT, ↓reduceIte,
    bind_ok, lift, state_of_eq, mark_of_eq, words_shifts, words_cast8, words_down_val,
    numberByte_val, standingIn]

theorem decode_eq : capabilities.entry.decode x = ok (decodeIn x) := by
  simp only [capabilities.entry.decode, words_index, words_places, words_object, Nat.reduceLT,
    Nat.reduceAdd, ↓reduceIte, bind_ok, lift, state_of_eq, kind_of_eq, mark_of_eq, words_shifts,
    words_cast8, words_down_val, numberByte_val, reference_eq, path_eq, decodeIn, linkIn,
    linkPlace]

end Functions

/-- The entry that keeps only its state, its generation and its epoch. -/
def clearedIn (s : capabilities.EntryState) (g ep : U64) : capabilities.Entry where
  state := s
  generation := g
  epoch := ep
  kind := .Process
  rights := 0#u8
  revocation := .Clear
  object := ⟨0#u64, 0#u32, 0#u64⟩
  badge := 0#u64
  moving := capabilities.EntryRef.NONE
  path := Array.repeat 16#usize capabilities.EntryRef.NONE
  previous := capabilities.EntryRef.NONE
  next := capabilities.EntryRef.NONE
  first_child := capabilities.EntryRef.NONE
  last_child := capabilities.EntryRef.NONE

theorem cleared_eq (s : capabilities.EntryState) (g ep : U64) :
    capabilities.entry.cleared s g ep = ok (clearedIn s g ep) := rfl

/-! ## The words of an entry of the specification -/

/-- The words 0 to 7 of an entry. -/
private def words_head (E : Entry) : List Nat :=
  [stateNumber E.state, E.generation.toNat, E.epoch.toNat,
    kindNumber E.kind + 2 ^ 8 * E.rights.toNat + 2 ^ 16 * markNumber E.revocation,
    E.object.pool.toNat, E.object.slot.toNat, E.object.generation.toNat, E.badge.toNat]

/-- The words 12 to 75 of an entry with the path `l`. -/
private def words_pathOf (l : List EntryRef) : List Nat :=
  (List.range 16).flatMap fun k => referenceWords (l.getD k .none)

private theorem words_eq (E : Entry) : entryWords E =
    words_head E ++ referenceWords E.moving ++ words_pathOf E.path ++
      referenceWords E.previous ++ referenceWords E.next ++
      referenceWords E.firstChild ++ referenceWords E.lastChild := rfl

private theorem words_pathOf_length (l : List EntryRef) : (words_pathOf l).length = 64 := by
  rw [words_pathOf, words_length_flatMap (fun _ => rfl), List.length_range]

/-- The entry `E` with `r` as the link `f`. -/
def relinked : EntryLink → EntryRef → Entry → Entry
  | .Moving, r, E => { E with moving := r }
  | .Previous, r, E => { E with previous := r }
  | .Next, r, E => { E with next := r }
  | .FirstChild, r, E => { E with firstChild := r }
  | .LastChild, r, E => { E with lastChild := r }

/-- The link `f` of the entry `E`. -/
def linkField : EntryLink → Entry → EntryRef
  | .Moving, E => E.moving
  | .Previous, E => E.previous
  | .Next, E => E.next
  | .FirstChild, E => E.firstChild
  | .LastChild, E => E.lastChild

theorem relinked_linkField (f : EntryLink) (E : Entry) :
    relinked f (linkField f E) E = E := by cases f <;> rfl

/-- The four words of a link lie between words that do not depend on it. -/
theorem entryWords_link (f : EntryLink) (E : Entry) :
    ∃ a c, a.length = linkPlace f ∧
      ∀ r, entryWords (relinked f r E) = a ++ referenceWords r ++ c := by
  have hp := words_pathOf_length E.path
  have hr (r : EntryRef) : (referenceWords r).length = 4 := rfl
  have hh : (words_head E).length = 8 := rfl
  cases f
  · exact ⟨words_head E, words_pathOf E.path ++ (referenceWords E.previous ++
      (referenceWords E.next ++ (referenceWords E.firstChild ++ referenceWords E.lastChild))),
      rfl, fun r => by simp only [words_eq, relinked, words_head, List.append_assoc]⟩
  · exact ⟨words_head E ++ (referenceWords E.moving ++ words_pathOf E.path),
      referenceWords E.next ++ (referenceWords E.firstChild ++ referenceWords E.lastChild),
      by simp only [List.length_append, hp, hr, hh, linkPlace],
      fun r => by simp only [words_eq, relinked, words_head, List.append_assoc]⟩
  · exact ⟨words_head E ++ (referenceWords E.moving ++ (words_pathOf E.path ++
      referenceWords E.previous)), referenceWords E.firstChild ++ referenceWords E.lastChild,
      by simp only [List.length_append, hp, hr, hh, linkPlace],
      fun r => by simp only [words_eq, relinked, words_head, List.append_assoc]⟩
  · exact ⟨words_head E ++ (referenceWords E.moving ++ (words_pathOf E.path ++
      (referenceWords E.previous ++ referenceWords E.next))), referenceWords E.lastChild,
      by simp only [List.length_append, hp, hr, hh, linkPlace],
      fun r => by simp only [words_eq, relinked, words_head, List.append_assoc]⟩
  · exact ⟨words_head E ++ (referenceWords E.moving ++ (words_pathOf E.path ++
      (referenceWords E.previous ++ (referenceWords E.next ++ referenceWords E.firstChild)))),
      [], by simp only [List.length_append, hp, hr, hh, linkPlace],
      fun r => by simp only [words_eq, relinked, words_head, List.append_assoc, List.append_nil]⟩

/-- The four words of the reference `k` of the path. -/
theorem entryWords_path (E : Entry) {k : Nat} (hk : k < 16) :
    ∃ a c, a.length = 12 + 4 * k ∧
      entryWords E = a ++ referenceWords (E.path.getD k .none) ++ c := by
  have hl : k < (List.range 16).length := by rw [List.length_range]; exact hk
  have hs : words_pathOf E.path =
      ((List.range 16).take k).flatMap (fun k => referenceWords (E.path.getD k .none)) ++
        (referenceWords (E.path.getD k .none) ++
          ((List.range 16).drop (k + 1)).flatMap
            fun k => referenceWords (E.path.getD k .none)) := by
    rw [words_pathOf]
    conv => lhs; rw [← List.take_append_drop k (List.range 16), List.drop_eq_getElem_cons hl,
      List.flatMap_append, List.flatMap_cons, List.getElem_range]
  refine ⟨words_head E ++ (referenceWords E.moving ++ ((List.range 16).take k).flatMap
      fun k => referenceWords (E.path.getD k .none)),
    ((List.range 16).drop (k + 1)).flatMap (fun k => referenceWords (E.path.getD k .none)) ++
      (referenceWords E.previous ++ (referenceWords E.next ++
        (referenceWords E.firstChild ++ referenceWords E.lastChild))), ?_, ?_⟩
  · rw [List.length_append, List.length_append, words_length_flatMap (fun _ => rfl),
      List.length_take, List.length_range, Nat.min_eq_left (Nat.le_of_lt hk)]
    exact (Nat.add_assoc 8 4 (4 * k)).symm
  · rw [words_eq, hs]; simp only [List.append_assoc]

/-! ## Words that stand for an entry -/

private theorem words_wordAt_val (i : Nat) :
    (wordAt w i).val = (w.val.map (·.val)).getD i 0 := by
  rw [wordAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w.val[i]? <;> rfl

/-- A word of a block. -/
private theorem words_wordAt_block {w : Array U64 92#usize} {a m c : List Nat} {i j : Nat}
    (h : w.val.map (·.val) = a ++ m ++ c) (ha : a.length = i) (hj : j < m.length) :
    (wordAt w (i + j)).val = m.getD j 0 := by
  rw [words_wordAt_val, h, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
    List.getElem?_append_left hj, List.getD_eq_getElem?_getD]

private theorem words_cast32 {x : U64} {n : UInt32} (h : x.val = n.toNat) :
    word32 (UScalar.cast .U32 x) = n :=
  word32_eq_iff.mpr ((UScalar.cast_val_eq .U32 x).trans
    ((Nat.mod_eq_of_lt (h ▸ n.toNat_lt)).trans h))

/-- The reference of a block. -/
private theorem words_reference_block {w : Array U64 92#usize} {a c : List Nat} {r : EntryRef}
    {i : Nat} (h : w.val.map (·.val) = a ++ referenceWords r ++ c) (ha : a.length = i) :
    entryRefOf (referenceAt w i) = r := by
  have hr' {j : Nat} (hj : j < 4) : j < (referenceWords r).length := hj
  have h0 : (wordAt w i).val = r.process.toNat :=
    words_wordAt_block (j := 0) h ha (hr' (by decide))
  have h1 : (wordAt w (i + 1)).val = r.epoch.toNat := words_wordAt_block h ha (hr' (by decide))
  have h2 : (wordAt w (i + 2)).val = r.slot.toNat := words_wordAt_block h ha (hr' (by decide))
  have h3 : (wordAt w (i + 3)).val = r.generation.toNat :=
    words_wordAt_block h ha (hr' (by decide))
  have h2' : word16 (UScalar.cast .U16 (wordAt w (i + 2))) = r.slot := by
    rw [← UInt16.toNat_inj, word16_toNat]
    exact (UScalar.cast_val_eq .U16 _).trans
      ((Nat.mod_eq_of_lt (h2 ▸ r.slot.toNat_lt)).trans h2)
  simp only [entryRefOf, referenceAt, words_cast32 h0, word64_eq_iff.mpr h1, h2',
    word64_eq_iff.mpr h3]

/-! ## Reading an entry -/

/-- The words 0 to 7 of an entry. -/
private theorem words_read (h : EntryRepr x E) :
    (wordAt x.words 0).val = stateNumber E.state ∧
    (wordAt x.words 1).val = E.generation.toNat ∧ (wordAt x.words 2).val = E.epoch.toNat ∧
    (wordAt x.words 3).val =
      kindNumber E.kind + 2 ^ 8 * E.rights.toNat + 2 ^ 16 * markNumber E.revocation ∧
    (wordAt x.words 4).val = E.object.pool.toNat ∧
    (wordAt x.words 5).val = E.object.slot.toNat ∧
    (wordAt x.words 6).val = E.object.generation.toNat ∧
    (wordAt x.words 7).val = E.badge.toNat := by
  have hw (i : Nat) := (words_wordAt_val x.words i).trans (congrArg (List.getD · i 0) h.1)
  exact ⟨hw 0, hw 1, hw 2, hw 3, hw 4, hw 5, hw 6, hw 7⟩

/-- The kind, the rights and the mark that the word 3 holds. -/
private theorem words_traits (h : EntryRepr x E) :
    (wordAt x.words 3).val % 2 ^ 8 = kindNumber E.kind ∧
    (wordAt x.words 3).val / 2 ^ 8 % 2 ^ 8 = E.rights.toNat ∧
    (wordAt x.words 3).val / 2 ^ 16 % 2 ^ 8 = markNumber E.revocation ∧
    (wordAt x.words 3).val % 2 ^ 16 = kindNumber E.kind + 2 ^ 8 * E.rights.toNat := by
  obtain ⟨-, -, -, h3, -⟩ := words_read h
  have hk := words_kindNumber_lt E.kind
  have hr : E.rights.toNat < 2 ^ 8 := E.rights.toNat_lt
  have hm := words_markNumber_lt E.revocation
  rw [h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem linkIn_repr (h : EntryRepr x E) (f : EntryLink) :
    entryRefOf (linkIn x f) = linkField f E := by
  obtain ⟨a, c, ha, hb⟩ := entryWords_link f E
  have h0 := hb (linkField f E)
  rw [relinked_linkField] at h0
  exact words_reference_block (h.1.trans h0) ha

theorem pathAt_repr (h : EntryRepr x E) :
    (pathAt x.words).val.map entryRefOf = pad16 E.path := by
  rw [pathAt, Array.from_val, List.map_map, pad16_eq_range h.2]
  refine List.map_congr_left fun k hk => ?_
  obtain ⟨a, c, ha, hb⟩ := entryWords_path E (List.mem_range.mp hk)
  exact words_reference_block (h.1.trans hb) ha

theorem epoch_repr (h : EntryRepr x E) : word64 (wordAt x.words 2) = E.epoch :=
  word64_eq_iff.mpr (words_read h).2.2.1

/-- What `standing` gives is the state, the generations and the mark of `E`. -/
structure StandingVal (s : capabilities.entry.Standing) (E : Entry) : Prop where
  state : entryStateOf s.state = E.state
  generation : word64 s.generation = E.generation
  epoch : word64 s.epoch = E.epoch
  revocation : markOf s.revocation = E.revocation

private theorem words_state_repr (h : EntryRepr x E) :
    entryStateOf (numberState ((wordAt x.words 0).val % 2 ^ 8)) = E.state := by
  rw [(words_read h).1]; cases E.state <;> rfl

theorem standingIn_repr (h : EntryRepr x E) : StandingVal (standingIn x) E where
  state := words_state_repr h
  generation := word64_eq_iff.mpr (words_read h).2.1
  epoch := epoch_repr h
  revocation := by rw [standingIn, (words_traits h).2.2.1, words_mark_back]

theorem decodeIn_repr (h : EntryRepr x E) : EntryVal (decodeIn x) E := by
  obtain ⟨-, h1, h2, -, h4, h5, h6, h7⟩ := words_read h
  obtain ⟨hk, hr, hm, -⟩ := words_traits h
  refine entryVal_of_fields (words_state_repr h) (word64_eq_iff.mpr h1) (word64_eq_iff.mpr h2)
    ?_ ?_ ?_ ?_ (word64_eq_iff.mpr h7) (linkIn_repr h _) (pathAt_repr h) h.2 (linkIn_repr h _)
    (linkIn_repr h _) (linkIn_repr h _) (linkIn_repr h _)
  · rw [decodeIn, hk, words_kind_back]
  · rw [← UInt8.toNat_inj, byte_toNat, decodeIn, numberByte_val, hr]
  · rw [decodeIn, hm, words_mark_back]
  · simp only [decodeIn, refOf, word64_eq_iff.mpr h4, words_cast32 h5, word64_eq_iff.mpr h6]

/-! ## The cleared entry -/

theorem clearedIn_val (s : capabilities.EntryState) (g ep : U64) :
    EntryVal (clearedIn s g ep) (.cleared (entryStateOf s) (word64 g) (word64 ep)) := by
  have hn : entryRefOf capabilities.EntryRef.NONE = .none := by
    unfold capabilities.EntryRef.NONE; rfl
  refine entryVal_of_fields rfl rfl rfl rfl rfl rfl rfl rfl hn ?_ (Nat.zero_le _) hn hn hn hn
  rw [clearedIn, Array.repeat_val, List.map_replicate, hn]
  rfl

end Krepi.Proofs.Waits.Refinement.CapsLemmas
