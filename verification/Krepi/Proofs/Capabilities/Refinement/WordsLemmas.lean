module

public import Krepi.Statements.Capabilities.Representation
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Capabilities: an entry of the code and its 92 words

The functions of `kernel/src/capabilities/entry.rs`, which read and write an
entry of a table as 92 words, against `EntryRepr`:

- `entryOf`, an entry of the code as one of the specification, and `padded`,
  an entry with its path filled up with none to 16 references: the words hold
  an entry up to its padding, so `EntryVal e E` states that `e` stands for `E`;
- the words of any storage: `wordAt`, `setAt`, `referenceAt`, `putAt`,
  `pathAt` and `putPathAt`, and with them one equation `f_eq` for each
  function, whose right side is a pure definition: `decodeIn`, `encodeIn`,
  `clearedIn`, `standingIn`, `linkIn`, `relinkOf`, `setStateIn`,
  `setMarkIn`. The equations hold for any words, also those that stand
  for no entry;
- the words of an entry of the specification: every link is a block of four
  words between two others (`entryWords_link`), and so is every reference of
  the path (`entryWords_path`), so one lemma reads a block and one writes it;
- for words that stand for an entry, the lemmas `.._repr` and the triples
  `.._spec`, which say what the functions read and write of it.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind)
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (refOf kindOf)
open Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## An entry of the code -/

/-- A state of the code as the state of the specification of the same name. -/
def words_stateOf : capabilities.EntryState → EntryState
  | .Empty => .empty
  | .Usable => .usable
  | .ReservedCopy => .reservedCopy
  | .ReservedMove => .reservedMove
  | .Retired => .retired

/-- A revocation mark of the code as that of the specification of the same
name. -/
def words_markOf : capabilities.RevocationMark → RevocationMark
  | .Clear => .clear
  | .Removing => .removing

/-- An entry of the code as one of the specification, by its fields; its path
is the 16 references that it holds. -/
def entryOf (e : capabilities.Entry) : Entry where
  state := words_stateOf e.state
  generation := word64 e.generation
  epoch := word64 e.epoch
  kind := kindOf e.kind
  rights := byte e.rights
  revocation := words_markOf e.revocation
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

theorem pad16_of_length {l : List EntryRef} (h : l.length = 16) : pad16 l = l := by
  rw [pad16, h]; exact List.append_nil l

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

variable {e : capabilities.Entry} {x : objects.CapabilityEntry} {E : Entry}
  (w : Array U64 92#usize)

namespace EntryVal

variable (h : EntryVal e E)
include h

theorem state : words_stateOf e.state = E.state := congrArg Entry.state h.1
theorem generation : word64 e.generation = E.generation := congrArg Entry.generation h.1
theorem epoch : word64 e.epoch = E.epoch := congrArg Entry.epoch h.1
theorem kind : kindOf e.kind = E.kind := congrArg Entry.kind h.1
theorem rights : byte e.rights = E.rights := congrArg Entry.rights h.1
theorem revocation : words_markOf e.revocation = E.revocation := congrArg Entry.revocation h.1
theorem object : refOf e.object = E.object := congrArg Entry.object h.1
theorem badge : word64 e.badge = E.badge := congrArg Entry.badge h.1
theorem moving : entryRefOf e.moving = E.moving := congrArg Entry.moving h.1
theorem path : e.path.val.map entryRefOf = pad16 E.path := congrArg Entry.path h.1
theorem previous : entryRefOf e.previous = E.previous := congrArg Entry.previous h.1
theorem next : entryRefOf e.next = E.next := congrArg Entry.next h.1
theorem first_child : entryRefOf e.first_child = E.firstChild := congrArg Entry.firstChild h.1
theorem last_child : entryRefOf e.last_child = E.lastChild := congrArg Entry.lastChild h.1

end EntryVal

/-- An entry stands for `E` when each of its fields does. -/
theorem entryVal_of_fields (hs : words_stateOf e.state = E.state)
    (hg : word64 e.generation = E.generation) (he : word64 e.epoch = E.epoch)
    (hk : kindOf e.kind = E.kind) (hr : byte e.rights = E.rights)
    (hm : words_markOf e.revocation = E.revocation) (ho : refOf e.object = E.object)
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

theorem wordOf_of_val (x : U64) : wordOf x.val = x :=
  UScalar.eq_of_val_eq (wordOf_val (u64_lt x))

theorem numberByte_val (n : Nat) : (numberByte n).val = n % 2 ^ 8 := BitVec.toNat_ofNat n 8

private theorem words_u8_lt (x : U8) : x.val < 2 ^ 8 := x.hmax

private theorem words_u16_lt (x : U16) : x.val < 2 ^ 16 := x.hmax

private theorem words_byte_toNat (x : U8) : (byte x).toNat = x.val :=
  (UInt8.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt (words_u8_lt x))

private theorem words_word16_toNat (x : U16) : (word16 x).toNat = x.val :=
  (UInt16.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt (words_u16_lt x))

/-- The word `x` without its low `n` bits, shifted down. -/
private def words_down (x : U64) (n : Nat) : U64 := wordOf (x.val / 2 ^ n)

/-- The word `x` shifted up by `n` bits. -/
private def words_up (x : U64) (n : Nat) : U64 := ⟨BitVec.ofNat _ (x.val * 2 ^ n)⟩

private theorem words_down_val (x : U64) (n : Nat) : (words_down x n).val = x.val / 2 ^ n :=
  wordOf_val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u64_lt x))

private theorem words_up_val {x : U64} {n : Nat} (h : x.val * 2 ^ n < 2 ^ 64) :
    (words_up x n).val = x.val * 2 ^ n := wordOf_val h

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

/-- The `|||` of a number shifted past `k` bits and a number below `2 ^ k`. -/
private theorem words_or {a b : Nat} (k : Nat) (hb : b < 2 ^ k) :
    b ||| a * 2 ^ k = b + 2 ^ k * a := by
  rw [Nat.or_comm, Nat.mul_comm a, ← Nat.two_pow_add_eq_or_of_lt hb, Nat.add_comm]

/-- The word of three bytes, as `encode` puts it together. -/
private theorem words_three (k r m : U8) :
    UScalar.cast .U64 k ||| words_up (UScalar.cast .U64 r) 8 |||
        words_up (UScalar.cast .U64 m) 16 =
      wordOf (k.val + 2 ^ 8 * r.val + 2 ^ 16 * m.val) := by
  have hk := words_u8_lt k
  have hr := words_u8_lt r
  have hm := words_u8_lt m
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or, UScalar.val_or, words_up_val (by rw [U8.cast_U64_val_eq]; omega),
    words_up_val (by rw [U8.cast_U64_val_eq]; omega), U8.cast_U64_val_eq, U8.cast_U64_val_eq,
    U8.cast_U64_val_eq, words_or 8 hk, words_or 16 (by omega), wordOf_val (by omega)]

/-- The word that keeps its low 16 bits and takes a byte above them, as
`set_mark` puts it together. -/
private theorem words_marked (w : U64) (m : U8) :
    (w &&& 65535#u64) ||| words_up (UScalar.cast .U64 m) 16 =
      wordOf (w.val % 2 ^ 16 + 2 ^ 16 * m.val) := by
  have hm := words_u8_lt m
  have hw : w.val % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have he : (w &&& 65535#u64).val = w.val % 2 ^ 16 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod w.val 16
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or, he, words_up_val (by rw [U8.cast_U64_val_eq]; omega), U8.cast_U64_val_eq,
    words_or 16 hw, wordOf_val (by omega)]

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

theorem state_number_eq (s : capabilities.EntryState) :
    capabilities.entry.state_number s = ok (numberByte (stateNumber (words_stateOf s))) := by
  cases s <;> rfl

theorem mark_number_eq (m : capabilities.RevocationMark) :
    capabilities.entry.mark_number m = ok (numberByte (markNumber (words_markOf m))) := by
  cases m <;> rfl

theorem kind_number_eq (k : objects.ObjectKind) :
    capabilities.kind_number k = ok (numberByte (kindNumber (kindOf k))) := by
  cases k <;> rfl

private theorem words_stateNumber_lt (s : EntryState) : stateNumber s < 5 := by
  cases s <;> decide

private theorem words_markNumber_lt (m : RevocationMark) : markNumber m < 2 := by
  cases m <;> decide

private theorem words_kindNumber_lt (k : Kind) : kindNumber k < 8 := by
  cases k <;> decide

private theorem words_mark_back (m : RevocationMark) :
    words_markOf (numberMark (markNumber m)) = m := by cases m <;> rfl

private theorem words_kind_back (k : Kind) : kindOf (numberKind (kindNumber k)) = k := by
  cases k <;> rfl

/-! ## The words of a storage -/

/-- The word `i` of the words of an entry. -/
def wordAt (i : Nat) : U64 := w.val.getD i 0#u64

/-- The words with `v` as the word `i`. -/
def setAt (i : Nat) (v : U64) : Array U64 92#usize :=
  .from (w.val.set i v) (by rw [List.length_set]; exact w.property)

/-- The reference in the four words from `i` on: the low 32 bits of the
first as the process slot, the epoch, the low 16 bits of the third as the slot,
and the generation. -/
def referenceAt (i : Nat) : capabilities.EntryRef :=
  ⟨UScalar.cast .U32 (wordAt w i), wordAt w (i + 1), UScalar.cast .U16 (wordAt w (i + 2)),
    wordAt w (i + 3)⟩

/-- The words with the four of `r` from the word `i` on. -/
def putAt (i : Nat) (r : capabilities.EntryRef) : Array U64 92#usize :=
  setAt (setAt (setAt (setAt w i (UScalar.cast .U64 r.process)) (i + 1) r.epoch) (i + 2)
    (UScalar.cast .U64 r.slot)) (i + 3) r.generation

theorem setAt_val (i : Nat) (v : U64) : (setAt w i v).val = w.val.set i v := Array.from_val _ _

private theorem words_index (i : Usize) :
    w.index_usize i = if i.val < 92 then ok (wordAt w i.val) else fail .arrayOutOfBounds := by
  have hl : w.val.length = 92 := w.property
  rw [Array.index_usize, Array.getElem?_Usize_eq, wordAt, List.getD_eq_getElem?_getD]
  by_cases h : i.val < 92
  · rw [List.getElem?_eq_getElem (by omega), ite_eq_left h]; rfl
  · rw [List.getElem?_eq_none (by omega), ite_eq_right h]

private theorem words_update (i : Usize) (v : U64) :
    w.update i v = if i.val < 92 then ok (setAt w i.val v) else fail .arrayOutOfBounds := by
  have hl : w.val.length = 92 := w.property
  rw [Array.update, Array.getElem?_Usize_eq]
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

theorem put_eq (i : Usize) (r : capabilities.EntryRef)
    (h : i.val + 3 < 92) : capabilities.entry.put w i r = ok (putAt w i.val r) := by
  obtain ⟨a, b, c, ha, hb, hc, va, vb, vc⟩ := words_next h
  have h0 : i.val < 92 := by omega
  have h1 : i.val + 1 < 92 := by omega
  have h2 : i.val + 2 < 92 := by omega
  unfold capabilities.entry.put putAt
  simp only [words_update, ha, hb, hc, va, vb, vc, h0, h1, h2, h, lift, bind_ok, ↓reduceIte]

/-! ## The path of a storage -/

/-- The 16 references of the path, in the words 12 to 75. -/
def pathAt : Array capabilities.EntryRef 16#usize :=
  .from ((List.range 16).map fun k => referenceAt w (12 + 4 * k))
    (by rw [List.length_map, List.length_range]; rfl)

/-- The four words of a reference. -/
def wordsOf (r : capabilities.EntryRef) : List U64 :=
  [UScalar.cast .U64 r.process, r.epoch, UScalar.cast .U64 r.slot, r.generation]

theorem words_length_flatMap {α β : Type} {f : α → List β} (hf : ∀ a, (f a).length = 4)
    (l : List α) : (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; omega

/-- The words with those of the 16 references of `p` as the words 12 to 75. -/
def putPathAt (p : Array capabilities.EntryRef 16#usize) : Array U64 92#usize :=
  .from (w.val.take 12 ++ p.val.flatMap wordsOf ++ w.val.drop 76) (by
    have hw : w.val.length = 92 := w.property
    have hp : p.val.length = 16 := p.property
    rw [List.length_append, List.length_append, words_length_flatMap (fun _ => rfl),
      List.length_take, List.length_drop, hw, hp]
    rfl)

private theorem words_take_set {α : Type} {l : List α} {i : Nat} {x : α} (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, List.take_set, List.getElem?_set_self h,
    List.set_eq_of_length_le (List.length_take_le ..)]
  rfl

/-- Four items written one after the other into a block of four. -/
private theorem words_set_block {α : Type} {a m c : List α} {i : Nat} (ha : a.length = i)
    (hm : m.length = 4) (x y z u : α) :
    ((((a ++ m ++ c).set i x).set (i + 1) y).set (i + 2) z).set (i + 3) u =
      a ++ [x, y, z, u] ++ c := by
  subst ha
  induction a with
  | nil => match m, hm with | [_, _, _, _], _ => rfl
  | cons b a ih => exact congrArg (b :: ·) ih

private theorem words_putAt_val (i : Nat) (r : capabilities.EntryRef) :
    (putAt w i r).val = (((w.val.set i (UScalar.cast .U64 r.process)).set (i + 1) r.epoch).set
      (i + 2) (UScalar.cast .U64 r.slot)).set (i + 3) r.generation := by
  simp only [putAt, setAt_val]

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

private theorem words_max_depth (i : Usize) : i < capabilities.MAX_DEPTH ↔ i.val < 16 := by
  rw [UScalar.lt_equiv]; simp only [words_places]

/-- A loop that counts its index from 0 up to `n` and returns its state keeps
what each round keeps. -/
theorem loop_upto {σ : Type} {body : σ × Usize → Result (ControlFlow (σ × Usize) σ)}
    {n : Nat} {P : Nat → σ → Prop} {s : σ} (h0 : P 0 s)
    (hc : ∀ s i, i.val < n → P i.val s →
      ∃ s' j, body (s, i) = ok (.cont (s', j)) ∧ j.val = i.val + 1 ∧ P (i.val + 1) s')
    (hd : ∀ s i, i.val = n → P n s → body (s, i) = ok (.done s)) :
    loop body (s, 0#usize) ⦃ r => P n r ⦄ := by
  apply loop.spec_decr_nat (measure := fun t : σ × Usize => n - t.2.val)
    (inv := fun t => t.2.val ≤ n ∧ P t.2.val t.1)
  · rintro ⟨s, i⟩ ⟨hi, hP⟩
    simp only at hi hP
    rcases Nat.lt_or_eq_of_le hi with h | h
    · obtain ⟨s', j, hb, hj, hP'⟩ := hc s i h hP
      rw [hb, spec_ok]
      exact ⟨⟨show j.val ≤ n by omega, show P j.val s' from hj ▸ hP'⟩,
        show n - j.val < n - i.val by omega⟩
    · rw [hd s i h (h ▸ hP), spec_ok]; exact h ▸ hP
  · exact ⟨Nat.zero_le _, h0⟩

theorem path_eq : capabilities.entry.path w = ok (pathAt w) := by
  have h : capabilities.entry.path_loop w (Array.repeat 16#usize capabilities.EntryRef.NONE)
      0#usize ⦃ r => r.val.take 16 =
        (List.range 16).map fun k => referenceAt w (12 + 4 * k) ⦄ := by
    unfold capabilities.entry.path_loop
    refine loop_upto (P := fun n (p : Array capabilities.EntryRef 16#usize) =>
      p.val.take n = (List.range n).map fun k => referenceAt w (12 + 4 * k)) rfl
      (fun p i h hp => ?_) (fun p i h _ => ?_)
    · have hl : p.val.length = 16 := p.property
      obtain ⟨a, b, c, ha, hb, hc, vb, vc⟩ := words_path_place h
      obtain ⟨_, hu, rfl⟩ := spec_iff.mp
        (Array.update_spec p i (referenceAt w b.val) (show i.val < p.val.length by omega))
      refine ⟨p.set i (referenceAt w b.val), c,
        (?_ : capabilities.entry.path_loop.body w p i = _), vc, ?_⟩
      · simp only [capabilities.entry.path_loop.body, words_max_depth, h, ha, hb, hc,
          reference_eq w b (by omega), hu, bind_ok, ↓reduceIte]
      · rw [Array.set_val_eq, words_take_set (by omega), hp, vb, List.range_succ, List.map_append]
        rfl
    · show capabilities.entry.path_loop.body w p i = _
      simp only [capabilities.entry.path_loop.body, words_max_depth, h, Nat.lt_irrefl, ↓reduceIte]
  obtain ⟨p, hp, hr⟩ := spec_iff.mp h
  have hl : p.val.length = 16 := p.property
  rw [List.take_of_length_le (Nat.le_of_eq hl)] at hr
  exact hp.trans (congrArg ok (Aeneas.Std.Array.ext _ _ (hr.trans (Array.from_val _ _).symm)))

theorem put_path_eq (p : Array capabilities.EntryRef 16#usize) :
    capabilities.entry.put_path w p = ok (putPathAt w p) := by
  have hl : p.val.length = 16 := p.property
  have hw : w.val.length = 92 := w.property
  have h : capabilities.entry.put_path_loop w p 0#usize ⦃ r => r.val =
      w.val.take 12 ++ (p.val.take 16).flatMap wordsOf ++ w.val.drop (12 + 4 * 16) ⦄ := by
    unfold capabilities.entry.put_path_loop
    refine loop_upto (P := fun n (r : Array U64 92#usize) => r.val =
      w.val.take 12 ++ (p.val.take n).flatMap wordsOf ++ w.val.drop (12 + 4 * n)) ?_
      (fun v i h hv => ?_) (fun v i h _ => ?_)
    · rw [List.take_zero, List.flatMap_nil, List.append_nil]
      exact (List.take_append_drop 12 _).symm
    · obtain ⟨a, b, c, ha, hb, hc, vb, vc⟩ := words_path_place h
      obtain ⟨r, hr, vr⟩ := spec_iff.mp
        (Array.index_usize_spec p i (show i.val < p.val.length by omega))
      refine ⟨putAt v b.val r, c,
        (?_ : capabilities.entry.put_path_loop.body p v i = _), vc, ?_⟩
      · simp only [capabilities.entry.put_path_loop.body, words_max_depth, h, ha, hb, hc, hr,
          put_eq v b r (by omega), bind_ok, ↓reduceIte]
      · have hd := (List.take_append_drop 4 (w.val.drop (12 + 4 * i.val))).symm
        rw [List.drop_drop] at hd
        rw [hd, ← List.append_assoc] at hv
        rw [words_putAt_val, hv, vb, words_set_block, List.take_succ_eq_append_getElem
          (show i.val < p.val.length by omega), List.flatMap_append, List.flatMap_singleton, vr,
          List.append_assoc (w.val.take 12)]
        · rfl
        · rw [List.length_append, words_length_flatMap (fun _ => rfl), List.length_take,
            List.length_take]
          omega
        · rw [List.length_take, List.length_drop]; omega
    · show capabilities.entry.put_path_loop.body p v i = _
      simp only [capabilities.entry.put_path_loop.body, words_max_depth, h, Nat.lt_irrefl,
        ↓reduceIte]
  obtain ⟨r, hp, hr⟩ := spec_iff.mp h
  rw [List.take_of_length_le (l := p.val) (Nat.le_of_eq hl)] at hr
  exact hp.trans (congrArg ok (Aeneas.Std.Array.ext _ _ (hr.trans (Array.from_val _ _).symm)))

/-! ## The functions on any words -/

/-- The first word of a link. -/
def linkPlace : capabilities.entry.EntryLink → Nat
  | .Moving => 8
  | .Previous => 76
  | .Next => 80
  | .FirstChild => 84
  | .LastChild => 88

theorem linkPlace_lt (f : capabilities.entry.EntryLink) : linkPlace f + 3 < 92 := by
  cases f <;> decide

theorem word_of_spec (f : capabilities.entry.EntryLink) :
    capabilities.entry.word_of f ⦃ i => i.val = linkPlace f ⦄ := by
  cases f <;> simp only [capabilities.entry.word_of, spec_ok, words_places, linkPlace]

section Functions

variable (x : objects.CapabilityEntry) (f : capabilities.entry.EntryLink)

/-- The link `f` of the words `x`. -/
def linkIn : capabilities.EntryRef := referenceAt x.words (linkPlace f)

/-- The words `x` with `r` as the link `f`. -/
def relinkOf (r : capabilities.EntryRef) : objects.CapabilityEntry :=
  ⟨putAt x.words (linkPlace f) r⟩

/-- The words `x` with the number of `s` as the word 0. -/
def setStateIn (s : capabilities.EntryState) : objects.CapabilityEntry :=
  ⟨setAt x.words 0 (wordOf (stateNumber (words_stateOf s)))⟩

/-- The words `x` with the number of `m` above the low 16 bits of the word 3,
which stay as they are. -/
def setMarkIn (m : capabilities.RevocationMark) : objects.CapabilityEntry :=
  ⟨setAt x.words 3
    (wordOf ((wordAt x.words 3).val % 2 ^ 16 + 2 ^ 16 * markNumber (words_markOf m)))⟩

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

theorem link_of_eq : capabilities.entry.link_of x f = ok (linkIn x f) := by
  obtain ⟨i, hi, vi⟩ := spec_iff.mp (word_of_spec f)
  have hl := linkPlace_lt f
  rw [capabilities.entry.link_of, hi, bind_ok, reference_eq _ _ (by omega), vi, linkIn]

theorem relink_eq (r : capabilities.EntryRef) :
    capabilities.entry.relink x f r = ok (relinkOf x f r) := by
  obtain ⟨i, hi, vi⟩ := spec_iff.mp (word_of_spec f)
  have hl := linkPlace_lt f
  rw [capabilities.entry.relink, hi, bind_ok, put_eq _ _ _ (by omega), bind_ok, vi, relinkOf]

theorem path_of_eq : capabilities.entry.path_of x = ok (pathAt x.words) := path_eq x.words

theorem epoch_eq : capabilities.entry.epoch x = ok (wordAt x.words 2) := by
  simp only [capabilities.entry.epoch, words_index, words_places, Nat.reduceLT, ↓reduceIte]

theorem set_state_eq (s : capabilities.EntryState) :
    capabilities.entry.set_state x s = ok (setStateIn x s) := by
  have h : UScalar.cast .U64 (numberByte (stateNumber (words_stateOf s))) =
      wordOf (stateNumber (words_stateOf s)) := by cases s <;> rfl
  simp only [capabilities.entry.set_state, state_number_eq, lift, bind_ok, words_update,
    words_places, Nat.reduceLT, ↓reduceIte, h, setStateIn]

theorem set_mark_eq (m : capabilities.RevocationMark) :
    capabilities.entry.set_mark x m = ok (setMarkIn x m) := by
  have h : markNumber (words_markOf m) % 2 ^ 8 = markNumber (words_markOf m) := by
    cases m <;> rfl
  simp only [capabilities.entry.set_mark, words_index, words_places, mark_number_eq, lift,
    bind_ok, words_shifts, words_marked, numberByte_val, h, words_update, Nat.reduceLT,
    ↓reduceIte, setMarkIn]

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

private theorem words_pathOf_pad16 (l : List EntryRef) :
    words_pathOf (pad16 l) = words_pathOf l := by
  simp only [words_pathOf, pad16_getD]

private theorem words_pathOf_eq {l : List EntryRef} (h : l.length = 16) :
    words_pathOf l = l.flatMap referenceWords := by
  conv => rhs; rw [← pad16_of_length h, pad16_eq_range (Nat.le_of_eq h), List.flatMap_map]
  rfl

theorem entryWords_length (E : Entry) : (entryWords E).length = 92 := by
  simp only [words_eq, List.length_append, words_pathOf_length]; rfl

/-- The words of an entry are those of its padding. -/
theorem entryWords_padded (E : Entry) : entryWords (padded E) = entryWords E := by
  rw [words_eq, words_eq E]
  simp only [padded, words_pathOf_pad16, words_head]

/-- The entry `E` with `r` as the link `f`. -/
def relinked : capabilities.entry.EntryLink → EntryRef → Entry → Entry
  | .Moving, r, E => { E with moving := r }
  | .Previous, r, E => { E with previous := r }
  | .Next, r, E => { E with next := r }
  | .FirstChild, r, E => { E with firstChild := r }
  | .LastChild, r, E => { E with lastChild := r }

/-- The link `f` of the entry `E`. -/
def linkField : capabilities.entry.EntryLink → Entry → EntryRef
  | .Moving, E => E.moving
  | .Previous, E => E.previous
  | .Next, E => E.next
  | .FirstChild, E => E.firstChild
  | .LastChild, E => E.lastChild

theorem relinked_linkField (f : capabilities.entry.EntryLink) (E : Entry) :
    relinked f (linkField f E) E = E := by cases f <;> rfl

theorem relinked_path (f : capabilities.entry.EntryLink) (r : EntryRef) (E : Entry) :
    (relinked f r E).path = E.path := by cases f <;> rfl

/-- The four words of a link lie between words that do not depend on it. -/
theorem entryWords_link (f : capabilities.entry.EntryLink) (E : Entry) :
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

/-- The words `w` are those of `E`. -/
private def words_are (w : Array U64 92#usize) (E : Entry) : Prop :=
  w.val.map (·.val) = entryWords E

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
    rw [← UInt16.toNat_inj, words_word16_toNat]
    exact (UScalar.cast_val_eq .U16 _).trans
      ((Nat.mod_eq_of_lt (h2 ▸ r.slot.toNat_lt)).trans h2)
  simp only [entryRefOf, referenceAt, words_cast32 h0, word64_eq_iff.mpr h1, h2',
    word64_eq_iff.mpr h3]

private theorem words_wordsOf (r : capabilities.EntryRef) :
    (wordsOf r).map (·.val) = referenceWords (entryRefOf r) := by
  simp only [wordsOf, List.map_cons, List.map_nil, referenceWords, entryRefOf, word32_toNat,
    word64_toNat, words_word16_toNat, U32.cast_U64_val_eq, U16.cast_U64_val_eq]

/-- A reference written into a block. -/
private theorem words_put_block {w : Array U64 92#usize} {a c : List Nat} {r : EntryRef}
    {i : Nat} (h : w.val.map (·.val) = a ++ referenceWords r ++ c) (ha : a.length = i)
    (r' : capabilities.EntryRef) :
    (putAt w i r').val.map (·.val) = a ++ referenceWords (entryRefOf r') ++ c := by
  rw [words_putAt_val, List.map_set, List.map_set, List.map_set, List.map_set, h,
    words_set_block ha rfl, ← words_wordsOf]
  rfl

private theorem words_relink {w : Array U64 92#usize} (h : words_are w E)
    (f : capabilities.entry.EntryLink) (r : capabilities.EntryRef) :
    words_are (putAt w (linkPlace f) r) (relinked f (entryRefOf r) E) := by
  obtain ⟨a, c, ha, hb⟩ := entryWords_link f E
  have h0 := hb (linkField f E)
  rw [relinked_linkField] at h0
  exact (words_put_block (h.trans h0) ha r).trans (hb _).symm

private theorem words_put_path {w : Array U64 92#usize} (h : words_are w E)
    (p : Array capabilities.EntryRef 16#usize) :
    words_are (putPathAt w p) { E with path := p.val.map entryRefOf } := by
  have hp : (p.val.map entryRefOf).length = 16 := by rw [List.length_map]; exact p.property
  have hm : (words_head E ++ referenceWords E.moving).length = 12 := rfl
  have ht : (w.val.take 12).map (·.val) = words_head E ++ referenceWords E.moving := by
    rw [List.map_take, h, words_eq]
    simp only [List.append_assoc]
    rw [← List.append_assoc, List.take_left' hm]
  have hd : (w.val.drop 76).map (·.val) = referenceWords E.previous ++ (referenceWords E.next ++
      (referenceWords E.firstChild ++ referenceWords E.lastChild)) := by
    rw [List.map_drop, h, words_eq]
    simp only [List.append_assoc]
    rw [← List.append_assoc, ← List.append_assoc, List.drop_left']
    rw [List.length_append, hm, words_pathOf_length]
  rw [words_are, putPathAt, Array.from_val, List.map_append, List.map_append, ht, hd,
    List.map_flatMap, words_eq, words_pathOf_eq hp, List.flatMap_map]
  simp only [words_wordsOf, words_head, List.append_assoc]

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

theorem linkIn_repr (h : EntryRepr x E) (f : capabilities.entry.EntryLink) :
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
  state : words_stateOf s.state = E.state
  generation : word64 s.generation = E.generation
  epoch : word64 s.epoch = E.epoch
  revocation : words_markOf s.revocation = E.revocation

private theorem words_state_repr (h : EntryRepr x E) :
    words_stateOf (numberState ((wordAt x.words 0).val % 2 ^ 8)) = E.state := by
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
  · rw [← UInt8.toNat_inj, words_byte_toNat, decodeIn, numberByte_val, hr]
  · rw [decodeIn, hm, words_mark_back]
  · simp only [decodeIn, refOf, word64_eq_iff.mpr h4, words_cast32 h5, word64_eq_iff.mpr h6]

@[step] theorem link_of_spec (h : EntryRepr x E) (f : capabilities.entry.EntryLink) :
    capabilities.entry.link_of x f ⦃ r => entryRefOf r = linkField f E ⦄ :=
  spec_of_eq (link_of_eq x f) (linkIn_repr h f)

@[step] theorem path_of_spec (h : EntryRepr x E) :
    capabilities.entry.path_of x ⦃ p => p.val.map entryRefOf = pad16 E.path ⦄ :=
  spec_of_eq (path_of_eq x) (pathAt_repr h)

@[step] theorem epoch_spec (h : EntryRepr x E) :
    capabilities.entry.epoch x ⦃ n => word64 n = E.epoch ⦄ :=
  spec_of_eq (epoch_eq x) (epoch_repr h)

@[step] theorem standing_spec (h : EntryRepr x E) :
    capabilities.entry.standing x ⦃ s => StandingVal s E ⦄ :=
  spec_of_eq (standing_eq x) (standingIn_repr h)

@[step] theorem decode_spec (h : EntryRepr x E) :
    capabilities.entry.decode x ⦃ e => EntryVal e E ⦄ :=
  spec_of_eq (decode_eq x) (decodeIn_repr h)

/-- Two entries of the same words differ in the padding of their paths alone. -/
theorem entryRepr_congr {E' : Entry} (h : EntryRepr x E) (h' : EntryRepr x E') :
    padded E = padded E' := (decodeIn_repr h).1.symm.trans (decodeIn_repr h').1

/-- Words that stand for an entry stand for each entry of the same padding. -/
theorem entryRepr_of_padded {E' : Entry} (h : EntryRepr x E) (hp : padded E = padded E')
    (hl : E'.path.length ≤ 16) : EntryRepr x E' :=
  ⟨h.1.trans (by rw [← entryWords_padded, hp, entryWords_padded]), hl⟩

/-! ## Writing an entry -/

theorem relinkOf_repr (h : EntryRepr x E) (f : capabilities.entry.EntryLink)
    (r : capabilities.EntryRef) :
    EntryRepr (relinkOf x f r) (relinked f (entryRefOf r) E) :=
  ⟨words_relink h.1 f r, by rw [relinked_path]; exact h.2⟩

theorem setStateIn_repr (h : EntryRepr x E) (s : capabilities.EntryState) :
    EntryRepr (setStateIn x s) { E with state := words_stateOf s } := by
  have := words_stateNumber_lt (words_stateOf s)
  refine ⟨?_, h.2⟩
  rw [setStateIn, setAt_val, List.map_set, h.1, wordOf_val (by omega)]; rfl

theorem setMarkIn_repr (h : EntryRepr x E) (m : capabilities.RevocationMark) :
    EntryRepr (setMarkIn x m) { E with revocation := words_markOf m } := by
  have hk := words_kindNumber_lt E.kind
  have hr : E.rights.toNat < 2 ^ 8 := E.rights.toNat_lt
  have hm := words_markNumber_lt (words_markOf m)
  refine ⟨?_, h.2⟩
  rw [setMarkIn, setAt_val, List.map_set, h.1, (words_traits h).2.2.2, wordOf_val (by omega)]
  rfl

/-! ## The words of an entry of the code -/

/-- The words of the entry `E`, as words of the code. -/
def wordsFor (E : Entry) : objects.CapabilityEntry :=
  ⟨.from ((entryWords E).map wordOf) (by rw [List.length_map, entryWords_length]; rfl)⟩

/-- Words that hold the numbers of `E` are its words. -/
private theorem words_unique {w : Array U64 92#usize} (h : words_are w E) :
    (⟨w⟩ : objects.CapabilityEntry) = wordsFor E := by
  refine congrArg objects.CapabilityEntry.mk (Aeneas.Std.Array.ext _ _ ?_)
  rw [Array.from_val, ← h, List.map_map]
  exact ((List.map_congr_left fun v _ => wordOf_of_val v).trans (List.map_id _)).symm

theorem entryRepr_wordsFor (h : EntryRepr x E) : x = wordsFor E := words_unique h.1

/-- An entry has one list of words. -/
theorem entryRepr_unique {y : objects.CapabilityEntry} (h : EntryRepr x E)
    (h' : EntryRepr y E) : x = y :=
  (entryRepr_wordsFor h).trans (entryRepr_wordsFor h').symm

/-- Zeroed words are those of the empty entry of generation 0 and epoch 0. -/
private theorem words_zero :
    words_are (Array.repeat 92#usize 0#u64) (.cleared .empty 0 0) := by
  have h4 (l : List Nat) :
      l.flatMap (fun _ => List.replicate 4 0) = List.replicate (4 * l.length) 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, ih, List.replicate_append_replicate, List.length_cons,
        Nat.mul_succ, Nat.add_comm]
  have hp : words_pathOf [] = List.replicate 64 0 :=
    (h4 (List.range 16)).trans (by rw [List.length_range])
  have hh : words_head (.cleared .empty 0 0) = List.replicate 8 0 := rfl
  have hr : referenceWords .none = List.replicate 4 0 := rfl
  rw [words_are, Array.repeat_val, List.map_replicate, words_eq, hh]
  simp only [Entry.cleared, hp, hr, List.replicate_append_replicate, Nat.reduceAdd]
  rfl

/-- The eight words before the links, written one after the other. -/
private theorem words_put_head {w : Array U64 92#usize} {E' : Entry} (h : words_are w E)
    {a b c d e f g i : U64} (h0 : a.val = stateNumber E'.state)
    (h1 : b.val = E'.generation.toNat) (h2 : c.val = E'.epoch.toNat)
    (h3 : d.val =
      kindNumber E'.kind + 2 ^ 8 * E'.rights.toNat + 2 ^ 16 * markNumber E'.revocation)
    (h4 : e.val = E'.object.pool.toNat) (h5 : f.val = E'.object.slot.toNat)
    (h6 : g.val = E'.object.generation.toNat) (h7 : i.val = E'.badge.toNat) :
    words_are (setAt (setAt (setAt (setAt (setAt (setAt (setAt (setAt w 0 a) 1 b) 2 c) 3 d) 4 e)
      5 f) 6 g) 7 i)
      { E' with moving := E.moving, path := E.path, previous := E.previous, next := E.next,
                firstChild := E.firstChild, lastChild := E.lastChild } := by
  simp only [words_are, setAt_val, List.map_set, h0, h1, h2, h3, h4, h5, h6, h7]
  rw [show w.val.map (·.val) = entryWords E from h]
  rfl

private theorem words_encode (e : capabilities.Entry) :
    capabilities.entry.encode e ⦃ x => words_are x.words (entryOf e) ⦄ := by
  have hs := words_stateNumber_lt (words_stateOf e.state)
  have hk := words_kindNumber_lt (kindOf e.kind)
  have hm := words_markNumber_lt (words_markOf e.revocation)
  have hr := words_u8_lt e.rights
  simp only [capabilities.entry.encode, words_update, words_places, words_object, Nat.reduceLT,
    Nat.reduceAdd, ↓reduceIte, bind_ok, lift, state_number_eq, kind_number_eq, mark_number_eq,
    words_shifts, words_three, put_eq, put_path_eq, spec_ok]
  refine words_relink (f := .LastChild) (words_relink (f := .FirstChild) (words_relink
    (f := .Next) (words_relink (f := .Previous) (words_put_path (words_relink (f := .Moving)
      (words_put_head (E' := entryOf e) words_zero ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) _) _) _) _) _) _
  · rw [U8.cast_U64_val_eq, numberByte_val, Nat.mod_eq_of_lt (by omega)]; rfl
  · exact (word64_toNat _).symm
  · exact (word64_toNat _).symm
  · rw [numberByte_val, numberByte_val, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      wordOf_val (by omega)]
    simp only [entryOf, words_byte_toNat]
  · exact (word64_toNat _).symm
  · rw [U32.cast_U64_val_eq]; exact (word32_toNat _).symm
  · exact (word64_toNat _).symm
  · exact (word64_toNat _).symm

/-- The words of an entry of the code. -/
def encodeIn (e : capabilities.Entry) : objects.CapabilityEntry := wordsFor (entryOf e)

theorem encode_eq (e : capabilities.Entry) : capabilities.entry.encode e = ok (encodeIn e) := by
  obtain ⟨x, h, hx⟩ := spec_iff.mp (words_encode e)
  rw [h, encodeIn, ← words_unique hx]

theorem encodeIn_repr (h : EntryVal e E) : EntryRepr (encodeIn e) E := by
  obtain ⟨x, -, hx⟩ := spec_iff.mp (words_encode e)
  rw [encodeIn, ← words_unique hx]
  exact ⟨hx.trans (by rw [h.1, entryWords_padded]), h.2⟩

@[step] theorem encode_spec (h : EntryVal e E) :
    capabilities.entry.encode e ⦃ x => EntryRepr x E ⦄ :=
  spec_of_eq (encode_eq e) (encodeIn_repr h)

/-! ## The cleared and the fresh entry -/

theorem clearedIn_val (s : capabilities.EntryState) (g ep : U64) :
    EntryVal (clearedIn s g ep) (.cleared (words_stateOf s) (word64 g) (word64 ep)) := by
  have hn : entryRefOf capabilities.EntryRef.NONE = .none := by
    unfold capabilities.EntryRef.NONE; rfl
  refine entryVal_of_fields rfl rfl rfl rfl rfl rfl rfl rfl hn ?_ (Nat.zero_le _) hn hn hn hn
  rw [clearedIn, Array.repeat_val, List.map_replicate, hn]
  rfl

private theorem words_fresh :
    encodeIn (clearedIn .Empty 1#u64 0#u64) = wordsFor .fresh :=
  entryRepr_wordsFor (encodeIn_repr (clearedIn_val .Empty 1#u64 0#u64))

/-- The words that `write_fresh` writes stand for the fresh entry. -/
theorem fresh_repr : EntryRepr (wordsFor .fresh) .fresh :=
  words_fresh ▸ encodeIn_repr (clearedIn_val .Empty 1#u64 0#u64)

/-- `write_fresh` writes the words of the fresh entry into every place. -/
@[step] theorem write_fresh_spec (l : Slice objects.CapabilityEntry) :
    capabilities.entry.write_fresh l ⦃ r =>
      r.val = List.replicate l.val.length (wordsFor .fresh) ⦄ := by
  rw [capabilities.entry.write_fresh, cleared_eq, bind_ok, encode_eq, bind_ok, words_fresh]
  generalize wordsFor .fresh = x
  have h : capabilities.entry.write_fresh_loop l x 0#usize ⦃ r => r.val.length = l.val.length ∧
      r.val.take l.val.length = List.replicate l.val.length x ⦄ := by
    unfold capabilities.entry.write_fresh_loop
    refine loop_upto (P := fun n (r : Slice objects.CapabilityEntry) =>
      r.val.length = l.val.length ∧ r.val.take n = List.replicate n x) ⟨rfl, rfl⟩
      (fun m i h ⟨hm, ht⟩ => ?_) (fun m i h ⟨hm, _⟩ => ?_)
    · have hc : i < Slice.len m := by rw [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
      obtain ⟨_, hu, rfl⟩ := spec_iff.mp
        (Slice.update_spec m i x (show i.val < m.val.length by omega))
      obtain ⟨j, hj, vj⟩ := spec_iff.mp (Usize.add_spec (x := i) (y := 1#usize)
        (by have := m.property; scalar_tac))
      refine ⟨m.set i x, j,
        (?_ : capabilities.entry.write_fresh_loop.body x m i = _), vj, ?_, ?_⟩
      · simp only [capabilities.entry.write_fresh_loop.body, hc, hu, hj, bind_ok, ↓reduceIte]
      · rw [Slice.set_val_eq, List.length_set, hm]
      · rw [Slice.set_val_eq, words_take_set (by omega), ht, List.replicate_succ']
    · have hc : ¬i < Slice.len m := by rw [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
      show capabilities.entry.write_fresh_loop.body x m i = _
      simp only [capabilities.entry.write_fresh_loop.body, hc, ↓reduceIte]
  obtain ⟨r, hr, hl, ht⟩ := spec_iff.mp h
  rw [List.take_of_length_le (Nat.le_of_eq hl)] at ht
  exact spec_of_eq hr ht

end Krepi.Proofs.Capabilities.Refinement
