module

public import KrepiGen.Q.Funs
public import Krepi.Statements.Basic

@[expose] public section

open KrepiGen.Q

namespace Krepi.Statements.Q

def levelOf : charge.Kind → Nat
  | .Ordinary => 0
  | .Control n => n

def three : Fin 5 := ⟨3, by decide⟩

structure Stands (r : charge.Record) (a l : Nat) : Prop where
  amount : a = r.amount
  level : l = levelOf r.kind

def Agrees (r : Except charge.Kind charge.Record) (a l : Nat) : Prop :=
  match r with
  | .ok s => Stands s a l
  | .error k => levelOf k = 0 ∧ a = three.val

/-- A faithful premise. -/
def Adds (readings : charge.Record → Nat) : Prop :=
  ∀ (r : charge.Record) (n a l : Nat), Stands r a l →
    Agrees (charge.add r n) (readings r) l

/-- Another law, with the amount and the level exchanged. -/
def Wrong (readings : charge.Record → Nat) : Prop :=
  ∀ (r : charge.Record) (n a l : Nat), Stands r a l →
    Agrees (charge.add r n) l (readings r)

/-- The text of each premise below is that of its statement. -/
def implicit {indices : Nat → Nat} : Prop := ∀ n, n = indices n
def typed (indices : Nat → id Nat) : Prop := ∀ n, n = indices n

section
open Krepi.Statements.High
def opened : Prop := ∀ n, n = bound
end
section
variable (limit : Nat)
def varied : Prop := ∀ n, n = limit
end
section
local macro_rules | `($a + $b) => `(Nat.mul $a $b)
def expanded : Prop := ∀ n : Nat, n + n = n
end
section
local infixl:65 (priority := high) " + " => Nat.mul
def notated : Prop := ∀ n : Nat, n + n = n
end
section
local instance : Scale Nat := ⟨Nat.succ⟩
def scaled : Prop := ∀ n : Nat, Scale.scale n = n
end
section
local instance other : Scale Nat := ⟨Nat.succ⟩
def named : Prop := ∀ n : Nat, Scale.scale n = n
end

def counts (i : Nat) : Nat := i + 1
def joined : Prop := ∀ n, n ≼ocounts n

end Krepi.Statements.Q
