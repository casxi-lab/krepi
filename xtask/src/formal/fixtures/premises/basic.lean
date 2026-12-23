module

@[expose] public section

namespace Krepi.Statements

class Scale (α : Type) where
  scale : α → α
instance shared : Scale Nat := ⟨id⟩
def limit : Nat := 7
def Low.bound : Nat := 1
def High.bound : Nat := 2
notation:50 a:51 " ≼o" b:51 => Nat.le a b

end Krepi.Statements
