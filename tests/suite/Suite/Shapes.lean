import Suite.Gen
set_option linter.unusedVariables false

/-!
# A range of inductive shapes

The families in `Tests/RecRules.lean` and `Tests/Forged.lean` apply every alteration they know to
every one of these.
-/

namespace Sh

inductive Empty' : Type
inductive Unit' : Type | u
inductive Enum : Type | a | b | c
inductive N : Type | z | s (n : N)
inductive L (α : Type u) : Type u | nil | cons (a : α) (l : L α)
inductive Vec (α : Type) : N → Type
  | nil : Vec α .z
  | cons {n : N} (a : α) (v : Vec α n) : Vec α (.s n)
mutual
  inductive Tree (α : Type) : Type | node (a : α) (f : Forest α)
  inductive Forest (α : Type) : Type | nil | cons (t : Tree α) (f : Forest α)
end
/-- nested -/
inductive Rose : Type | node (cs : L Rose)
/-- reflexive -/
inductive W (α : Type) (β : α → Type) : Type | sup (a : α) (f : β a → W α β)
/-- a proposition that eliminates only into `Prop` -/
inductive PTwo : Prop | a | b
/-- K-like -/
inductive PEq {α : Sort u} (a : α) : α → Prop | refl : PEq a a
/-- a proposition that eliminates into every sort, without K -/
inductive PAnd (p q : Prop) : Prop | intro (hp : p) (hq : q)
inductive PEx {α : Sort u} (p : α → Prop) : Prop | intro (w : α) (h : p w)
inductive PAcc {α : Sort u} (r : α → α → Prop) : α → Prop
  | intro (x : α) (h : ∀ y, r y x → PAcc r y) : PAcc r x
structure Str where
  x : N
  y : Enum
inductive PFalse : Prop
inductive PTrue : Prop | intro
/-- a nested proposition -/
inductive PNest : Prop | n1 | n2 (h : PAnd PNest PNest)
inductive Poly.{u} (α : Sort u) : Sort (max 1 u) | box (a : α)

def all : List Lean.Name := [``Empty', ``Unit', ``Enum, ``N, ``L, ``Vec, ``Tree, ``Rose, ``W, ``PTwo,
  ``PEq, ``PAnd, ``PEx, ``PAcc, ``Str, ``PFalse, ``PTrue, ``PNest, ``Poly]

def tag (n : Lean.Name) : String := (n.toString.replace "Sh." "").replace "." "_" |>.replace "'" ""

end Sh
