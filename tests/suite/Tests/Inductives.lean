import Suite.Mutate
set_option linter.unusedVariables false

namespace Inductives

/-! # Inductive types: the declarations themselves -/

/-! ## Well-formed inductive types, each re-checked from its export -/

inductive Empty0 : Type
inductive Unit0 : Type | u
inductive Color : Type | red | green | blue
inductive NatL : Type | z | s (n : NatL)
inductive ListL (α : Type) : Type | nil | cons (a : α) (l : ListL α)
inductive TreeL (α : Type) : Type | leaf | node (l : TreeL α) (a : α) (r : TreeL α)
inductive VecL (α : Type) : NatL → Type
  | nil : VecL α .z
  | cons {n : NatL} (a : α) (v : VecL α n) : VecL α (.s n)
inductive EqL {α : Sort u} (a : α) : α → Prop | refl : EqL a a
inductive OrL (p q : Prop) : Prop | inl (h : p) | inr (h : q)
inductive AndL (p q : Prop) : Prop | intro (hp : p) (hq : q)
inductive ExistsL {α : Sort u} (p : α → Prop) : Prop | intro (w : α) (h : p w)
inductive SigmaL (α : Type u) (β : α → Type v) : Type (max u v) | mk (a : α) (b : β a)
inductive WL (α : Type) (β : α → Type) : Type | sup (a : α) (f : β a → WL α β)
inductive RoseL : Type | node (children : ListL RoseL)
inductive PolyBox.{u} (α : Sort u) : Sort (max 1 u) | box (a : α)
inductive UnivLift.{u} : Type (u + 1) | mk (T : Type u)
inductive AccL {α : Sort u} (r : α → α → Prop) : α → Prop
  | intro (x : α) (h : ∀ y, r y x → AccL r y) : AccL r x
inductive EvenOdd : Bool → NatL → Prop
  | zero : EvenOdd true .z
  | succ {b n} (h : EvenOdd b n) : EvenOdd (!b) (.s n)
inductive IndexedFam : (n : Nat) → Fin (n + 1) → Type
  | mk (n : Nat) : IndexedFam n 0
inductive Reflexive0 : Type | lim (f : Nat → Reflexive0) | zero
inductive DepFields : Type | mk (n : Nat) (v : Fin (n + 1)) (h : v.val ≤ n)
inductive PropInType : Type | mk (p : Prop) (h : p)
mutual
  inductive EvenM : NatL → Prop | zero : EvenM .z | succ {n} (h : OddM n) : EvenM (.s n)
  inductive OddM : NatL → Prop | succ {n} (h : EvenM n) : OddM (.s n)
end
mutual
  inductive TreeM (α : Type) : Type | node (a : α) (f : ForestM α)
  inductive ForestM (α : Type) : Type | nil | cons (t : TreeM α) (f : ForestM α)
end
inductive NestedArr : Type | node (xs : Array NestedArr)
inductive NestedOpt : Type | mk (o : Option NestedOpt) (xs : List NestedOpt)
inductive NestedProd : Type | mk (p : NestedProd × Nat) | leaf
structure StructL (α : Type) where
  fst : α
  snd : Nat
structure DepStruct where
  n : Nat
  v : Fin (n + 1)
class ClassL (α : Type) where
  op : α → α → α

good_consts #[``Empty0]
good_consts #[``Unit0]
good_consts #[``Color]
good_consts #[``NatL]
good_consts #[``ListL]
good_consts #[``TreeL]
good_consts #[``VecL]
good_consts #[``EqL]
good_consts #[``OrL]
good_consts #[``AndL]
good_consts #[``ExistsL]
good_consts #[``SigmaL]
good_consts #[``WL]
good_consts #[``RoseL]
good_consts #[``PolyBox]
good_consts #[``UnivLift]
good_consts #[``AccL]
good_consts #[``EvenOdd]
good_consts #[``IndexedFam]
good_consts #[``Reflexive0]
good_consts #[``DepFields]
good_consts #[``PropInType]
good_consts #[``EvenM]
good_consts #[``TreeM]
good_consts #[``NestedArr]
good_consts #[``NestedOpt]
good_consts #[``NestedProd]
good_consts #[``StructL]
good_consts #[``DepStruct]
good_consts #[``ClassL]

/-! ## Malformed inductive types, planted without Lean's checks -/

open Lean

/-- A recursor the exporter can print; the tests below fail before it matters. -/
def dummyRec (n : Name) : ConstantInfo := dummyRecInfo n

def ind0 (n : Name) (ctors : List Name) (ty : Expr := .sort 1) (nparams := 0) (nidx := 0) : ConstantInfo :=
  .inductInfo { name := n, levelParams := [], type := ty, numParams := nparams, numIndices := nidx,
                all := [n], ctors := ctors, numNested := 0, isRec := true, isUnsafe := false,
                isReflexive := false }
def ctor0 (n ind : Name) (ty : Expr) (nparams := 0) (nfields : Nat) (cidx := 0) : ConstantInfo :=
  .ctorInfo { name := n, levelParams := [], type := ty, numParams := nparams, induct := ind,
              cidx := cidx, numFields := nfields, isUnsafe := false }

/-- `T` in the domain of a constructor's function argument: not positive. -/
bad_raw_consts
  let n := `IndNeg1
  #[ ctor0 (n ++ `mk) n (arrow (arrow (.const n []) (.const ``Nat [])) (.const n [])) (nfields := 1),
     dummyRec n, ind0 n [n ++ `mk] ]

/-- `T` to the left of an arrow twice over: positive in the logical sense, but not strictly. -/
bad_raw_consts
  let n := `IndNeg2
  #[ ctor0 (n ++ `mk) n (arrow (arrow (arrow (.const n []) (.const ``Nat [])) (.const ``Nat [])) (.const n [])) (nfields := 1),
     dummyRec n, ind0 n [n ++ `mk] ]

def negFam (T : Type) : Type := T → Nat
/-- `T` as an argument of a type function other than an inductive being nested. -/
bad_raw_consts
  let n := `IndNeg3
  #[ ctor0 (n ++ `mk) n (arrow (mkApp (.const `Inductives.negFam []) (.const n [])) (.const n [])) (nfields := 1),
     dummyRec n, ind0 n [n ++ `mk] ]

/-- `T` inside the domain of a nested function type. -/
bad_raw_consts
  let n := `IndNeg4
  #[ ctor0 (n ++ `mk) n (arrow (arrow (.const ``Nat []) (arrow (.const n []) (.const ``Nat []))) (.const n [])) (nfields := 1),
     dummyRec n, ind0 n [n ++ `mk] ]

/-- A constructor that returns a different type. -/
bad_raw_consts
  let n := `IndWrongResult
  #[ ctor0 (n ++ `mk) n (.const ``Nat []) (nfields := 0), dummyRec n, ind0 n [n ++ `mk] ]

/-- A constructor returning the type applied to arguments it does not take. -/
bad_raw_consts
  let n := `IndWrongArgs
  #[ ctor0 (n ++ `mk) n (mkApp (.const n []) (.const ``Nat.zero [])) (nfields := 0), dummyRec n, ind0 n [n ++ `mk] ]

/-- A field in `Type 1` for an inductive in `Type 0`. -/
bad_raw_consts
  let n := `IndUnivTooBig
  #[ ctor0 (n ++ `mk) n (arrow (.sort 1) (.const n [])) (nfields := 1), dummyRec n, ind0 n [n ++ `mk] ]

/-- An inductive whose type is not a sort. -/
bad_raw_consts
  let n := `IndNotSort
  #[ ctor0 (n ++ `mk) n (.const n []) (nfields := 0), dummyRec n, ind0 n [n ++ `mk] (ty := .const ``Nat []) ]

/-- An inductive whose type ends in a non-sort after its binders. -/
bad_raw_consts
  let n := `IndNotSort2
  #[ ctor0 (n ++ `mk) n (mkApp (.const n []) (.const ``Nat.zero [])) (nfields := 0),
     dummyRec n, ind0 n [n ++ `mk] (ty := arrow (.const ``Nat []) (.const ``Nat [])) (nidx := 1) ]

/-- A parameter that the constructor's result changes. -/
bad_raw_consts
  let n := `IndParamChanged
  #[ ctor0 (n ++ `mk) n (.forallE `α (.sort 1) (mkApp (.const n []) (.const ``Nat [])) .default) (nparams := 1) (nfields := 0),
     dummyRec n, ind0 n [n ++ `mk] (ty := arrow (.sort 1) (.sort 1)) (nparams := 1) ]

/-- A constructor that declares more fields than its type has. -/
bad_raw_consts
  let n := `IndFieldCount
  #[ ctor0 (n ++ `mk) n (.const n []) (nfields := 2), dummyRec n, ind0 n [n ++ `mk] ]

/-- A constructor that declares the wrong parameter count. -/
bad_raw_consts
  let n := `IndCtorParams
  #[ ctor0 (n ++ `mk) n (.forallE `α (.sort 1) (mkApp (.const n []) (.bvar 0)) .default) (nparams := 0) (nfields := 1),
     dummyRec n, ind0 n [n ++ `mk] (ty := arrow (.sort 1) (.sort 1)) (nparams := 1) ]

/-- An inductive that lists a constructor that is not there. -/
bad_raw_consts
  let n := `IndMissingCtor
  #[ ctor0 (n ++ `mk) n (.const n []) (nfields := 0), dummyRec n, ind0 n [n ++ `mk, n ++ `other] ]

/-- A constructor whose field type is not a type. -/
bad_raw_consts
  let n := `IndFieldNotType
  #[ ctor0 (n ++ `mk) n (.forallE `x (.const ``Nat.zero []) (.const n []) .default) (nfields := 1),
     dummyRec n, ind0 n [n ++ `mk] ]

/-- A Prop-valued inductive can have fields of any universe. -/
inductive IndPropBigField : Prop | mk (a : Type 1)
good_consts #[``IndPropBigField]

/-! ## Name collisions -/

def dupA : Type := Prop
def dupB : Type := Prop
inductive DupI : Type | mk
/-- Two definitions under one name. -/
bad_consts #[`Inductives.dupA, `Inductives.dupB] renaming #[(`Inductives.dupB, `Inductives.dupA)]
/-- A constructor and a definition under one name. -/
bad_consts #[``DupI, `Inductives.dupA] renaming #[(`Inductives.dupA, `Inductives.DupI.mk)]
/-- A recursor and a definition under one name. -/
bad_consts #[``DupI, `Inductives.dupA] renaming #[(`Inductives.dupA, `Inductives.DupI.rec)]

end Inductives
