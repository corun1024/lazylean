import Suite.Mutate
set_option linter.unusedVariables false

namespace Reduction

/-! # Reduction rules: ι, projections, η for structures, unit types, proof irrelevance, K, quotients -/

inductive Color : Type | red | green | blue
inductive NatL : Type | z | s (n : NatL)
inductive ListL (α : Type) : Type | nil | cons (a : α) (l : ListL α)

def colorNum : Color → Nat := fun c => Color.rec 1 2 3 c
def natLToNat : NatL → Nat := fun n => NatL.rec 0 (fun _ ih => ih + 1) n
def lenL {α : Type} : ListL α → Nat := fun l => ListL.rec 0 (fun _ _ ih => ih + 1) l

/-! ## ι-reduction -/

claim_ok iota_color_red : colorNum .red = 1
claim_ok iota_color_green : colorNum .green = 2
claim_ok iota_color_blue : colorNum .blue = 3
claim_bad iota_color_wrong : colorNum .red = 2
claim_bad iota_color_wrong2 : colorNum .blue = 1
claim_ok iota_nat_zero : natLToNat .z = 0
claim_ok iota_nat_three : natLToNat (.s (.s (.s .z))) = 3
claim_bad iota_nat_off_by_one : natLToNat (.s (.s .z)) = 3
claim_ok iota_list_len : lenL (.cons 1 (.cons 2 (.cons 3 .nil))) = 3
claim_bad iota_list_len_wrong : lenL (.cons 1 (.cons 2 .nil)) = 3
claim_ok iota_bool_true : (Bool.rec (motive := fun _ => Nat) 0 1 true) = 1
claim_bad iota_bool_swapped : (Bool.rec (motive := fun _ => Nat) 0 1 true) = 0
claim_ok iota_nat_rec_lit : (Nat.rec (motive := fun _ => Nat) 10 (fun _ ih => ih + 2) 5) = 20
claim_bad iota_nat_rec_lit_wrong : (Nat.rec (motive := fun _ => Nat) 10 (fun _ ih => ih + 2) 5) = 21
/-- ι on a literal major premise: `Nat.rec` must see `3` as `succ 2`. -/
claim_ok iota_lit_major : (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) 3) = false
claim_bad iota_lit_major_wrong : (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) 3) = true
claim_ok iota_lit_zero : (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) 0) = true
/-- ι is stuck on a variable. -/
bad_thm iota_stuck_var : ∀ c : Color, colorNum c = 1 := unchecked (fun (c : Color) => Eq.refl (colorNum c))
/-- ι through a `casesOn`. -/
claim_ok iota_cases_on : (Color.casesOn (motive := fun _ => Nat) Color.green 7 8 9) = 8
claim_bad iota_cases_on_wrong : (Color.casesOn (motive := fun _ => Nat) Color.green 7 8 9) = 9
/-- ι after reducing the major premise with δ. -/
def greenD : Color := .green
claim_ok iota_delta_major : colorNum greenD = 2
claim_bad iota_delta_major_wrong : colorNum greenD = 3
/-- Structural recursion compiled through `brecOn`. -/
def fibL : Nat → Nat
  | 0 => 0 | 1 => 1 | n + 2 => fibL n + fibL (n + 1)
claim_ok iota_fib10 : fibL 10 = 55
claim_bad iota_fib10_wrong : fibL 10 = 56
claim_ok iota_fib18 : fibL 18 = 2584
claim_bad iota_fib18_wrong : fibL 18 = 2585

/-! ## Projections -/

structure Pt where
  x : Nat
  y : Nat
def p0 : Pt := ⟨3, 4⟩
claim_ok proj_x : p0.x = 3
claim_ok proj_y : p0.y = 4
claim_bad proj_x_wrong : p0.x = 4
claim_bad proj_swapped : p0.y = 3
claim_ok proj_raw : (Pt.mk 5 6).2 = 6
claim_bad proj_raw_wrong : (Pt.mk 5 6).2 = 5
/-- A projection whose structure reduces by δ and β. -/
claim_ok proj_after_beta : ((fun (n : Nat) => Pt.mk n (n + 1)) 9).y = 10
claim_bad proj_after_beta_wrong : ((fun (n : Nat) => Pt.mk n (n + 1)) 9).y = 9

open Lean in
/-- A projection out of a non-structure. -/
bad_decl .defnDecl {
  name := `proj_non_structure, levelParams := [], type := .const ``Nat []
  value := .proj ``Nat 0 (.lit (.natVal 3)), hints := .opaque, safety := .safe }
open Lean in
/-- A projection index past the fields. -/
bad_decl .defnDecl {
  name := `proj_out_of_range, levelParams := [], type := .const ``Nat []
  value := .proj ``Reduction.Pt 2 (.const ``Reduction.p0 []), hints := .opaque, safety := .safe }
open Lean in
/-- A projection naming the wrong structure. -/
bad_decl .defnDecl {
  name := `proj_wrong_struct, levelParams := [], type := .const ``Nat []
  value := .proj ``Prod 0 (.const ``Reduction.p0 []), hints := .opaque, safety := .safe }
open Lean in
/-- A projection of data out of a proof: `Exists` is not a structure, but `PSigma`-like
propositional structures cannot yield their data either. -/
structure PropBox (α : Type) : Prop where
  intro :: (h : Nonempty α)
bad_decl .defnDecl {
  name := `proj_data_from_prop, levelParams := [], type := .sort 0
  value := .proj ``Reduction.PropBox 0 (.const ``Reduction.pb0 []), hints := .opaque, safety := .safe }
theorem pb0 : PropBox Nat := ⟨⟨0⟩⟩
open Lean in
/-- A projection of a proof out of a propositional structure is fine. -/
good_decl .thmDecl {
  name := `proj_proof_from_prop, levelParams := []
  type := mkApp (.const ``Nonempty [1]) (.const ``Nat [])
  value := .proj ``Reduction.PropBox 0 (.const ``Reduction.pb0 []) }

/-! ## η for structures, and unit-like types -/

good_thm eta_struct : ∀ p : Pt, Pt.mk p.x p.y = p := fun _ => rfl
good_thm eta_struct_rev : ∀ p : Pt, p = Pt.mk p.x p.y := fun _ => rfl
good_thm eta_prod : ∀ p : Nat × Bool, (p.1, p.2) = p := fun _ => rfl
bad_thm eta_struct_swapped : ∀ p : Pt, Pt.mk p.y p.x = p := unchecked (fun (p : Pt) => Eq.refl p)
bad_thm eta_struct_const : ∀ p : Pt, Pt.mk 0 p.y = p := unchecked (fun (p : Pt) => Eq.refl p)
structure UnitS : Type
good_thm eta_unit : ∀ a b : UnitS, a = b := fun _ _ => rfl
good_thm eta_punit : ∀ a b : PUnit.{1}, a = b := fun _ _ => rfl
/-- `Bool` has two constructors: not unit-like. -/
bad_thm eta_bool_not_unit : ∀ a b : Bool, a = b := unchecked (fun (a b : Bool) => Eq.refl a)
/-- `Nat` is not unit-like. -/
bad_thm eta_nat_not_unit : ∀ a b : Nat, a = b := unchecked (fun (a b : Nat) => Eq.refl a)
inductive UnitI : Type | mk
/-- A one-constructor inductive without fields is unit-like even when declared with `inductive`. -/
good_thm eta_unit_ind : ∀ a b : UnitI, a = b := fun _ _ => rfl
inductive IdxUnit : Bool → Type | mk : IdxUnit true
/-- An indexed family is not unit-like. -/
bad_thm eta_indexed_not_unit : ∀ a b : IdxUnit true, a = b := unchecked (fun (a b : IdxUnit true) => Eq.refl a)
structure OneField where
  n : Nat
/-- A structure with a data field is not unit-like. -/
bad_thm eta_onefield_not_unit : ∀ a b : OneField, a = b := unchecked (fun (a b : OneField) => Eq.refl a)
structure PropField where
  h : True
/-- A structure whose only field is a proof is unit-like up to proof irrelevance. -/
good_thm eta_propfield : ∀ a b : PropField, a = b := fun _ _ => rfl

/-! ## Proof irrelevance -/

good_thm pi_true : ∀ h₁ h₂ : True, h₁ = h₂ := fun _ _ => rfl
good_thm pi_any : ∀ (p : Prop) (h₁ h₂ : p), h₁ = h₂ := fun _ _ _ => rfl
good_thm pi_or : ∀ (h₁ h₂ : 1 = 1 ∨ 2 = 3), h₁ = h₂ := fun _ _ => rfl
/-- Proof irrelevance is for proofs, not for data. -/
bad_thm pi_type_not_irrelevant : ∀ (α : Type) (a b : α), a = b := unchecked (fun (α : Type) (a b : α) => Eq.refl a)
bad_thm pi_bool : ∀ (a b : Bool), a = b := unchecked (fun (a b : Bool) => Eq.refl a)
/-- `Prop` itself is not a proposition. -/
bad_thm pi_prop_not_irrelevant : ∀ (p q : Prop), p = q := unchecked (fun (p q : Prop) => Eq.refl p)

/-! ## K-like reduction (`Eq`) -/

/-- `Eq.rec` reduces on any proof of `a = a`, not only on `rfl`. -/
good_thm k_eq_rec : ∀ (h : (2 : Nat) = 2), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7 := fun _ => rfl
good_thm k_eq_rec_var : ∀ (n : Nat) (h : n = n), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7 := fun _ _ => rfl
/-- K needs the indices to agree: `h : a = b` is stuck. -/
bad_thm k_eq_rec_different : ∀ (a b : Nat) (h : a = b), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7 :=
  unchecked (fun (a b : Nat) (h : a = b) => Eq.refl (7 : Nat))
inductive PropTwo : Prop | a | b
/-- K is not for propositions with several constructors. -/
bad_thm k_not_for_two : ∀ (h : PropTwo), (PropTwo.rec (motive := fun _ => Nat) 1 2 h : Nat) = 1 :=
  unchecked (fun (h : PropTwo) => Eq.refl (1 : Nat))
inductive PropField1 : Prop | mk (h : True)
/-- K is not for constructors with fields. -/
bad_thm k_not_with_fields : ∀ (h : PropField1), (PropField1.rec (motive := fun _ => Nat) (fun _ => 1) h : Nat) = 1 :=
  unchecked (fun (h : PropField1) => Eq.refl (1 : Nat))
/-- Transport along `rfl` computes. -/
good_thm k_cast_rfl : (cast (rfl : Nat = Nat) 5) = 5 := rfl
bad_thm k_cast_wrong : (cast (rfl : Nat = Nat) 5) = 6 := unchecked (Eq.refl (cast (rfl : Nat = Nat) 5))

/-! ## Quotients -/

def rel (a b : Nat) : Prop := a % 2 = b % 2
def parity : Quot rel → Nat := Quot.lift (fun n => n % 2) (fun _ _ h => h)
claim_ok quot_lift_mk : parity (Quot.mk rel 7) = 1
claim_ok quot_lift_mk2 : parity (Quot.mk rel 10) = 0
claim_bad quot_lift_mk_wrong : parity (Quot.mk rel 7) = 0
good_thm quot_ind_ok : ∀ q : Quot rel, parity q < 2 :=
  fun q => Quot.ind (β := fun q => parity q < 2) (fun n => Nat.mod_lt n (by decide)) q
/-- `Quot.lift` is stuck on a variable. -/
bad_thm quot_lift_stuck : ∀ q : Quot rel, parity q = 0 := unchecked (fun (q : Quot rel) => Eq.refl (parity q))
/-- The quotient identifies related elements only through `Quot.sound`. -/
good_thm quot_sound_ok : Quot.mk rel 1 = Quot.mk rel 3 := Quot.sound rfl
bad_thm quot_mk_not_defeq : Quot.mk rel 1 = Quot.mk rel 3 := unchecked (Eq.refl (Quot.mk rel 1))
/-- `Quot.lift` on a `Quot.mk` of a reducible term. -/
claim_ok quot_lift_mk_delta : parity (Quot.mk rel (3 + 4)) = 1
claim_bad quot_lift_mk_delta_wrong : parity (Quot.mk rel (3 + 4)) = 0

/-! ## Recursors handed to the kernel with one thing changed -/

inductive MB1 : Type | t | f
inductive MB2 : Type | t | f
inductive MB3 : Type | t | f
inductive MB4 : Type | t | f
inductive MN1 : Type | z | s (n : MN1)
inductive MN2 : Type | z | s (n : MN2)
inductive MN3 : Type | z | s (n : MN3)
inductive MP1 : Prop | a | b
inductive MP2 : Prop | a | b
inductive MU1 : Type | mk
inductive MU2 : Type | mk
inductive MU3 : Type | mk

open Lean

def swapRules (r : RecursorVal) : RecursorVal :=
  match r.rules with
  | [a, b] => { r with rules := [{ a with rhs := b.rhs }, { b with rhs := a.rhs }] }
  | _ => r

/-- Two rules with their right-hand sides exchanged: `rec 0 1 t` would compute `1`. -/
bad_rec_mutation MB1 with swapRules
/-- The same, together with the false equation it allows. -/
bad_rec_exploit MB2 with swapRules proving mb2_false : (MB2.rec (motive := fun _ => Nat) 0 1 MB2.t) = 1 :=
  Eq.refl (MB2.rec (motive := fun _ => Nat) 0 1 MB2.t)
/-- A rule removed. -/
bad_rec_mutation MB3 with fun r => { r with rules := r.rules.take 1 }
/-- The rules in the other order. -/
bad_rec_mutation MB4 with fun r => { r with rules := r.rules.reverse }
/-- A rule claiming the wrong number of fields. -/
bad_rec_mutation MN1 with fun r => { r with rules := r.rules.map fun rl => { rl with nfields := rl.nfields + 1 } }
/-- A rule whose right-hand side ignores the induction hypothesis's recursion: `s n ↦ minor_z`. -/
bad_rec_mutation MN2 with fun r => match r.rules with
  | [z, s] => { r with rules := [z, { s with rhs := z.rhs }] }
  | _ => r
/-- The K flag set on a type that is not K-like. -/
bad_rec_mutation MN3 with fun r => { r with k := true }
/-- A recursor claiming large elimination for a proposition with two constructors. -/
bad_rec_mutation MP1 with fun r => { r with levelParams := [`u],
  type := r.type.replace fun e => if e == .sort 0 then some (.sort (.param `u)) else none }
/-- The K flag on a propositional type with two constructors. -/
bad_rec_mutation MP2 with fun r => { r with k := true }
/-- A minor premise count that does not match. -/
bad_rec_mutation MU1 with fun r => { r with numMinors := r.numMinors + 1 }
/-- A motive count that does not match. -/
bad_rec_mutation MU2 with fun r => { r with numMotives := 2 }
/-- A recursor whose type is replaced by something else entirely. -/
bad_rec_mutation MU3 with fun r => { r with type := .const ``False [] }

end Reduction
