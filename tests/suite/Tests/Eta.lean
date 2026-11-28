import Suite.Claims
set_option linter.unusedVariables false

/-!
# η, proof irrelevance and K

Function η, structure η, unit-like types, proof irrelevance and K-like reduction, each with the
neighbouring statements that do *not* hold in Lean's kernel.  Where the kernel's algorithm is
known to be incomplete and a checker may reasonably do better (the arena's `corner-cases/eta-*`),
the test is marked `either`.
-/

open Lean Gen

namespace Eta

structure Pt where
  x : Nat
  y : Bool
structure Box (α : Type) where
  val : α
structure U0 : Type
structure UP (α : Type) : Type
structure WrapU where
  u : Unit
structure ProofOnly where
  h : True
structure Nested where
  p : Pt
  n : Nat
inductive One : Type | mk
inductive OneIdx : Bool → Type | mk : OneIdx true
inductive RecS : Type | mk (n : Nat) (f : Nat → RecS)
inductive BoxI : Type | mk (b : Bool)
abbrev BoxFn := Bool → BoxI
def BoxFnDef := Bool → BoxI
structure PropS : Prop where
  h : True
inductive PTwo : Prop | a | b
inductive PField : Prop | mk (h : True)
inductive MyEq {α : Sort u} (a : α) : α → Prop | refl : MyEq a a
inductive TEq {α : Type} (a : α) : α → Type | refl : TEq a a
inductive PIdx : Nat → Prop | mk : PIdx 0
inductive PIdx2 : Nat → Prop | a : PIdx2 0 | b : PIdx2 1

/-! ## Function η -/

claim good fn_eta : ∀ f : Nat → Nat, (fun x => f x) = f
claim good fn_eta_rev : ∀ f : Nat → Nat, f = (fun x => f x)
claim good fn_eta_two : ∀ f : Nat → Nat → Nat, (fun x y => f x y) = f
claim good fn_eta_inner : ∀ f : Nat → Nat → Nat, (fun x => f x) = (fun x y => f x y)
claim bad fn_eta_flip : ∀ f : Nat → Nat → Nat, (fun x y => f y x) = f
claim bad fn_eta_const : ∀ f : Nat → Nat, (fun x => f 0) = f
claim good fn_eta_dep : ∀ (β : Nat → Type) (f : (n : Nat) → β n), (fun x => f x) = f
claim good fn_eta_poly : ∀ (α : Sort u) (β : Sort v) (f : α → β), (fun x => f x) = f
claim good fn_eta_const_head : (fun x => Nat.succ x) = Nat.succ
claim good fn_eta_ctor_rev : Nat.succ = (fun x => Nat.succ x)
claim good fn_eta_def : (fun x => id (α := Nat) x) = id
claim bad fn_eta_wrong_fn : (fun x => Nat.succ x) = Nat.pred
claim good fn_eta_partial : (fun y => Nat.add 2 y) = Nat.add 2
claim bad fn_eta_partial_wrong : (fun y => Nat.add y 2) = Nat.add 2
claim good fn_eta_under : ∀ g : (Nat → Nat) → Nat, ∀ f : Nat → Nat, g (fun x => f x) = g f
claim good fn_eta_beta : ∀ f : Nat → Nat, (fun x => (fun y => f y) x) = f
claim good fn_eta_let : ∀ f : Nat → Nat, (fun x => let y := x; f y) = f
/-- η against a variable applied to nothing, inside a structure. -/
claim good fn_eta_in_pair : ∀ f : Nat → Nat, (f, fun x => f x) = (fun x => f x, f)
/-- A λ against something that is not a function. -/
test_thm bad fn_eta_non_function : ∀ n : Nat, n = n := unchecked (fun (n : Nat) => Eq.refl (fun (x : Nat) => n))

/-! ## Partially applied constructors and recursors (the arena's `eta-ctor`, `eta-ctor-alias`) -/

claim good ctor_eta_lam : (fun b => BoxI.mk b) = BoxI.mk
claim either ctor_eta_var : ∀ f : Bool → BoxI, (fun b => BoxI.mk (BoxI.rec (motive := fun _ => Bool) (fun b => b) (f b))) = f
/-- `bugs/eta-ctor-alias`: every `f : BoxFn` equal to the constructor. -/
claim bad ctor_alias : ∀ f : BoxFn, f = BoxI.mk
claim bad ctor_alias_def : ∀ f : BoxFnDef, f = BoxI.mk
claim bad ctor_alias_plain : ∀ f : Bool → BoxI, f = BoxI.mk
claim bad ctor_alias_rev : ∀ f : BoxFn, BoxI.mk = f
claim bad ctor_struct_alias : ∀ f : Nat → Bool → Pt, f = Pt.mk
claim bad ctor_struct_partial : ∀ f : Bool → Pt, f = Pt.mk 0
claim bad ctor_param_alias : ∀ f : Nat → Box Nat, f = Box.mk
claim bad succ_alias : ∀ f : Nat → Nat, f = Nat.succ
claim bad rec_alias : ∀ f : Pt → Nat, f = Pt.rec (motive := fun _ => Nat) (fun x _ => x)
claim either rec_struct_eta : ∀ a : Nat × Bool → Nat, Prod.rec (motive := fun _ => Nat) (fun b c => a (b, c)) = a
claim good rec_struct_eta_lam : ∀ a : Nat × Bool → Nat, (fun p => Prod.rec (motive := fun _ => Nat) (fun b c => a (b, c)) p) = (fun p => a p)

/-! ## Structure η -/

claim good st_eta : ∀ p : Pt, Pt.mk p.x p.y = p
claim good st_eta_rev : ∀ p : Pt, p = Pt.mk p.x p.y
claim bad st_eta_const : ∀ p : Pt, Pt.mk 0 p.y = p
claim bad st_eta_other : ∀ p q : Pt, Pt.mk p.x q.y = p
claim good st_eta_box : ∀ b : Box Nat, Box.mk b.val = b
claim bad st_eta_box_wrong : ∀ b c : Box Nat, Box.mk b.val = c
claim good st_eta_nested : ∀ n : Nested, Nested.mk (Pt.mk n.p.x n.p.y) n.n = n
claim bad st_eta_nested_wrong : ∀ n : Nested, Nested.mk (Pt.mk n.p.x n.p.y) 0 = n
claim good st_eta_prod : ∀ p : Nat × Bool, (p.1, p.2) = p
claim bad st_eta_prod_swapped : ∀ p : Nat × Nat, (p.2, p.1) = p
claim good st_eta_rec : ∀ p : Pt, Pt.rec (motive := fun _ => Nat) (fun x _ => x) p = p.x
claim bad st_eta_rec_wrong : ∀ p : Pt, Pt.rec (motive := fun _ => Nat) (fun x _ => x) p = 0
claim good st_eta_casesOn : ∀ p : Nat × Bool, (match p with | (a, _) => a) = p.1
claim good st_eta_two_vars : ∀ p q : Pt, (Pt.mk p.x p.y = Pt.mk q.x q.y) = (p = q)
/-- Two variables are not equal because their projections are compared with themselves. -/
claim bad st_eta_distinct : ∀ p q : Pt, p = q
/-- No η for a recursive one-constructor type. -/
claim bad st_eta_recursive : ∀ r : RecS, RecS.mk (RecS.rec (motive := fun _ => Nat) (fun n _ _ => n) r) (RecS.rec (motive := fun _ => Nat → RecS) (fun _ f _ => f) r) = r
/-- η for a one-constructor `inductive` that is not declared as a structure. -/
claim good st_eta_inductive : ∀ b : BoxI, BoxI.mk (BoxI.rec (motive := fun _ => Bool) (fun b => b) b) = b
/-- η when one side is a constructor application with an unrelated argument is not η. -/
claim bad st_eta_ctor_ctor : Pt.mk 1 true = Pt.mk 1 false
claim good st_eta_string : ∀ s : String, String.ofByteArray s.toByteArray s.isValidUTF8 = s
claim good st_eta_fin : ∀ i : Fin 5, Fin.mk i.val i.isLt = i
claim bad st_eta_fin_wrong : ∀ i : Fin 5, Fin.mk 0 (by decide) = i
claim good st_eta_subtype : ∀ s : {n : Nat // n = n}, Subtype.mk s.val s.property = s

/-! ## Unit-like types -/

claim good unit_struct : ∀ a b : U0, a = b
claim good unit_punit : ∀ a b : PUnit.{u}, a = b
claim good unit_unit : ∀ a b : Unit, a = b
claim good unit_ctor : ∀ a : Unit, a = ()
claim good unit_inductive : ∀ a b : One, a = b
claim good unit_param : ∀ (α : Type) (a b : UP α), a = b
claim good unit_true : ∀ a b : True, a = b
claim bad unit_bool : ∀ a b : Bool, a = b
claim bad unit_nat : ∀ a b : Nat, a = b
claim bad unit_one_field : ∀ a b : Box Nat, a = b
claim bad unit_indexed : ∀ a b : OneIdx true, a = b
claim bad unit_different_types : ∀ (a : U0) (f : U0 → Nat) (b : U0), f = fun _ => 0
claim good unit_under_fn : ∀ (f : Unit → Nat) (a b : Unit), f a = f b
claim good unit_in_struct : ∀ (a b : Unit), (a, 1) = (b, 1)
claim good unit_rec : ∀ a : Unit, PUnit.rec (motive := fun _ => Nat) 5 a = 5
claim bad unit_rec_wrong : ∀ a : Unit, PUnit.rec (motive := fun _ => Nat) 5 a = 6
claim good unit_one_rec : ∀ a : One, One.rec (motive := fun _ => Nat) 5 a = 5
/-- The arena's `eta-unit-like-*`: beyond structures without fields. -/
claim either unit_wrap : ∀ a b : WrapU, a = b
claim either unit_proof_field : ∀ a b : ProofOnly, a = b
claim either unit_pi : ∀ (a b : Nat → Unit), a = b
claim either unit_pi_dep : ∀ (a b : (n : Nat) → UP (Fin n)), a = b
claim good unit_wrap_eta : ∀ a : WrapU, a = WrapU.mk ()
claim good unit_proof_field_eta : ∀ a : ProofOnly, a = ProofOnly.mk trivial
claim good unit_pi_eta : ∀ a : Nat → Unit, a = fun _ => ()

/-! ## Proof irrelevance -/

claim good pi_true : ∀ h₁ h₂ : True, h₁ = h₂
claim good pi_any : ∀ (p : Prop) (h₁ h₂ : p), h₁ = h₂
claim good pi_struct : ∀ a b : PropS, a = b
claim good pi_two : PTwo.a = PTwo.b
claim good pi_under_fn : ∀ (p : Prop) (f : p → Nat) (h₁ h₂ : p), f h₁ = f h₂
claim good pi_defeq_types : ∀ (h₁ : 2 + 2 = 4) (h₂ : 4 = 2 + 2), h₁ = h₂
claim bad pi_type : ∀ (α : Type) (a b : α), a = b
claim bad pi_prop_itself : ∀ p q : Prop, p = q
claim bad pi_sort_param : ∀ (α : Sort u) (a b : α), a = b
claim good pi_sort_zero : ∀ (α : Sort 0) (a b : α), a = b
claim good pi_sort_imax : ∀ (α : Sort (imax u 0)) (a b : α), a = b
claim bad pi_sort_max : ∀ (α : Sort (max u 0)) (a b : α), a = b
claim good pi_lam : ∀ (p : Prop), (fun (h : p) => h) = (fun (h : p) => h)
claim good pi_proof_args : ∀ (n : Nat) (h₁ h₂ : n < 5), Fin.mk n h₁ = Fin.mk n h₂
claim bad pi_data_args : ∀ (n m : Nat) (h₁ : n < 5) (h₂ : m < 5), Fin.mk n h₁ = Fin.mk m h₂
claim good pi_forall_proof : ∀ (p : Nat → Prop) (f g : ∀ n, p n), f = g
claim good pi_decidable_no : ∀ (h₁ h₂ : Nonempty Nat), h₁ = h₂
/-- Proofs of different propositions. -/
test_thm bad pi_different_props : ∀ (h₁ : True) (h₂ : 1 = 1), True := unchecked (fun (h₁ : True) (h₂ : 1 = 1) => Eq.refl h₁ ▸ (unchecked (Eq.refl h₂) : h₁ = h₁))

/-! ## K -/

claim good k_eq : ∀ (h : (2 : Nat) = 2), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim good k_eq_var : ∀ (n : Nat) (h : n = n), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim bad k_eq_wrong : ∀ (n : Nat) (h : n = n), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 8
claim bad k_eq_stuck : ∀ (a b : Nat) (h : a = b), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim good k_eq_defeq_index : ∀ (h : (2 : Nat) + 2 = 4), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim good k_eq_delta_index : ∀ (h : id (3 : Nat) = 3), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim bad k_eq_other_index : ∀ (n : Nat) (h : n = n + 0 + 1), (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim good k_my_eq : ∀ (n : Nat) (h : MyEq n n), (MyEq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim bad k_my_eq_stuck : ∀ (n m : Nat) (h : MyEq n m), (MyEq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
/-- No K in `Type`. -/
claim bad k_type_eq : ∀ (n : Nat) (h : TEq n n), (TEq.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim good k_type_eq_refl : (TEq.rec (motive := fun _ _ => Nat) 7 (TEq.refl : TEq (3 : Nat) 3) : Nat) = 7
/-- No K with two constructors, or with a field. -/
claim good k_true : ∀ h : True, (True.rec (motive := fun _ => Nat) 7 h : Nat) = 7
claim good k_pidx : ∀ h : PIdx 0, (PIdx.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim bad k_pidx_stuck : ∀ (n : Nat) (h : PIdx n), (PIdx.rec (motive := fun _ _ => Nat) 7 h : Nat) = 7
claim good k_cast : cast (rfl : Nat = Nat) 5 = 5
claim good k_cast_var : ∀ (h : Nat = Nat), cast h 5 = 5
claim bad k_cast_stuck : ∀ (α : Type) (h : Nat = α) (h' : α = Nat), cast h' (cast h 5) = 5
/-- `bugs/k-rec-conv`: K gives the minor premise, not anything else. -/
claim bad k_rec_conv : ∀ (y : Nat), (fun (x : Nat) (h : x = x) => (Eq.rec (motive := fun _ _ => Nat) x h : Nat)) = (fun (x : Nat) (h : x = x) => y)
claim good k_rec_conv_ok : (fun (x : Nat) (h : x = x) => (Eq.rec (motive := fun _ _ => Nat) x h : Nat)) = (fun (x : Nat) (h : x = x) => x)
/-- `corner-cases/alg-conv-trans-acc-left`. -/
claim either acc_rec : ∀ (a : Acc (· < ·) 0), (Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 5) a : Nat) = (Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 5) (Acc.intro 0 (fun y h => Acc.inv a h)) : Nat)
/-- Structure η on a major premise that is a proposition (`eta-struct-major-and`). -/
claim either and_rec_var : ∀ (h : True ∧ True), (And.rec (motive := fun _ => Nat) (fun _ _ => 1) h : Nat) = 1
claim good and_rec_intro : ∀ (h : True ∧ True), (And.rec (motive := fun _ => Nat) (fun _ _ => 1) (And.intro h.1 h.2) : Nat) = 1
claim bad exists_rec_var : ∀ (h : ∃ n : Nat, True), (Exists.rec (motive := fun _ => True ∨ False) (fun _ _ => Or.inl trivial) h) = Or.inr (unchecked trivial)

end Eta
