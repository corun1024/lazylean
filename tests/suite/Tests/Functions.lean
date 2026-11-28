import Suite.Claims
set_option linter.unusedVariables false

namespace Functions

/-! # Functions: Π-types, λ-abstraction, application, β-reduction -/

axiom A : Type
axiom B : Type
axiom a0 : A
axiom b0 : B
axiom P : A → Prop
axiom pa0 : P a0
axiom f0 : A → B

good_def fn_id : A → A := fun x => x
good_def fn_const : A → B → A := fun x _ => x
good_def fn_app : B := f0 a0
good_def fn_dep : (x : A) → P x → P x := fun _ h => h
good_def fn_higher : (A → B) → A → B := fun f x => f x
good_def fn_compose : (B → A) → (A → B) → A → A := fun g f x => g (f x)
good_def fn_pi_type : Type := (x : A) → P x → B
good_def fn_pi_prop : Prop := ∀ x : A, P x
good_def fn_pi_mixed : Type := A → Prop
/-- β-reduction in a type. -/
good_def fn_beta_type : (fun (T : Type) => T) A := a0
/-- β-reduction under a dependent type. -/
good_def fn_beta_dep : P ((fun x => x) a0) := pa0
/-- Nested β with shadowing. -/
good_def fn_beta_nested : (fun (x : Type) => (fun (x : Type) => x) B) A := b0
/-- A type that only β-reduces after substitution. -/
good_def fn_beta_subst : ((fun (F : Type → Type) => F A) (fun T => T)) := a0

open Lean in
/-- Applying a value to the wrong type of argument. -/
bad_decl .defnDecl {
  name := `fn_app_mismatch, levelParams := [], type := .const ``B []
  value := mkApp (.const ``f0 []) (.const ``b0 []), hints := .opaque, safety := .safe }
open Lean in
/-- Applying something that is not a function. -/
bad_decl .defnDecl {
  name := `fn_app_nonfun, levelParams := [], type := .const ``B []
  value := mkApp (.const ``a0 []) (.const ``b0 []), hints := .opaque, safety := .safe }
/-- The domain of a Π-type must be a type. -/
bad_decl .defnDecl {
  name := `fn_pi_dom_not_type
  levelParams := []
  type := .sort 1
  value := .forallE `x (.const ``a0 []) (.const ``A []) .default
  hints := .opaque
  safety := .safe
}
/-- The domain of a λ must be a type. -/
bad_decl .defnDecl {
  name := `fn_lam_dom_not_type
  levelParams := []
  type := .forallE `x (.const ``A []) (.const ``A []) .default
  value := .lam `x (.const ``a0 []) (.bvar 0) .default
  hints := .opaque
  safety := .safe
}
/-- The body of a Π-type must be a type. -/
bad_decl .defnDecl {
  name := `fn_pi_body_not_type
  levelParams := []
  type := .sort 1
  value := .forallE `x (.const ``A []) (.const ``a0 []) .default
  hints := .opaque
  safety := .safe
}
/-- A function returning the wrong type. -/
bad_def fn_wrong_result : A → A := unchecked (fun (x : A) => b0)
/-- β-reduction does not turn `B` into `A`. -/
bad_def fn_beta_wrong : (fun (T : Type) => T) B := unchecked a0
/-- A dependent function whose proof is for the wrong point. -/
bad_def fn_dep_wrong : (x : A) → P x := unchecked (fun (x : A) => pa0)
open Lean in
/-- Too many arguments. -/
bad_decl .defnDecl {
  name := `fn_too_many, levelParams := [], type := .const ``B []
  value := mkApp2 (.const ``f0 []) (.const ``a0 []) (.const ``a0 []), hints := .opaque, safety := .safe }
/-- The argument order matters. -/
bad_def fn_arg_order : A → B → A := unchecked (fun (y : B) (x : A) => x)
/-- A λ whose binder type differs from the Π's domain. -/
bad_def fn_binder_mismatch : A → A := unchecked (fun (x : B) => a0)
/-- A loose bound variable in a declaration's value. -/
bad_decl .defnDecl {
  name := `fn_loose_bvar
  levelParams := []
  type := .const ``A []
  value := .bvar 0
  hints := .opaque
  safety := .safe
}
/-- A loose bound variable in a declaration's type. -/
bad_decl .axiomDecl {
  name := `fn_loose_bvar_type
  levelParams := []
  type := .bvar 3
  isUnsafe := false
}
/-- A λ body referring past its binders. -/
bad_decl .defnDecl {
  name := `fn_loose_bvar_body
  levelParams := []
  type := .forallE `x (.const ``A []) (.const ``A []) .default
  value := .lam `x (.const ``A []) (.bvar 1) .default
  hints := .opaque
  safety := .safe
}

/-! ## Function η -/

good_thm fn_eta : (fun x => f0 x) = f0 := rfl
good_thm fn_eta_rev : f0 = (fun x => f0 x) := rfl
good_thm fn_eta_nested : (fun (x : A) (y : B) => (fun z => z) y) = (fun (_ : A) (y : B) => y) := rfl
good_thm fn_eta_higher : (fun (g : A → B) => fun x => g x) = (fun g => g) := rfl
/-- η does not identify different functions. -/
bad_thm fn_eta_wrong : (fun (x : A) => f0 a0) = f0 := unchecked (Eq.refl (fun (x : A) => f0 a0))
/-- Two constant functions of different values. -/
axiom a1 : A
bad_thm fn_const_diff : (fun (_ : B) => a0) = (fun (_ : B) => a1) := unchecked (Eq.refl (fun (_ : B) => a0))

end Functions
