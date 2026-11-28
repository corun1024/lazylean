import Suite.Claims
set_option linter.unusedVariables false

namespace Decls

/-! # Declaration kinds: definitions, theorems, axioms, opaque constants, reducibility hints -/

axiom A : Type
axiom a0 : A
axiom P : Prop
axiom p0 : P

good_def decl_def : A := a0
good_thm decl_thm : P := p0
/-- A theorem's type must be a proposition. -/
bad_decl .thmDecl {
  name := `decl_thm_not_prop
  levelParams := []
  type := .const ``A []
  value := .const ``a0 []
}
/-- A theorem whose value has the wrong type. -/
bad_decl .thmDecl {
  name := `decl_thm_wrong_value
  levelParams := []
  type := .const ``P []
  value := .const ``a0 []
}
/-- An axiom's type must be a type. -/
bad_decl .axiomDecl {
  name := `decl_axiom_not_type
  levelParams := []
  type := .const ``a0 []
  isUnsafe := false
}
good_decl .axiomDecl {
  name := `decl_axiom_ok
  levelParams := []
  type := .const ``A []
  isUnsafe := false
}
/-- A definition's type must be a type. -/
bad_decl .defnDecl {
  name := `decl_def_type_not_type
  levelParams := []
  type := .const ``a0 []
  value := .const ``a0 []
  hints := .opaque
  safety := .safe
}
/-- An opaque constant still has its value checked. -/
bad_decl .opaqueDecl {
  name := `decl_opaque_wrong
  levelParams := []
  type := .const ``A []
  value := .const ``p0 []
  isUnsafe := false
  all := [`decl_opaque_wrong]
}
good_decl .opaqueDecl {
  name := `decl_opaque_ok
  levelParams := []
  type := .const ``A []
  value := .const ``a0 []
  isUnsafe := false
  all := [`decl_opaque_ok]
}
/-- A definition referring to an undeclared constant. -/
bad_decl .defnDecl {
  name := `decl_unknown_const
  levelParams := []
  type := .const ``A []
  value := .const `no_such_constant_anywhere []
  hints := .opaque
  safety := .safe
}

/-! ## Unfolding: definitions are transparent, opaque constants are not -/

noncomputable def twoA : A := a0
noncomputable instance : Inhabited A := ⟨a0⟩
noncomputable opaque opaqueA : A
good_thm decl_unfold : twoA = a0 := rfl
good_thm decl_unfold_under : (fun (_ : Nat) => twoA) = (fun _ => a0) := rfl
bad_thm decl_opaque_no_unfold : opaqueA = a0 := unchecked (Eq.refl opaqueA)
axiom axA : A
bad_thm decl_axiom_no_unfold : axA = a0 := unchecked (Eq.refl axA)

/-- A definition with an `abbrev` hint. -/
good_decl .defnDecl {
  name := `decl_hint_abbrev
  levelParams := []
  type := .const ``A []
  value := .const ``a0 []
  hints := .abbrev
  safety := .safe
}
/-- A definition with a `regular` hint. -/
good_decl .defnDecl {
  name := `decl_hint_regular
  levelParams := []
  type := .const ``A []
  value := .const ``twoA []
  hints := .regular 5
  safety := .safe
}

/-- Lazy δ: comparing two definitions that unfold to the same thing through different heights. -/
def h1 : Nat := 7
def h2 : Nat := h1
def h3 : Nat := h2
def h4 : Nat := h3 + 0
good_thm decl_lazy_delta : h4 = h1 := rfl
good_thm decl_lazy_delta_rev : h1 = h4 := rfl
bad_thm decl_lazy_delta_bad : h4 = 8 := unchecked (Eq.refl h4)

/-! ## Unsafe and partial declarations -/

unsafe def unsafeVal : Nat := 3
/-- A safe declaration cannot use an unsafe one. -/
bad_decl .defnDecl {
  name := `decl_safe_uses_unsafe
  levelParams := []
  type := .const ``Nat []
  value := .const ``unsafeVal []
  hints := .opaque
  safety := .safe
}
/-- A `partial def` is exported as a safe opaque constant, so using it is legitimate. -/
partial def partialLoop (n : Nat) : Nat := partialLoop n
good_decl .defnDecl {
  name := `decl_safe_uses_partial_def
  levelParams := []
  type := .forallE `n (.const ``Nat []) (.const ``Nat []) .default
  value := .const ``partialLoop []
  hints := .opaque
  safety := .safe
}
/-- A definition of `partial` safety, as the kernel sees it. -/
good_decl .defnDecl {
  name := `decl_partial_kernel
  levelParams := []
  type := .const ``Nat []
  value := .lit (.natVal 3)
  hints := .opaque
  safety := .partial
}
/-- A safe declaration cannot use a definition of `partial` safety. -/
bad_decl .defnDecl {
  name := `decl_safe_uses_partial
  levelParams := []
  type := .const ``Nat []
  value := .const `decl_partial_kernel []
  hints := .opaque
  safety := .safe
}
/-- An unsafe declaration may use an unsafe one. -/
good_decl .defnDecl {
  name := `decl_unsafe_uses_unsafe
  levelParams := []
  type := .const ``Nat []
  value := .const ``unsafeVal []
  hints := .opaque
  safety := .unsafe
}

end Decls
