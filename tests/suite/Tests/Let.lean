import Suite.Claims
set_option linter.unusedVariables false

namespace Let

/-! # `let` -/

axiom A : Type
axiom B : Type
axiom a0 : A
axiom b0 : B
axiom P : A → Prop
axiom pa0 : P a0

good_def let_simple : A := let x := a0; x
good_def let_typed : A := let x : A := a0; x
good_def let_nested : B := let x := a0; let y := b0; y
/-- `let` is transparent: the body sees the value. -/
good_def let_zeta : P a0 := let x := a0; (pa0 : P x)
/-- A `let` in a type. -/
good_def let_in_type : (let T := A; T) := a0
/-- A `let` whose value is a type, used as a type. -/
good_def let_type_value : (let T : Type := A; T → T) := fun x => x
/-- A dependent `let` chain. -/
good_def let_chain : P a0 := let x := a0; let y := x; let z := y; (pa0 : P z)

/-- The value of a `let` must have the declared type. -/
bad_decl .defnDecl {
  name := `let_value_mismatch
  levelParams := []
  type := .const ``A []
  value := .letE `x (.const ``A []) (.const ``b0 []) (.bvar 0) false
  hints := .opaque
  safety := .safe
}
/-- The type of a `let` must be a type. -/
bad_decl .defnDecl {
  name := `let_type_not_type
  levelParams := []
  type := .const ``A []
  value := .letE `x (.const ``a0 []) (.const ``a0 []) (.const ``a0 []) false
  hints := .opaque
  safety := .safe
}
/-- The body's type is what the declaration claims, after ζ. -/
bad_def let_body_wrong : A := unchecked (let x := a0; b0)
/-- ζ does not make `a0 : P a0`'s proof prove something else. -/
axiom a1 : A
bad_def let_zeta_wrong : P a1 := unchecked (let x := a0; (pa0 : P x))
/-- A `let` body with a loose bound variable beyond the binder. -/
bad_decl .defnDecl {
  name := `let_loose_body
  levelParams := []
  type := .const ``A []
  value := .letE `x (.const ``A []) (.const ``a0 []) (.bvar 1) false
  hints := .opaque
  safety := .safe
}

end Let
