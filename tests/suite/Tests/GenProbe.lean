import Suite.Claims
open Lean Gen

claim good gp_add_zero : ∀ x : Nat, x + 0 = x
claim bad gp_zero_add : ∀ x : Nat, 0 + x = x
/-- doc -/
claim good gp_poly : ∀ (α : Sort u) (a : α), id a = a
test_def bad gp_def : Prop := unchecked Type
structure P where (x : Nat) (y : Bool)
test_def good gp_proj : P → Bool := fun p => rawproj(P, 1, p)
run_elab do
  for n in [0, 5] do
    claimEq s!"gp_lit_{n}" .good natE (mkApp2 (.const ``Nat.add []) (nlit n) (nlit 1)) (nlit (n+1))
