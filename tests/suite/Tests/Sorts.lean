import Suite.Claims
set_option linter.unusedVariables false

namespace Sorts

/-! # Sorts and universe levels -/

/-- `Prop : Type`. -/
good_def sort_prop : Type := Prop
/-- `Type : Type 1`. -/
good_def sort_type0 : Type 1 := Type
/-- `Type 1 : Type 2`. -/
good_def sort_type1 : Type 2 := Type 1
/-- `Sort 0` is `Prop`. -/
good_def sort_sort0 : Type := Sort 0
/-- `Type u : Type (u+1)`. -/
good_def sort_poly.{u} : Type (u + 1) := Type u
/-- `Sort u : Sort (u+1)`. -/
good_def sort_poly_sort.{u} : Sort (u + 1) := Sort u
/-- A sort one level down, two levels up. -/
good_def sort_poly_two.{u} : Type (u + 2) := Type (u + 1)

/-- `Prop` does not have type `Prop`. -/
bad_def sort_prop_prop : Prop := unchecked Prop
/-- `Type : Type` is Girard's paradox. -/
bad_def sort_type_type : Type := unchecked Type
/-- `Type` does not have type `Prop`. -/
bad_def sort_type_prop : Prop := unchecked Type
/-- `Type u` does not have type `Type u`. -/
bad_def sort_poly_same.{u} : Type u := unchecked (Type u)
/-- `Sort u` does not have type `Sort u`. -/
bad_def sort_poly_sort_same.{u} : Sort u := unchecked (Sort u)
/-- `Type 1` does not have type `Type 1`. -/
bad_def sort_type1_type1 : Type 1 := unchecked (Type 1)
/-- `Type 2` does not have type `Type 1`. -/
bad_def sort_type2_type1 : Type 1 := unchecked (Type 2)

/-! ## `max` and `imax` -/

/-- `max u v = max v u`. -/
good_def lvl_max_comm.{u, v} : Sort (max u v + 1) := Sort (max v u)
/-- `max` is associative. -/
good_def lvl_max_assoc.{u, v, w} : Sort (max (max u v) w + 1) := Sort (max u (max v w))
/-- `max u u = u`. -/
good_def lvl_max_idem.{u} : Sort (u + 1) := Sort (max u u)
/-- `max u 0 = u`. -/
good_def lvl_max_zero.{u} : Sort (u + 1) := Sort (max u 0)
/-- `max (u+1) u = u+1`. -/
good_def lvl_max_succ_absorb.{u} : Sort (u + 2) := Sort (max (u + 1) u)
/-- `max (u+1) (v+1) = max u v + 1`. -/
good_def lvl_max_succ_dist.{u, v} : Sort (max u v + 2) := Sort (max (u + 1) (v + 1))
/-- `imax u 0 = 0`: a function into `Prop` is a proposition. -/
good_def lvl_imax_zero.{u} : Type := Sort (imax u 0)
/-- `imax u (v+1) = max u (v+1)`. -/
good_def lvl_imax_succ.{u, v} : Sort (max u (v + 1) + 1) := Sort (imax u (v + 1))
/-- `imax u u = u`. -/
good_def lvl_imax_idem.{u} : Sort (u + 1) := Sort (imax u u)
/-- `imax 0 u = u`. -/
good_def lvl_imax_zero_left.{u} : Sort (u + 1) := Sort (imax 0 u)
/-- `imax 1 u` is not `max 1 u`: at `u = 0` it is `0`. -/
bad_def lvl_imax_one_not_max.{u} : Sort (max 1 u + 1) := unchecked (Sort (imax 1 u))
/-- `imax 1 (u+1) = u+1`. -/
good_def lvl_imax_one_succ.{u} : Sort (u + 2) := Sort (imax 1 (u + 1))

/-- `max u v` is not `u`. -/
bad_def lvl_max_not_left.{u, v} : Sort (u + 1) := unchecked (Sort (max u v))
/-- `u + 1` is not `u`. -/
bad_def lvl_succ_not_self.{u} : Sort (u + 1) := unchecked (Sort (u + 1))
/-- `imax u v` is not `max u v`: they differ when `v = 0`. -/
bad_def lvl_imax_not_max.{u, v} : Sort (max u v + 1) := unchecked (Sort (imax u v))
/-- `imax u 1` is not `0`. -/
bad_def lvl_imax_one_not_zero.{u} : Type := unchecked (Sort (imax u 1))
/-- `max u v + 1` is not `max u (v + 1)`. -/
bad_def lvl_succ_max_not.{u, v} : Sort (max u (v + 1) + 1) := unchecked (Sort (max u v + 1))
/-- `max u (v+1)` is not `max (u+1) v`. -/
bad_def lvl_max_shift.{u, v} : Sort (max (u + 1) v + 1) := unchecked (Sort (max u (v + 1)))

/-! ## Level parameters -/

/-- A universe-polymorphic identity. -/
def polyId.{u} (α : Sort u) (a : α) : α := a

/-- Instantiating a level parameter by `0`. -/
good_def lvl_inst_zero : Prop → Prop := polyId.{1} Prop
/-- Instantiating a level parameter by another parameter. -/
good_def lvl_inst_param.{v} : Sort v → Sort v := fun a => polyId.{v+1} (Sort v) a
/-- Instantiating by `max`. -/
good_def lvl_inst_max.{u, v} : Sort u → Sort v → Sort (max 1 u v) := fun α β => PProd α β

/-- A declaration whose level parameters are listed twice. -/
bad_decl .defnDecl {
  name := `lvl_dup_params
  levelParams := [`u, `u]
  type := .sort (.succ (.param `u))
  value := .sort (.param `u)
  hints := .opaque
  safety := .safe
}

/-- A declaration using a level parameter it does not declare. -/
bad_decl .defnDecl {
  name := `lvl_undeclared_param
  levelParams := [`u]
  type := .sort (.succ (.param `v))
  value := .sort (.param `v)
  hints := .opaque
  safety := .safe
}

/-- Using a constant at the wrong number of universe levels. -/
bad_decl .defnDecl {
  name := `lvl_wrong_arity
  levelParams := []
  type := .forallE `a (.sort 1) (.sort 1) .default
  value := .app (.const ``polyId []) (.sort 1)
  hints := .opaque
  safety := .safe
}

/-- Using a constant at too many universe levels. -/
bad_decl .defnDecl {
  name := `lvl_too_many
  levelParams := []
  type := .forallE `a (.sort 1) (.sort 1) .default
  value := .app (.const ``polyId [1, 0]) (.sort 1)
  hints := .opaque
  safety := .safe
}

/-- A universe-polymorphic declaration used consistently. -/
good_decl .defnDecl {
  name := `lvl_poly_raw
  levelParams := [`u]
  type := .forallE `a (.sort (.param `u)) (.forallE `x (.bvar 0) (.bvar 1) .default) .default
  value := .lam `a (.sort (.param `u)) (.lam `x (.bvar 0) (.bvar 0) .default) .default
  hints := .opaque
  safety := .safe
}

end Sorts
