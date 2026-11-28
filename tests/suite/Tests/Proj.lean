import Suite.Claims
set_option linter.unusedVariables false

/-!
# Projections

`rawproj(S, i, e)` is the primitive projection, written without any check.  The kernel must
check that `S` is a structure-like inductive type (one constructor, no indices), that `e` has that
type, that `i` is a field, and, when the structure is a proposition, that no data leaves it:
only proofs may be projected, and only past fields that later ones do not depend on.  Whether the
structure is a proposition has to be decided on its *sort after normalisation*, for the instance
at hand (`proj-of-imax-prop`, `proj-of-param-prop`, `proj-of-subst-prop` in the arena).
-/

open Lean Gen

namespace Proj

structure S2 where
  a : Nat
  b : Bool
structure S3 (α : Type) where
  x : α
  y : Nat
  h : y = y
structure Dep where
  n : Nat
  v : Fin (n + 1)
structure Wrap where
  s : S2
structure Poly.{u} (α : Sort u) : Sort (max 1 u) where
  val : α
class Cls (α : Type) where
  op : α → α
structure PStruct : Prop where
  h1 : True
  h2 : 1 = 1
inductive PData : Prop | mk (n : Nat) (h : n = n)
inductive PBox (α : Type) : Prop | mk (val : α)
inductive PMixed : Prop | mk (h : True) (n : Nat) (h2 : True)
inductive PDep : Prop | mk (n : Nat) (h : n = 0)
inductive PSort (α : Sort u) : Prop | mk (val : α)
inductive Two : Type | a (n : Nat) | b (n : Nat)
inductive Zero : Type
inductive Idx : Nat → Type | mk (b : Bool) : Idx 0
inductive RecS : Type | mk (n : Nat) (f : Nat → RecS)
inductive OneI : Type | mk (n : Nat) (b : Bool)
abbrev S2Abbrev := S2
def S2Def : Type := S2
def S2Fam (n : Nat) : Type := S2
def s2val : S2 := ⟨3, true⟩
def wrapval : Wrap := ⟨⟨5, false⟩⟩
theorem pdata : PData := ⟨0, rfl⟩
theorem pmixed : PMixed := ⟨trivial, 0, trivial⟩

/-! ## Which projections are well-formed -/

test_def good s2_0 : S2 → Nat := fun s => rawproj(S2, 0, s)
test_def good s2_1 : S2 → Bool := fun s => rawproj(S2, 1, s)
test_def bad s2_2 : S2 → Bool := unchecked (fun (s : S2) => rawproj(S2, 2, s))
test_def bad s2_0_as_bool : S2 → Bool := unchecked (fun (s : S2) => rawproj(S2, 0, s))
test_def bad s2_1_as_nat : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2, 1, s))
test_def bad s2_idx_100 : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2, 100, s))
test_def bad s2_idx_2_32 : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2, 4294967296, s))
test_def bad s2_idx_2_32_p1 : S2 → Bool := unchecked (fun (s : S2) => rawproj(S2, 4294967297, s))
test_def bad s2_idx_2_64 : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2, 18446744073709551616, s))
test_def bad s2_idx_2_64_p1 : S2 → Bool := unchecked (fun (s : S2) => rawproj(S2, 18446744073709551617, s))
test_def bad s2_idx_2_63 : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2, 9223372036854775808, s))
test_def bad s2_idx_2_31 : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2, 2147483648, s))
/-- The structure named is not the type of the argument. -/
test_def bad wrong_struct : S2 → Nat := unchecked (fun (s : S2) => rawproj(OneI, 0, s))
test_def bad wrong_struct_prod : S2 → Nat := unchecked (fun (s : S2) => rawproj(Prod, 0, s))
test_def bad wrong_struct_wrap : Wrap → Nat := unchecked (fun (w : Wrap) => rawproj(S2, 0, w))
test_def bad struct_is_def : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2Def, 0, s))
test_def bad struct_is_abbrev : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2Abbrev, 0, s))
test_def bad struct_is_ctor : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2.mk, 0, s))
test_def bad struct_is_rec : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2.rec, 0, s))
test_def bad struct_is_projfn : S2 → Nat := unchecked (fun (s : S2) => rawproj(S2.a, 0, s))
test_def bad struct_is_nat : Nat → Nat := unchecked (fun (n : Nat) => rawproj(Nat, 0, n))
test_def bad struct_is_nat_lit : Nat := unchecked (rawproj(Nat, 0, (3 : Nat)))
/-- The argument's type is the structure only after unfolding. -/
test_def good arg_abbrev : S2Abbrev → Nat := fun s => rawproj(S2, 0, s)
test_def good arg_def : S2Def → Nat := unchecked (fun (s : S2Def) => rawproj(S2, 0, s))
test_def good arg_fam : S2Fam 3 → Nat := unchecked (fun (s : S2Fam 3) => rawproj(S2, 0, s))
test_def good arg_beta : ((fun (T : Type) => T) S2) → Nat := unchecked (fun (s : (fun (T : Type) => T) S2) => rawproj(S2, 0, s))
/-- The argument is not of a structure type at all. -/
test_def bad arg_nat : Nat := unchecked (rawproj(S2, 0, (5 : Nat)))
test_def bad arg_type : Nat := unchecked (rawproj(S2, 0, S2))
test_def bad arg_fun : Nat := unchecked (rawproj(S2, 0, (fun (n : Nat) => S2.mk n true)))
test_def bad arg_ctor_unapplied : Nat := unchecked (rawproj(S2, 0, S2.mk))
test_def bad arg_ctor_partial : Nat := unchecked (rawproj(S2, 0, S2.mk 1))
/-- Parameters, dependent fields. -/
test_def good s3_0 : S3 Bool → Bool := fun s => rawproj(S3, 0, s)
test_def bad s3_0_wrong_param : S3 Bool → Nat := unchecked (fun (s : S3 Bool) => rawproj(S3, 0, s))
test_def good s3_1 : S3 Bool → Nat := fun s => rawproj(S3, 1, s)
test_thm good s3_2 : ∀ s : S3 Bool, rawproj(S3, 1, s) = rawproj(S3, 1, s) := unchecked (fun (s : S3 Bool) => rawproj(S3, 2, s))
test_thm good s3_2_projfn : ∀ s : S3 Bool, s.y = s.y := unchecked (fun (s : S3 Bool) => rawproj(S3, 2, s))
test_thm bad s3_2_wrong : ∀ s : S3 Bool, rawproj(S3, 1, s) = 0 := unchecked (fun (s : S3 Bool) => rawproj(S3, 2, s))
test_def bad s3_3 : S3 Bool → Nat := unchecked (fun (s : S3 Bool) => rawproj(S3, 3, s))
test_def good dep_1 : (d : Dep) → Fin (rawproj(Dep, 0, d) + 1) := fun d => rawproj(Dep, 1, d)
test_def good dep_1_projfn : (d : Dep) → Fin (d.n + 1) := fun d => rawproj(Dep, 1, d)
test_def bad dep_1_wrong : (d : Dep) → Fin (d.n + 2) := unchecked (fun (d : Dep) => rawproj(Dep, 1, d))
test_def bad dep_1_nondep : (d : Dep) → Fin 1 := unchecked (fun (d : Dep) => rawproj(Dep, 1, d))
test_def good wrap_nested : Wrap → Bool := fun w => rawproj(S2, 1, rawproj(Wrap, 0, w))
test_def bad wrap_nested_wrong : Wrap → Bool := unchecked (fun (w : Wrap) => rawproj(S2, 1, w))
test_def good poly_type : Poly Nat → Nat := fun p => rawproj(Poly, 0, p)
test_def good poly_sort : Poly.{u} PUnit.{u} → PUnit.{u} := fun p => rawproj(Poly, 0, p)
test_thm good poly_prop : Poly True → True := fun p => rawproj(Poly, 0, p)
test_def good cls : (α : Type) → Cls α → α → α := fun α i => rawproj(Cls, 0, i)
/-- Not structure-like. -/
test_def bad two_ctors : Two → Nat := unchecked (fun (t : Two) => rawproj(Two, 0, t))
test_def bad two_ctors_on_ctor : Nat := unchecked (rawproj(Two, 0, Two.b 7))
test_def bad zero_ctors : Zero → Nat := unchecked (fun (t : Zero) => rawproj(Zero, 0, t))
/-- Lean allows projections out of a one-constructor type with indices. -/
test_def good indexed : Idx 0 → Bool := unchecked (fun (t : Idx 0) => rawproj(Idx, 0, t))
test_def good indexed_on_ctor : Bool := unchecked (rawproj(Idx, 0, Idx.mk true))
test_def good recursive : RecS → Nat := unchecked (fun (t : RecS) => rawproj(RecS, 0, t))
test_def good recursive_1 : RecS → Nat → RecS := unchecked (fun (t : RecS) => rawproj(RecS, 1, t))
test_def good inductive_one : OneI → Bool := unchecked (fun (t : OneI) => rawproj(OneI, 1, t))
test_def bad eq_proj : (1 = 1) → Nat := unchecked (fun (h : 1 = 1) => rawproj(Eq, 0, h))
test_def bad exists_proj : (∃ n : Nat, n = n) → Nat := unchecked (fun (h : ∃ n : Nat, n = n) => rawproj(Exists, 0, h))
test_thm bad exists_proj_2 : ∀ h : (∃ n : Nat, n = 0), 0 = 0 := unchecked (fun (h : ∃ n : Nat, n = 0) => rawproj(Exists, 1, h))
test_thm good and_proj : ∀ p q : Prop, p ∧ q → q := unchecked (fun (p q : Prop) (h : p ∧ q) => rawproj(And, 1, h))
test_thm bad and_proj_wrong : ∀ p q : Prop, p ∧ q → p := unchecked (fun (p q : Prop) (h : p ∧ q) => rawproj(And, 1, h))
test_thm bad or_proj : ∀ p : Prop, p ∨ p → p := unchecked (fun (p : Prop) (h : p ∨ p) => rawproj(Or, 0, h))
test_def good prod_proj : Nat × Bool → Bool := fun p => rawproj(Prod, 1, p)
test_def good subtype_proj : {n : Nat // n = n} → Nat := fun p => rawproj(Subtype, 0, p)
test_def good sigma_proj : (p : (n : Nat) × Fin (n + 1)) → Fin (p.1 + 1) := fun p => rawproj(Sigma, 1, p)
test_def good string_proj : String → ByteArray := fun s => rawproj(String, 0, s)
test_def good string_lit_proj : ByteArray := rawproj(String, 0, "abc")
test_def good fin_proj : Fin 5 → Nat := fun i => rawproj(Fin, 0, i)
test_thm good fin_proj_proof : ∀ i : Fin 5, rawproj(Fin, 0, i) < 5 := unchecked (fun (i : Fin 5) => rawproj(Fin, 1, i))

/-! ## Projections out of propositions -/

test_thm good pstruct_0 : PStruct → True := fun p => rawproj(PStruct, 0, p)
test_thm good pstruct_1 : PStruct → 1 = 1 := fun p => rawproj(PStruct, 1, p)
test_def bad pdata_0 : PData → Nat := unchecked (fun (p : PData) => rawproj(PData, 0, p))
test_thm bad pdata_1 : ∀ p : PData, 0 = 0 := unchecked (fun (p : PData) => rawproj(PData, 1, p))
test_thm bad pdata_1_dependent : ∀ p : PData, rawproj(PData, 0, p) = rawproj(PData, 0, p) := unchecked (fun (p : PData) => rawproj(PData, 1, p))
test_def bad pdata_0_closed : Nat := unchecked (rawproj(PData, 0, pdata))
test_def bad pdata_0_ctor : Nat := unchecked (rawproj(PData, 0, PData.mk 3 rfl))
test_def bad pbox_bool : PBox Bool → Bool := unchecked (fun (p : PBox Bool) => rawproj(PBox, 0, p))
test_def bad pbox_param : (α : Type) → PBox α → α := unchecked (fun (α : Type) (p : PBox α) => rawproj(PBox, 0, p))
test_def bad pbox_ctor : Bool := unchecked (rawproj(PBox, 0, PBox.mk true))
test_def bad pbox_unit : PBox Unit → Unit := unchecked (fun (p : PBox Unit) => rawproj(PBox, 0, p))
/-- The field is a proof for this instance of the parameter, and the structure a proposition. -/
test_thm good psort_proof : PSort True → True := unchecked (fun (p : PSort True) => rawproj(PSort, 0, p))
test_def bad psort_data : PSort Nat → Nat := unchecked (fun (p : PSort Nat) => rawproj(PSort, 0, p))
test_def bad psort_param : (α : Sort u) → PSort α → α := unchecked (fun (α : Sort u) (p : PSort α) => rawproj(PSort, 0, p))
test_thm good psort_param_prop : ∀ (α : Prop), PSort α → α := unchecked (fun (α : Prop) (p : PSort α) => rawproj(PSort, 0, p))
test_thm good pmixed_0 : PMixed → True := unchecked (fun (p : PMixed) => rawproj(PMixed, 0, p))
test_def bad pmixed_1 : PMixed → Nat := unchecked (fun (p : PMixed) => rawproj(PMixed, 1, p))
/-- A proof field after a data field that it does not depend on. -/
test_thm good pmixed_2 : PMixed → True := unchecked (fun (p : PMixed) => rawproj(PMixed, 2, p))
test_thm bad pdep_1 : ∀ p : PDep, True := unchecked (fun (p : PDep) => rawproj(PDep, 1, p))
test_def bad pdep_0 : PDep → Nat := unchecked (fun (p : PDep) => rawproj(PDep, 0, p))
/-- `other/proj-of-prop`: the structure argument is itself ill-typed. -/
structure FalseBox : Prop where
  p : False
test_thm bad proj_ill_typed_struct : False := unchecked (rawproj(FalseBox, 0, FalseBox.mk (unchecked True.intro)))
test_thm good proj_falsebox : FalseBox → False := fun b => rawproj(FalseBox, 0, b)
/-- The proof-irrelevance half of the exploit is fine. -/
test_thm good pbox_irrel : (PBox.mk true : PBox Bool) = PBox.mk false := rfl

/-! ## Reduction -/

claim good red_0 : rawproj(S2, 0, S2.mk 3 true) = 3
claim bad red_0_wrong : rawproj(S2, 0, S2.mk 3 true) = 4
claim good red_1 : rawproj(S2, 1, S2.mk 3 true) = true
claim bad red_1_wrong : rawproj(S2, 1, S2.mk 3 true) = false
claim good red_delta : rawproj(S2, 0, s2val) = 3
claim bad red_delta_wrong : rawproj(S2, 0, s2val) = 0
claim good red_nested : rawproj(S2, 0, rawproj(Wrap, 0, wrapval)) = 5
claim bad red_nested_wrong : rawproj(S2, 0, rawproj(Wrap, 0, wrapval)) = 3
claim good red_beta : rawproj(S2, 0, (fun n => S2.mk n true) 7) = 7
claim good red_let : (let s := S2.mk 3 true; rawproj(S2, 0, s)) = 3
claim good red_rec : rawproj(S2, 0, (Nat.rec (motive := fun _ => S2) (S2.mk 1 true) (fun _ _ => S2.mk 2 false) 5)) = 2
claim bad red_rec_wrong : rawproj(S2, 0, (Nat.rec (motive := fun _ => S2) (S2.mk 1 true) (fun _ _ => S2.mk 2 false) 5)) = 1
claim good red_k : rawproj(S2, 0, (Eq.rec (motive := fun _ _ => S2) (S2.mk 3 true) (rfl : 1 = 1))) = 3
claim good red_poly : rawproj(Poly, 0, Poly.mk (5 : Nat)) = 5
claim good red_param : rawproj(S3, 0, (S3.mk true 2 rfl : S3 Bool)) = true
claim good red_projfn : ∀ s : S2, s.a = rawproj(S2, 0, s)
claim bad red_projfn_wrong : ∀ s : S2, s.a = 0
claim good red_projfn_ctor : (S2.mk 3 true).a = 3
claim bad red_stuck : ∀ s : S2, rawproj(S2, 0, s) = 0
claim good red_under_binder : ∀ n : Nat, rawproj(S2, 0, S2.mk n true) = n
claim bad red_under_binder_wrong : ∀ n : Nat, rawproj(S2, 0, S2.mk n true) = 0
claim good red_same_stuck : ∀ s : S2, rawproj(S2, 0, s) = rawproj(S2, 0, s)
claim bad red_different_fields : ∀ s : S3 Nat, rawproj(S3, 0, s) = rawproj(S3, 1, s)
claim bad red_different_structs : ∀ s t : S2, rawproj(S2, 0, s) = rawproj(S2, 0, t)
claim good red_eta : ∀ s : S2, S2.mk rawproj(S2, 0, s) rawproj(S2, 1, s) = s
claim bad red_eta_swapped : ∀ s : S3 Nat, S3.mk rawproj(S3, 1, s) rawproj(S3, 0, s) rfl = s
claim good red_eta_inside : ∀ s : S2, rawproj(S2, 0, S2.mk rawproj(S2, 0, s) true) = rawproj(S2, 0, s)
claim good red_string : rawproj(String, 0, "") = ByteArray.empty
claim good red_indexed : rawproj(Idx, 0, Idx.mk true) = true
claim good red_fin : rawproj(Fin, 0, (3 : Fin 5)) = 3
claim good red_prod : rawproj(Prod, 1, ((1 : Nat), (2 : Nat))) = 2
claim bad red_prod_wrong : rawproj(Prod, 1, ((1 : Nat), (2 : Nat))) = 1
/-- A projection of a constructor applied to too few parameters is not a redex of field `i`. -/
claim good red_param_offset : rawproj(Prod, 0, (Prod.mk (α := Nat) (β := Bool) 7 true)) = 7

/-! ## Propositions that do not look like one

A type in `Sort l` is a proposition when `l` *normalises* to zero.  `inductive` refuses such
declarations, so they are handed to the kernel directly, as in the arena's `proj-of-imax-prop`:
the dummy first type makes the block's universe check go through. -/

run_elab do
  let u := Level.param `u
  let levels : List (String × Level × List Name) := [
    ("imax_1_0", .imax (.succ .zero) .zero, []),
    ("imax_0_0", .imax .zero .zero, []),
    ("max_0_0", .max .zero .zero, []),
    ("imax_u_0", .imax u .zero, [`u]),
    ("imax_su_0", .imax (.succ u) .zero, [`u]),
    ("imax_u_imax_u_0", .imax u (.imax u .zero), [`u]) ]
  for (tag, lvl, lps) in levels do
    let dummy := Name.mkSimple s!"Dummy_{tag}"
    let x := Name.mkSimple s!"X_{tag}"
    let us := lps.map Level.param
    try
      addDecl <| .inductDecl lps 0 [
        { name := dummy, type := .sort 0, ctors := [{ name := dummy ++ `intro, type := .const dummy us }] },
        { name := x, type := .sort lvl,
          ctors := [{ name := x ++ `mk, type := .forallE `value boolE (.const x us) .default }] } ] false
    catch e =>
      IO.println s!"NOTE: the kernel refuses a structure in Sort ({lvl}): {← e.toMessageData.toString}"
      continue
    let xT := Expr.const x us
    -- the block itself is fine
    emit s!"hidden_prop_{tag}_block" .good #[] (roots := #[x])
    -- projecting its `Bool` out is not
    emit s!"hidden_prop_{tag}_proj" .bad
      #[defCI `projBool (.forallE `p xT boolE .default) (.lam `p xT (.proj x 0 (.bvar 0)) .default) lps]
      "A data projection out of a proposition whose sort is `Prop` only after normalisation."
    emit s!"hidden_prop_{tag}_proj_ctor" .bad
      #[defCI `projBool boolE (.proj x 0 (mkApp (.const (x ++ `mk) us) (boolLit true))) lps]
    -- proof irrelevance applies to it
    let a := mkApp (.const (x ++ `mk) us) (boolLit true)
    let b := mkApp (.const (x ++ `mk) us) (boolLit false)
    emit s!"hidden_prop_{tag}_irrel" .good #[thmCI `irrel (mkEqE xT a b lvl) (mkReflE xT a lvl) lps]

-- `corner-cases/proj-maybe-prop`: a structure in `Sort u`.
run_elab do
  let u := Level.param `u
  try
    addDecl <| .inductDecl [`u] 0 [
      { name := `MaybeProp, type := .sort u,
        ctors := [{ name := `MaybeProp.mk, type := .forallE `field (.const ``PUnit [u]) (.const `MaybeProp [u]) .default }] } ] false
  catch e =>
    IO.println s!"NOTE: the kernel refuses MaybeProp: {← e.toMessageData.toString}"
    return
  let mp := Expr.const `MaybeProp [u]
  emit "maybe_prop_proj" .either
    #[defCI `p (.forallE `x mp (.const ``PUnit [u]) .default) (.lam `x mp (.proj `MaybeProp 0 (.bvar 0)) .default) [`u]]
  let mp1 := Expr.const `MaybeProp [.succ .zero]
  emit "maybe_prop_proj_at_1" .good
    #[defCI `p (.forallE `x mp1 (.const ``PUnit [.succ .zero]) .default) (.lam `x mp1 (.proj `MaybeProp 0 (.bvar 0)) .default)]
  let mp0 := Expr.const `MaybeProp [.zero]
  emit "maybe_prop_proj_at_0" .good
    #[thmCI `p (.forallE `x mp0 (.const ``PUnit [.zero]) .default) (.lam `x mp0 (.proj `MaybeProp 0 (.bvar 0)) .default)]

end Proj
