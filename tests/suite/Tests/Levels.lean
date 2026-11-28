import Suite.Claims
-- shards: 6
set_option linter.unusedVariables false

/-!
# Universe levels

* equivalence of level expressions (`max`/`imax` normalisation), decided on a systematic set of
  pairs and observed in several places a kernel compares sorts;
* the number of levels a constant is applied to;
* level parameters that are not declared, or declared twice;
* instantiation of level parameters (`C.{l}` against the unfolded body).

The tests in this file depend on nothing: no prelude is exported with them.
-/

open Lean Gen

namespace Levels

def u : Level := .param `u
def v : Level := .param `v

/-- The value of a level under an assignment of its parameters. -/
def eval (σ : Name → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval σ l + 1
  | .max a b => Nat.max (eval σ a) (eval σ b)
  | .imax a b => if eval σ b == 0 then 0 else Nat.max (eval σ a) (eval σ b)
  | .param n => σ n
  | .mvar _ => 0

def assignments : List (Name → Nat) :=
  (List.range 3).flatMap fun a => (List.range 3).map fun b => fun n => if n == `u then a else b

/-- On how many of the nine assignments two levels agree. -/
def agreement (a b : Level) : Nat :=
  (assignments.filter fun σ => eval σ a == eval σ b).length

def atoms : List Level := [.zero, .succ .zero, u, v]
def depth1 : List Level :=
  atoms ++ atoms.map .succ ++
  (atoms.flatMap fun a => atoms.map fun b => Level.max a b) ++
  (atoms.flatMap fun a => atoms.map fun b => Level.imax a b)

/-- Deeper levels around the known trouble spots: successors of `imax`, nested `imax`. -/
def deep : List Level := [
  .succ (.imax u v), .imax (.succ u) (.succ v), .max (.succ u) (.succ v), .succ (.max u v),
  .imax u (.succ v), .max u (.succ v), .imax (.imax u v) v, .imax v (.imax u v),
  .imax u (.imax u v), .imax u (.imax v u), .imax (.max u v) v, .max (.imax u v) v,
  .max (.imax u v) u, .max u (.imax u v), .imax u (.max u v), .imax u (.max v (.succ .zero)),
  .succ (.imax .zero v), .imax .zero v, .imax (.succ .zero) v, .max (.succ .zero) v,
  .imax (.succ .zero) (.imax (.succ .zero) v), .succ (.succ (.imax u v)),
  .max (.succ (.imax u v)) (.imax u v), .imax (.succ (.imax u v)) (.imax u v),
  .imax (.succ u) v, .max (.succ u) v, .imax (.imax u u) u, .max (.max u v) (.max v u),
  .max u (.max v u), .imax u (.succ (.imax u v)), .max u (.succ (.imax u v)),
  .succ (.max u (.imax u v)), .imax (.succ (.succ .zero)) (.imax u (.succ .zero)),
  .max (.succ (.succ .zero)) u, .imax v (.succ u), .imax (.imax v u) (.imax u v),
  .max (.imax v u) (.imax u v), .imax (.max u (.succ .zero)) v, .imax (.imax u (.succ .zero)) v ]

def tagOf : Level → String
  | .zero => "0"
  | .succ l => "S" ++ tagOf l
  | .max a b => "M" ++ tagOf a ++ tagOf b ++ "e"
  | .imax a b => "I" ++ tagOf a ++ tagOf b ++ "e"
  | .param n => "p" ++ n.toString
  | .mvar _ => "?"

/-- The pairs worth a test: all that are equal for every assignment, all that Lean's
normalisation identifies, and of the others those that agree on most assignments (plus a regular
sample of the rest). -/
def pairs : List (Level × Level) := Id.run do
  let all := (depth1 ++ deep).eraseDups.toArray
  let mut out := #[]
  let mut k := 0
  for i in [0:all.size] do
    for j in [i+1:all.size] do
      let a := all[i]!
      let b := all[j]!
      if a == b then continue
      let agree := agreement a b
      k := k + 1
      if agree == 9 || a.isEquiv b || (agree ≥ 7 && k % 3 == 0) || k % 41 == 0 then
        out := out.push (a, b)
  return out.toList

def verdictOf (a b : Level) : Verdict :=
  if a.isEquiv b then .good
  else if agreement a b == 9 then .either   -- equal, but not found equal by Lean's normalisation
  else .bad

def lps (es : List Expr) : List Name := levelParamsOf es

run_elab do
  let mut i := 0
  for (a, b) in pairs do
    i := i + 1
    let verdict := verdictOf a b
    let name := s!"{tagOf a}__{tagOf b}"
    let descr := s!"{a} against {b}"
    -- (1) a sort against the declared type
    let ty := Expr.sort (.succ b)
    let val := Expr.sort a
    emit s!"sort_{name}" verdict #[defCI `t ty val (lps [ty, val])] descr
    -- (2) the same the other way round
    if i % 2 == 0 then
      let ty := Expr.sort (.succ a)
      let val := Expr.sort b
      emit s!"sortrev_{name}" verdict #[defCI `t ty val (lps [ty, val])] descr
    -- (3) in the domain of a binder: `fun (α : Sort b) (x : α) => x : (α : Sort a) → α → α`
    let ty := Expr.forallE `α (.sort a) (.forallE `x (.bvar 0) (.bvar 1) .default) .default
    let val := Expr.lam `α (.sort b) (.lam `x (.bvar 0) (.bvar 0) .default) .default
    emit s!"binder_{name}" verdict #[defCI `t ty val (lps [ty, val])] descr
    -- (4) through a universe-polymorphic constant that is unfolded: `Lift.{b} := Sort b`
    if i % 2 == 1 then
      let w := Level.param `w
      let lift := defCI `Lift (.sort (.succ w)) (.sort w) [`w]
      let ty := Expr.const `Lift [.succ b]
      let val := Expr.sort a
      emit s!"unfold_{name}" verdict #[lift, defCI `t ty val (lps [ty, val])] descr
    -- (5) through a constant that is not unfolded: two instances of an axiom
    if i % 3 == 0 then
      let w := Level.param `w
      let ax := axiomCI `Ax (.sort (.succ w)) [`w]
      let idT := defCI `IdT (.forallE `α (.sort (.succ (.succ w))) (.sort (.succ (.succ w))) .default)
        (.lam `α (.sort (.succ (.succ w))) (.bvar 0) .default) [`w]
      -- `t : Ax.{b} → Ax.{b} := fun (x : Ax.{a}) => x`
      let ty := Expr.forallE `x (.const `Ax [b]) (.const `Ax [b]) .default
      let val := Expr.lam `x (.const `Ax [a]) (.bvar 0) .default
      emit s!"const_{name}" verdict #[ax, idT, defCI `t ty val (lps [ty, val])] descr

/-! ## Instantiating level parameters -/

def Fam.{w} : Sort (max 1 (w + 1)) := Prop → Sort w
set_option linter.checkUnivs false in
def Two.{a, b} : Sort (max a b + 2) := Sort (max a b + 1)
def Swap.{a, b} : Sort (max (a + 1) (b + 1)) := Sort a → Sort b

test_def good inst_fam_0 : Fam.{0} := fun (_ : Prop) => ∀ p : Prop, p
test_def good inst_fam_1 : Fam.{1} := fun (_ : Prop) => Prop
test_def bad inst_fam_0_from_1 : Fam.{0} := unchecked (fun (_ : Prop) => Prop)
test_def bad inst_fam_1_from_2 : Fam.{1} := unchecked (fun (_ : Prop) => Type)
test_def good inst_fam_2 : Fam.{2} := fun (_ : Prop) => Type
/-- `Fam.{1}` and `Fam.{0}` have the same body under environments that differ only in the level. -/
test_def bad inst_fam_lower : Fam.{0} := unchecked ((fun (_ : Prop) => Prop : Fam.{1}))
test_def bad inst_fam_raise : Fam.{1} := unchecked ((fun (_ : Prop) => ∀ p : Prop, p : Fam.{0}))
test_def good inst_fam_param : Fam.{u+1} := fun (_ : Prop) => Sort u
test_def bad inst_fam_param_wrong : Fam.{u} := unchecked (fun (_ : Prop) => Sort u)
test_def good inst_fam_imax : Fam.{imax u 0} := fun (_ : Prop) => ∀ p : Prop, p
test_def good inst_fam_imax_one : Fam.{imax 0 1} := fun (_ : Prop) => Prop
test_def bad inst_fam_imax_wrong : Fam.{imax 1 0} := unchecked (fun (_ : Prop) => Prop)
test_def good inst_two : Two.{0, 1} := Type
test_def good inst_two_swapped : Two.{1, 0} := Type
test_def bad inst_two_wrong : Two.{0, 0} := unchecked Type
test_def good inst_two_same : Two.{u, u} := Sort u
test_def good inst_two_param : Two.{u, v} := Sort (max v u)
test_def bad inst_two_param_wrong : Two.{u, v} := unchecked (Sort u)
test_def good inst_swap : Swap.{1, 2} := fun (_ : Type) => Type
test_def bad inst_swap_wrong : Swap.{2, 1} := unchecked (fun (_ : Type) => Type)
test_def good inst_swap_param : Swap.{u, v} := fun (_ : Sort u) => PUnit.{v}
test_def bad inst_swap_param_wrong : Swap.{u, v} := unchecked (fun (_ : Sort u) => PUnit.{u})
test_def bad inst_swap_param_wrong2 : Swap.{u, v} := unchecked (fun (_ : Sort v) => PUnit.{v})
/-- Parameters are substituted simultaneously, not one after the other. -/
test_def good inst_simultaneous : Swap.{v, u} := fun (_ : Sort v) => PUnit.{u}
test_def bad inst_simultaneous_wrong : Swap.{v, u} := unchecked (fun (_ : Sort u) => PUnit.{v})

/-- The arena's `closure-level-subst`: two instances of a constant compared through a third
definition. -/
def FalseTy : Prop := ∀ P : Prop, P
def TrueTy : Prop := ∀ P : Prop, P → P
theorem trueProof : TrueTy := fun _ p => p
def A : Type := Prop → Prop → Prop
def seed : A := fun x _ => x
def Family.{w} : Sort (max 1 (w + 1)) := A → Sort w
def goodFam : Family.{1} := fun _ => A
test_def bad closure_level_subst : Family.{0} := unchecked goodFam
test_def good closure_level_same : Family.{1} := goodFam
test_def good closure_level_imax : Family.{imax 0 1} := goodFam
test_def bad closure_level_imax_wrong : Family.{imax 1 0} := unchecked goodFam

/-! ## The number of levels a constant is given -/

def c0 : Prop := ∀ p : Prop, p → p
def c1.{w} : Sort (w + 2) := Sort (w + 1)
set_option linter.checkUnivs false in
def c2.{a, b} : Sort (max a b + 2) := Sort (max a b + 1)
theorem th0 : ∀ p : Prop, p → p := fun _ h => h
theorem th1.{w} : ∀ (α : Sort w) (p : Prop), p → p := fun _ _ h => h
axiom ax0 : Prop
axiom ax1.{w} : Sort (w + 1)
opaque op0 : Prop
opaque op1.{w} : Sort (w + 2)
inductive I0 : Type | mk
inductive I1.{w} : Sort (max 1 w) | mk
inductive I2.{a, b} (α : Sort a) (β : Sort b) : Sort (max 1 a b) | mk (x : α) (y : β)

run_elab do
  let targets : List Name := [`Levels.c0, `Levels.c1, `Levels.c2, `Levels.th0, `Levels.th1,
    `Levels.ax0, `Levels.ax1, `Levels.op0, `Levels.op1, `Levels.I0, `Levels.I0.mk, `Levels.I0.rec,
    `Levels.I1, `Levels.I1.mk, `Levels.I1.rec, `Levels.I2, `Levels.I2.mk, `Levels.I2.rec,
    ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Eq, ``Eq.refl, ``Eq.rec, ``PUnit, ``Nat, ``Nat.zero]
  let extraLevels : List Level := [.zero, .succ .zero, .param `z]
  for n in targets do
    let ci ← getConstInfo n
    let np := ci.levelParams.length
    let t := n.toString.replace "." "_"
    let base : List Level := ci.levelParams.map fun _ => Level.succ .zero
    let mut variants : List (String × List Level) := []
    variants := variants ++ [("more", base ++ [.zero]), ("more2", base ++ [.zero, .succ .zero])]
    if np > 0 then variants := variants ++ [("fewer", base.dropLast), ("none", [])]
    if np > 1 then variants := variants ++ [("one", [.zero])]
    for (vn, us) in variants do
      let c := Expr.const n us
      -- what the type would be if missing levels were ignored or extra ones dropped
      let fill := (us ++ base).take np
      let cty := ci.type.instantiateLevelParams ci.levelParams fill
      -- (a) the constant itself as a value
      emit s!"arity_{t}_{vn}_value" .bad #[defCI `t cty c]
        s!"`{n}` takes {np} universe levels and is given {us.length}."
      -- (b) in an argument that is thrown away
      let ty := Expr.sort 1
      let val := mkApp (.lam `x cty (.sort 0) .default) c
      emit s!"arity_{t}_{vn}_discarded" .bad #[defCI `t ty val]
      -- (c) under a binder, in the type of a variable that is never used
      let ty2 := Expr.sort 1
      let val2 := Expr.letE `x cty c (.sort 0) false
      emit s!"arity_{t}_{vn}_let" .bad #[defCI `t ty2 val2]
    -- the right number is fine
    let c := Expr.const n base
    let cty := ci.type.instantiateLevelParams ci.levelParams base
    emit s!"arity_{t}_exact" .good #[defCI `t cty c]

/-! ## Level parameters that are not declared, or declared twice -/

run_elab do
  let z := Level.param `z
  let w := Level.param `w
  -- kind × where the undeclared parameter occurs
  let mk (kind : String) (n : Name) (ty val : Expr) (lps : List Name) : ConstantInfo :=
    match kind with
    | "def" => defCI n ty val lps
    | "thm" => thmCI n ty val lps
    | "opaque" => opaqueCI n ty val lps
    | _ => axiomCI n ty lps
  for kind in ["def", "thm", "opaque", "axiom"] do
    -- data: `Sort z : Sort (z+1)`;  for theorems: `∀ (α : Sort z), α → α`, a proposition
    let (ty, val) :=
      if kind == "thm" then
        (Expr.forallE `p (.sort 0) (.forallE `α (.sort z) (.forallE `h (.bvar 1) (.bvar 2) .default) .default) .default,
         Expr.lam `p (.sort 0) (.lam `α (.sort z) (.lam `h (.bvar 1) (.bvar 0) .default) .default) .default)
      else (Expr.sort (.succ z), Expr.sort z)
    emit s!"undeclared_{kind}_both" .bad #[mk kind `t ty val []]
      "A universe parameter that the declaration does not declare."
    emit s!"undeclared_{kind}_other_declared" .bad #[mk kind `t ty val [`w]]
    emit s!"declared_{kind}" .good #[mk kind `t ty val [`z]]
    emit s!"declared_{kind}_unused_extra" .good #[mk kind `t ty val [`w, `z]]
    emit s!"duplicate_{kind}" .bad #[mk kind `t ty val [`z, `z]]
      "The same universe parameter declared twice."
    emit s!"duplicate_{kind}_unused" .bad #[mk kind `t ty val [`z, `w, `w]]
    if kind != "axiom" && kind != "thm" then
      -- only in the value: `(fun (α : Sort z) => Prop) PUnit.{z}`-like, type is closed
      let val2 := mkApp (.lam `α (.sort (.succ z)) (.sort 0) .default) (.sort z)
      emit s!"undeclared_{kind}_value_only" .bad #[mk kind `t (.sort 1) val2 []]
      emit s!"declared_{kind}_value_only" .good #[mk kind `t (.sort 1) val2 [`z]]
      -- only in the type: `(fun (α : Sort (z+1)) => Type) (Sort z)` as type of `Prop`
      let ty3 := mkApp (.lam `α (.sort (.succ z)) (.sort 1) .default) (.sort z)
      emit s!"undeclared_{kind}_type_only" .bad #[mk kind `t ty3 (.sort 0) []]
      emit s!"declared_{kind}_type_only" .good #[mk kind `t ty3 (.sort 0) [`z]]
  -- a later declaration that does declare the parameter must not rescue an earlier one
  let bad := defCI `U (.sort (.succ z)) (.sort z) []
  let user := defCI `P (.sort (.succ (.succ z))) (.sort (.succ z)) [`z]
  emit "undeclared_then_declared_later" .bad #[bad, user] (roots := #[`U, `P])
  -- an instantiation that mentions an undeclared parameter
  let lift := defCI `Lift (.sort (.succ (.succ w))) (.sort (.succ w)) [`w]
  emit "undeclared_in_const_levels" .bad #[lift, defCI `t (.sort (.succ (.succ z))) (.const `Lift [z]) []]
  emit "declared_in_const_levels" .good #[lift, defCI `t (.sort (.succ (.succ z))) (.const `Lift [z]) [`z]]

/-! ## Inductive types -/

run_elab do
  -- the block of `I1.{w}` with its parameter list altered
  let block ← blockOf `Levels.I1
  let setLps (f : ConstantInfo → Bool) (lps : List Name → List Name) (ci : ConstantInfo) : ConstantInfo :=
    if !f ci then ci else
    match ci with
    | .inductInfo v => .inductInfo { v with levelParams := lps v.levelParams }
    | .ctorInfo v => .ctorInfo { v with levelParams := lps v.levelParams }
    | .recInfo v => .recInfo { v with levelParams := lps v.levelParams }
    | ci => ci
  let isInd : ConstantInfo → Bool | .inductInfo _ => true | _ => false
  let isCtor : ConstantInfo → Bool | .ctorInfo _ => true | _ => false
  let isRec : ConstantInfo → Bool | .recInfo _ => true | _ => false
  let any : ConstantInfo → Bool := fun _ => true
  let cases : List (String × (ConstantInfo → Bool) × (List Name → List Name) × Verdict) := [
    ("all_none", any, fun _ => [], .bad),
    ("ind_none", isInd, fun _ => [], .bad),
    ("ctor_none", isCtor, fun _ => [], .bad),
    ("rec_none", isRec, fun _ => [], .bad),
    ("rec_drop_last", isRec, fun l => l.dropLast, .bad),
    ("rec_drop_first", isRec, fun l => l.drop 1, .bad),
    ("rec_swap", isRec, fun l => l.reverse, .bad),
    ("all_dup", any, fun l => l ++ l, .bad),
    ("ind_dup", isInd, fun l => l ++ l, .bad),
    ("ind_extra", isInd, fun l => l ++ [`extra], .bad),
    ("ctor_extra", isCtor, fun l => l ++ [`extra], .bad),
    ("rec_extra", isRec, fun l => l ++ [`extra], .bad),
    ("ctor_renamed", isCtor, fun _ => [`other], .bad),
    ("unchanged", any, id, .good) ]
  for (tag, f, g, verdict) in cases do
    emit s!"ind_lparams_{tag}" verdict (block.map (setLps f g)) (roots := #[`Levels.I1])

end Levels
