import Suite.Shapes
-- shards: 6
set_option linter.unusedVariables false

/-!
# Inductive blocks whose metadata lies

An export states, next to the types of an inductive block, a good deal that a kernel could
compute: the numbers of parameters, indices and fields, which block a type or constructor belongs
to, whether the type is recursive, reflexive, nested.  A kernel that believes any of it without
checking can be led astray (`ctor-num-fields`, `inductive-forged-all`, `orphan-ctor` in the arena).
Here every shape in `Suite.Shapes` is exported with one such statement altered at a time.
-/

open Lean Meta Elab Term Gen

namespace Forged

def foreignInd (v : InductiveVal) : Name :=
  if v.all.contains ``Sh.Enum then ``Sh.N else ``Sh.Enum
def foreignCtor (v : InductiveVal) : Name :=
  if v.all.contains ``Sh.Enum then ``Sh.N.z else ``Sh.Enum.a

def guardB {α} (b : Bool) (r : α) : Option α := if b then some r else none

/-
Lean's kernel is handed the types and constructors of a block and the number of parameters; it
computes the rest (indices, recursiveness, nesting, the recursors) and what the export says about
those is not consulted: the alterations marked `good` are accepted.  They are kept: a checker that
*uses* the stated value goes wrong later (see the uses at the end of this file).
-/
def indMutations : List (String × Verdict × (InductiveVal → Option InductiveVal)) := [
  ("numParams_plus", .bad, fun v => some { v with numParams := v.numParams + 1 }),
  ("numParams_minus", .bad, fun v => guardB (v.numParams > 0) { v with numParams := v.numParams - 1 }),
  ("numIndices_plus", .good, fun v => some { v with numIndices := v.numIndices + 1 }),
  ("numIndices_minus", .good, fun v => guardB (v.numIndices > 0) { v with numIndices := v.numIndices - 1 }),
  ("params_to_indices", .bad, fun v => guardB (v.numParams > 0) { v with numParams := v.numParams - 1, numIndices := v.numIndices + 1 }),
  ("indices_to_params", .bad, fun v => guardB (v.numIndices > 0) { v with numParams := v.numParams + 1, numIndices := v.numIndices - 1 }),
  ("isRec_flip", .good, fun v => some { v with isRec := !v.isRec }),
  ("isReflexive_flip", .good, fun v => some { v with isReflexive := !v.isReflexive }),
  ("isUnsafe", .bad, fun v => some { v with isUnsafe := true }),
  ("numNested_plus", .good, fun v => some { v with numNested := v.numNested + 1 }),
  ("numNested_minus", .good, fun v => guardB (v.numNested > 0) { v with numNested := v.numNested - 1 }),
  ("all_foreign_first", .bad, fun v => some { v with all := ``Sh.PFalse :: v.all.filter (· != ``Sh.PFalse) |>.append (if v.all.contains ``Sh.PFalse then [``Sh.PTrue] else []) }),
  ("all_foreign_last", .bad, fun v => some { v with all := v.all ++ [foreignInd v] }),
  ("all_dup", .bad, fun v => some { v with all := v.all ++ v.all }),
  ("all_reversed", .bad, fun v => guardB (v.all.length ≥ 2) { v with all := v.all.reverse }),
  ("ctors_reversed", .bad, fun v => guardB (v.ctors.length ≥ 2) { v with ctors := v.ctors.reverse }),
  ("ctors_drop_last", .bad, fun v => guardB (v.ctors.length ≥ 1) { v with ctors := v.ctors.dropLast }),
  ("ctors_foreign", .bad, fun v => some { v with ctors := v.ctors ++ [foreignCtor v] }),
  ("ctors_dup", .bad, fun v => guardB (v.ctors.length ≥ 1) { v with ctors := v.ctors ++ v.ctors.getLast?.toList }),
  ("type_beta", .good, fun v => some { v with type := underPis betaWrap v.type }),
  ("type_sort_changed", .bad, fun v => some { v with type := underPis (fun e => match e with | .sort (.succ l) => .sort l | e => .sort (.succ e.sortLevel!)) v.type }),
  ("lparams_extra", .bad, fun v => some { v with levelParams := v.levelParams ++ [`extra] }) ]

def ctorMutations : List (String × Verdict × (InductiveVal → ConstructorVal → Option ConstructorVal)) := [
  ("numParams_plus", .bad, fun _ c => some { c with numParams := c.numParams + 1 }),
  ("numParams_minus", .bad, fun _ c => guardB (c.numParams > 0) { c with numParams := c.numParams - 1 }),
  ("numFields_plus", .bad, fun _ c => some { c with numFields := c.numFields + 1 }),
  ("numFields_minus", .bad, fun _ c => guardB (c.numFields > 0) { c with numFields := c.numFields - 1 }),
  ("numFields_zero", .bad, fun _ c => guardB (c.numFields > 1) { c with numFields := 0 }),
  ("fields_to_params", .bad, fun _ c => guardB (c.numFields > 0) { c with numFields := c.numFields - 1, numParams := c.numParams + 1 }),
  ("cidx_plus", .bad, fun _ c => some { c with cidx := c.cidx + 1 }),
  ("cidx_big", .bad, fun _ c => some { c with cidx := 4294967296 + c.cidx }),
  ("induct_foreign", .bad, fun v c => some { c with induct := foreignInd v }),
  ("induct_unknown", .bad, fun _ c => some { c with induct := `Sh.NoSuchType }),
  ("isUnsafe", .good, fun _ c => some { c with isUnsafe := true }),
  ("type_beta", .bad, fun _ c => some { c with type := underPis betaWrap c.type }),
  ("type_result_foreign", .bad, fun v c => some { c with type := underPis (fun _ => .const ``Sh.PFalse []) c.type }),
  ("lparams_extra", .bad, fun _ c => some { c with levelParams := c.levelParams ++ [`extra] }),
  ("extra_field", .bad, fun _ c => some { c with type := .forallE `extra (.const ``Sh.Enum []) (c.type.liftLooseBVars 0 1) .default }),
  ("extra_field_counted", .bad, fun _ c => guardB (c.numParams == 0)
      { c with numFields := c.numFields + 1, type := .forallE `extra (.const ``Sh.Enum []) (c.type.liftLooseBVars 0 1) .default }) ]

run_elab do
  for ind in Sh.all do
    let block ← blockOf ind
    let inds := block.filterMap fun | .inductInfo v => some v | _ => none
    for v in inds do
      let itag := if inds.size == 1 then Sh.tag ind else s!"{Sh.tag ind}_{Sh.tag v.name}"
      for (tag, verdict, f) in indMutations do
        if let some v' := f v then
          let cis := block.map fun ci => if ci.name == v.name then .inductInfo v' else ci
          emit s!"{itag}_ind_{tag}" verdict cis (roots := #[v.name])
            (descr := s!"`{v.name}` with one alteration: {tag}.")
      let ctors := block.filterMap fun | .ctorInfo c => if c.induct == v.name then some c else none | _ => none
      for c in ctors do
        if c.cidx != 0 && c.cidx + 1 != ctors.size then continue
        for (tag, verdict, f) in ctorMutations do
          if let some c' := f v c then
            let cis := block.map fun ci => if ci.name == c.name then .ctorInfo c' else ci
            emit s!"{itag}_ctor{c.cidx}_{tag}" verdict cis (roots := #[v.name])
              (descr := s!"`{c.name}` with one alteration: {tag}.")
      -- a constructor's type exchanged with another's
      if let (some c0, some c1) := (ctors[0]?, ctors[1]?) then
       if c0.type != c1.type then
        let cis := block.map fun ci =>
          if ci.name == c0.name then .ctorInfo { c0 with type := c1.type, numFields := c1.numFields }
          else if ci.name == c1.name then .ctorInfo { c1 with type := c0.type, numFields := c0.numFields } else ci
        emit s!"{itag}_ctors_types_swapped" .bad cis (roots := #[v.name])

/-! ## Forged blocks with the false theorem they give -/

inductive Wrap : Type | mk (b : Bool)

run_elab do
  -- `ctor-num-fields`: a wrapper declared to have no fields looks unit-like
  let block ← blockOf ``Wrap
  let lie := block.map fun | .ctorInfo c => .ctorInfo { c with numFields := 0 } | ci => ci
  let ty ← el `(Wrap)
  let a ← el `(Wrap.mk true)
  let b ← el `(Wrap.mk false)
  emit "exploit_numFields_unit_like" .bad (lie.push (thmCI `boom (mkEqE ty a b) (mkReflE ty a)))
  emit "exploit_numFields_control" .bad (block.push (thmCI `boom (mkEqE ty a b) (mkReflE ty a)))
  -- `inductive-forged-all`: a block that claims to belong to an existing type
  let fake := ConstantInfo.inductInfo { name := `Fake, levelParams := [], type := .sort 0, numParams := 0, numIndices := 0, all := [``Sh.PFalse, `Fake], ctors := [`Fake.mk], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
  let fakeMk := ConstantInfo.ctorInfo { name := `Fake.mk, levelParams := [], type := .const ``Sh.PFalse [], induct := `Fake, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
  emit "exploit_forged_all" .bad #[fake, fakeMk, thmCI `boom (.const ``Sh.PFalse []) (.const `Fake.mk [])]
  let fake2 := ConstantInfo.inductInfo { name := `Fake, levelParams := [], type := .sort 0, numParams := 0, numIndices := 0, all := [`Fake], ctors := [`Fake.mk], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
  emit "exploit_ctor_wrong_result" .bad #[fake2, fakeMk, thmCI `boom (.const ``Sh.PFalse []) (.const `Fake.mk [])]
  -- `orphan-ctor`: a constructor that names an existing type which does not list it
  let orphan := ConstantInfo.ctorInfo { name := `rogue, levelParams := [], type := .const ``Sh.PFalse [], induct := ``Sh.PFalse, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
  emit "exploit_orphan_ctor" .bad #[orphan, thmCI `boom (.const ``Sh.PFalse []) (.const `rogue [])]

end Forged

/-! ## Statements Lean ignores, with a use that depends on the truth

`isRec`, `numIndices` and the like decide whether a type is structure-like (projections, η).  Lean
computes them; a checker that reads them from the export answers differently here. -/

namespace Forged

structure Pair where
  a : Nat
  b : Bool
inductive RecS : Type | mk (n : Nat) (f : Nat → RecS)
inductive Idx1 : Nat → Type | mk : Idx1 0
inductive IdxF : Nat → Type | mk (b : Bool) : IdxF 0
inductive One : Type | mk

run_elab do
  let lie (ind : Name) (f : InductiveVal → InductiveVal) : MetaM (Array ConstantInfo) := do
    return (← blockOf ind).map fun | .inductInfo v => .inductInfo (f v) | ci => ci
  let thm (stx : TermElabM Term) : TermElabM ConstantInfo := do
    let stmt ← el stx
    return thmCI `use stmt (← reflProof stmt)
  let pairEta ← thm `(∀ p : Pair, Pair.mk p.a p.b = p)
  let pairProj ← thm `(∀ p : Pair, rawproj(Pair, 0, p) = p.a)
  let recEta ← thm `(∀ x : RecS, RecS.mk (RecS.rec (motive := fun _ => Nat) (fun n _ _ => n) x) (RecS.rec (motive := fun _ => Nat → RecS) (fun _ f _ => f) x) = x)
  let recProj ← thm `(∀ x : RecS, rawproj(RecS, 0, x) = rawproj(RecS, 0, x))
  let idxUnit ← thm `(∀ a b : Idx1 0, a = b)
  let idxProj ← thm `(∀ x : IdxF 0, rawproj(IdxF, 0, x) = rawproj(IdxF, 0, x))
  let oneUnit ← thm `(∀ a b : One, a = b)
  let cases : List (String × Verdict × Name × (InductiveVal → InductiveVal) × ConstantInfo) := [
    ("pair_eta_true", .good, ``Pair, id, pairEta),
    ("pair_eta_isRec_lie", .good, ``Pair, fun v => { v with isRec := true }, pairEta),
    ("pair_eta_numIndices_lie", .good, ``Pair, fun v => { v with numIndices := 1 }, pairEta),
    ("pair_proj_true", .good, ``Pair, id, pairProj),
    ("pair_proj_isRec_lie", .good, ``Pair, fun v => { v with isRec := true }, pairProj),
    ("pair_proj_numIndices_lie", .good, ``Pair, fun v => { v with numIndices := 1 }, pairProj),
    ("pair_proj_numNested_lie", .good, ``Pair, fun v => { v with numNested := 1 }, pairProj),
    ("recs_eta_true", .bad, ``RecS, id, recEta),
    ("recs_eta_isRec_lie", .bad, ``RecS, fun v => { v with isRec := false }, recEta),
    ("recs_proj_true", .good, ``RecS, id, recProj),
    ("recs_proj_isRec_lie", .good, ``RecS, fun v => { v with isRec := false }, recProj),
    ("idx_unit_true", .bad, ``Idx1, id, idxUnit),
    ("idx_unit_numIndices_lie", .bad, ``Idx1, fun v => { v with numIndices := 0 }, idxUnit),
    ("idx_proj_true", .good, ``IdxF, id, idxProj),
    ("idx_proj_numIndices_lie", .good, ``IdxF, fun v => { v with numIndices := 0 }, idxProj),
    ("one_unit_true", .good, ``One, id, oneUnit),
    ("one_unit_isRec_lie", .good, ``One, fun v => { v with isRec := true }, oneUnit),
    ("one_unit_numIndices_lie", .good, ``One, fun v => { v with numIndices := 1 }, oneUnit),
    ("one_unit_isReflexive_lie", .good, ``One, fun v => { v with isReflexive := true }, oneUnit) ]
  for (name, verdict, ind, f, use) in cases do
    emit s!"use_{name}" verdict ((← lie ind f).push use)

end Forged
