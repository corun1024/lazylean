import Suite.Shapes
-- shards: 6
set_option linter.unusedVariables false

/-!
# Recursors with one thing changed

A kernel derives the recursors of an inductive block itself; whatever recursor an export carries
must be the derived one, exactly.  Here every recursor of every shape in `Suite.Shapes` is exported
with one alteration at a time: the K flag, the rules (order, number, field counts, constructor
names, right-hand sides), the counts of parameters, indices, motives and minor premises, the
universe parameters, the type.  Some alterations give a recursor that is *convertible* with the
derived one (a β-redex around a right-hand side or in the type; an ill-typed proof that proof
irrelevance equates with the real one): these must be rejected as well.
-/

open Lean Meta Elab Term Gen

namespace RecRules

def foreignCtor (r : RecursorVal) : Name :=
  if r.all.contains ``Sh.Enum then ``Sh.N.z else ``Sh.Enum.a
def foreignInd (r : RecursorVal) : Name :=
  if r.all.contains ``Sh.Enum then ``Sh.N else ``Sh.Enum

def modifyRule (r : RecursorVal) (i : Nat) (f : RecursorRule → RecursorRule) : RecursorVal :=
  { r with rules := r.rules.mapIdx fun j rl => if i == j then f rl else rl }

def guardB (b : Bool) (r : RecursorVal) : Option RecursorVal := if b then some r else none

def renameBinders : Expr → Expr
  | .forallE n d b bi => .forallE (n.appendAfter "'") (renameBinders d) (renameBinders b) bi
  | .lam n d b bi => .lam (n.appendAfter "'") (renameBinders d) (renameBinders b) bi
  | e => e

def flipBinderInfo : Expr → Expr
  | .forallE n d b bi => .forallE n d (flipBinderInfo b) (if bi == .default then .implicit else .default)
  | e => e

def swapBVars01 (b : Expr) : Expr :=
  b.replace fun e => match e with
    | .bvar i => if i == 0 then some (.bvar 1) else if i == 1 then some (.bvar 0) else none
    | _ => none

/-- The alterations: a tag, the intended verdict, and the change (when it applies). -/
def mutations : List (String × Verdict × (RecursorVal → Option RecursorVal)) :=
  let n (r : RecursorVal) := r.rules.length
  [ ("k_flip", .bad, fun r => some { r with k := !r.k }),
    ("rules_reversed", .bad, fun r => guardB (n r ≥ 2) { r with rules := r.rules.reverse }),
    ("rules_drop_last", .bad, fun r => guardB (n r ≥ 1) { r with rules := r.rules.dropLast }),
    ("rules_drop_first", .bad, fun r => guardB (n r ≥ 2) { r with rules := r.rules.drop 1 }),
    ("rules_dup_last", .bad, fun r => guardB (n r ≥ 1) { r with rules := r.rules ++ r.rules.getLast?.toList }),
    ("rules_none", .bad, fun r => guardB (n r ≥ 2) { r with rules := [] }),
    ("nfields_first_plus", .bad, fun r => guardB (n r ≥ 1) (modifyRule r 0 fun rl => { rl with nfields := rl.nfields + 1 })),
    ("nfields_last_plus", .bad, fun r => guardB (n r ≥ 2) (modifyRule r (n r - 1) fun rl => { rl with nfields := rl.nfields + 1 })),
    ("nfields_minus", .bad, fun r =>
      match r.rules.findIdx? (·.nfields > 0) with
      | some i => some (modifyRule r i fun rl => { rl with nfields := rl.nfields - 1 })
      | none => none),
    ("nfields_zero", .bad, fun r =>
      match r.rules.findIdx? (·.nfields > 1) with
      | some i => some (modifyRule r i fun rl => { rl with nfields := 0 })
      | none => none),
    ("rhs_swapped", .bad, fun r =>
      match r.rules with
      | a :: b :: rest => some { r with rules := { a with rhs := b.rhs } :: { b with rhs := a.rhs } :: rest }
      | _ => none),
    ("rhs_last_from_first", .bad, fun r =>
      guardB (n r ≥ 2) (modifyRule r (n r - 1) fun rl => { rl with rhs := (r.rules.head?.map (·.rhs)).getD (.sort 0) })),
    ("ctor_swapped", .bad, fun r =>
      match r.rules with
      | a :: b :: rest => some { r with rules := { a with ctor := b.ctor } :: { b with ctor := a.ctor } :: rest }
      | _ => none),
    ("ctor_foreign", .bad, fun r => guardB (n r ≥ 1) (modifyRule r 0 fun rl => { rl with ctor := foreignCtor r })),
    ("ctor_is_type", .bad, fun r => guardB (n r ≥ 1) (modifyRule r 0 fun rl => { rl with ctor := r.all.head! })),
    ("rhs_first_beta", .bad, fun r => guardB (n r ≥ 1) (modifyRule r 0 fun rl => { rl with rhs := underLams betaWrap rl.rhs })),
    ("rhs_last_beta", .bad, fun r => guardB (n r ≥ 2) (modifyRule r (n r - 1) fun rl => { rl with rhs := underLams betaWrap rl.rhs })),
    ("rhs_outer_beta", .bad, fun r => guardB (n r ≥ 1) (modifyRule r 0 fun rl => { rl with rhs := betaWrap rl.rhs })),
    ("rhs_loose_bvar", .bad, fun r => guardB (n r ≥ 1) (modifyRule r 0 fun rl => { rl with rhs := underLams (fun _ => .bvar 1000) rl.rhs })),
    ("rhs_bvar_shifted", .bad, fun r => guardB (n r ≥ 1) (modifyRule r (n r - 1) fun rl =>
      { rl with rhs := underLams swapBVars01 rl.rhs })),
    ("rhs_sort", .bad, fun r => guardB (n r ≥ 1) (modifyRule r 0 fun rl => { rl with rhs := .sort 0 })),
    ("rhs_no_lambdas", .bad, fun r => guardB (n r ≥ 1) (modifyRule r 0 fun rl => { rl with rhs := underLams (fun _ => .sort 0) rl.rhs |>.bindingBody! })),
    ("rhs_binder_names", .good, fun r => guardB (n r ≥ 1) (modifyRule r 0 fun rl => { rl with rhs := renameBinders rl.rhs })),
    ("numParams_plus", .bad, fun r => some { r with numParams := r.numParams + 1 }),
    ("numParams_minus", .bad, fun r => guardB (r.numParams > 0) { r with numParams := r.numParams - 1 }),
    ("numIndices_plus", .bad, fun r => some { r with numIndices := r.numIndices + 1 }),
    ("numIndices_minus", .bad, fun r => guardB (r.numIndices > 0) { r with numIndices := r.numIndices - 1 }),
    ("numMotives_plus", .bad, fun r => some { r with numMotives := r.numMotives + 1 }),
    ("numMotives_zero", .bad, fun r => some { r with numMotives := 0 }),
    ("numMinors_plus", .bad, fun r => some { r with numMinors := r.numMinors + 1 }),
    ("numMinors_minus", .bad, fun r => guardB (r.numMinors > 0) { r with numMinors := r.numMinors - 1 }),
    ("params_indices_traded", .bad, fun r => guardB (r.numParams > 0) { r with numParams := r.numParams - 1, numIndices := r.numIndices + 1 }),
    ("type_beta", .bad, fun r => some { r with type := underPis betaWrap r.type }),
    ("type_outer_beta", .bad, fun r => some { r with type := betaWrap r.type }),
    ("type_sort", .bad, fun r => some { r with type := .sort 0 }),
    ("type_binder_names", .good, fun r => some { r with type := renameBinders r.type }),
    ("type_binder_info", .good, fun r => some { r with type := flipBinderInfo r.type }),
    ("sort0_to_param", .bad, fun r => some { r with levelParams := `ularge :: r.levelParams, type := r.type.replace fun e => if e == .sort 0 then some (.sort (.param `ularge)) else none }),
    ("elim_to_prop", .bad, fun r =>
      match r.levelParams with
      | l :: rest => some { r with type := r.type.instantiateLevelParams [l] [.zero] }
      | [] => none),
    ("elim_level_dropped", .bad, fun r =>
      match r.levelParams with
      | l :: rest => some { r with levelParams := rest, type := r.type.instantiateLevelParams [l] [.zero], rules := r.rules.map fun rl => { rl with rhs := rl.rhs.instantiateLevelParams [l] [.zero] } }
      | [] => none),
    ("elim_level_succ", .bad, fun r =>
      match r.levelParams with
      | l :: rest => some { r with type := r.type.instantiateLevelParams [l] [.succ (.param l)] }
      | [] => none),
    ("lparams_extra", .bad, fun r => some { r with levelParams := r.levelParams ++ [`extra] }),
    ("lparams_reversed", .bad, fun r => guardB (r.levelParams.length ≥ 2) { r with levelParams := r.levelParams.reverse }),
    ("all_foreign", .bad, fun r => some { r with all := r.all ++ [foreignInd r] }),
    ("all_dup", .bad, fun r => some { r with all := r.all ++ r.all }),
    ("is_unsafe", .good, fun r => some { r with isUnsafe := true }) ]

/-- For a recursor that eliminates into `Prop`, the right-hand side of rule `i` replaced by an
ill-typed proof of the same proposition: `@id (motive …) True.intro`.  Proof irrelevance makes it
look equal to the derived one. -/
def proofIrrelRule (r : RecursorVal) (i : Nat) : MetaM (Option RecursorVal) := do
  let some rl := r.rules[i]? | return none
  let rhs ← lambdaTelescope rl.rhs fun xs body => do
    let ty ← inferType body
    if !(← isProp ty) then return none
    let junk := mkApp2 (.const ``id [0]) ty (.const ``True.intro [])
    return some (← mkLambdaFVars xs junk)
  let some rhs := rhs | return none
  return some (modifyRule r i fun rl => { rl with rhs })

run_elab do
  for ind in Sh.all do
    let block ← blockOf ind
    let recs := block.filterMap fun | .recInfo r => some r | _ => none
    for r in recs do
      let rtag := Sh.tag r.name
      let put (r' : RecursorVal) : Array ConstantInfo :=
        block.map fun ci => if ci.name == r.name then .recInfo r' else ci
      emit s!"{rtag}_unchanged" .good block (roots := #[ind])
      for (tag, verdict, f) in mutations do
        if let some r' := f r then
          emit s!"{rtag}_{tag}" verdict (put r') (roots := #[ind])
            (descr := s!"`{r.name}` with one alteration: {tag}.")
      for i in (if r.rules.length > 1 then [0, r.rules.length - 1] else [0]) do
        if true then
          if let some r' ← proofIrrelRule r i then
            emit s!"{rtag}_rhs_proof_irrel_{i}" .bad (put r') (roots := #[ind])
              (descr := s!"Rule {i} of `{r.name}` replaced by an ill-typed proof of the same proposition.")
    -- an extra recursor in the block that no inductive type derives
    if let some r := recs[0]? then
      let rogue := ConstantInfo.recInfo { r with name := ind ++ `rogue }
      emit s!"{Sh.tag ind}_extra_rec_copy" .bad (block.push rogue) (roots := #[ind])
      let rogue2 := ConstantInfo.recInfo { r with name := `rogue, type := .const ``Sh.PFalse [], levelParams := [], numParams := 0, numIndices := 0, numMotives := 0, numMinors := 0, rules := [], k := false }
      emit s!"{Sh.tag ind}_extra_rec_false" .bad (block.push rogue2) (roots := #[ind])

/-! ## A forged recursor together with the false theorem it gives -/

inductive B2 : Type | t | f
inductive P2 : Prop | a | b

run_elab do
  -- two rules exchanged: `B2.rec 0 1 t` computes `1`
  let block ← blockOf ``B2
  let swapped := block.map fun
    | .recInfo r => match r.rules with
      | [a, b] => .recInfo { r with rules := [{ a with rhs := b.rhs }, { b with rhs := a.rhs }] }
      | _ => .recInfo r
    | ci => ci
  let lhs ← el `(B2.rec (motive := fun _ => Nat) 0 1 B2.t)
  emit "exploit_rhs_swapped" .bad (swapped.push (thmCI `boom (mkEqE natE lhs (nlit 1)) (mkReflE natE lhs)))
  emit "exploit_rhs_swapped_control" .good (block.push (thmCI `fine (mkEqE natE lhs (nlit 0)) (mkReflE natE lhs)))
  -- the K flag on a type with two constructors
  let kLie := block.map fun | .recInfo r => .recInfo { r with k := true } | ci => ci
  let lhs ← el `(fun (x : B2) => B2.rec (motive := fun _ => Nat) 0 1 x)
  let rhs ← el `(fun (x : B2) => (0 : Nat))
  let fty ← el `(B2 → Nat)
  emit "exploit_k_lie" .bad (kLie.push (thmCI `boom (mkEqE fty lhs rhs) (mkReflE fty lhs)))

end RecRules
