import Suite.Claims

/-!
# Mutated recursors

`bad_rec_mutation T with f` takes an inductive type `T` that Lean has already checked, applies
`f : RecursorVal → RecursorVal` to its recursor, and plants the whole block (the type, its
constructors and the altered recursor) as a test that must be rejected.  A kernel that
re-derives recursors, or checks the ones it is given, rejects every one of these; a kernel that
trusts the recursor in the export accepts some of them, and a proof of `False` usually follows.

Each mutation needs its own inductive type, because planting the altered recursor replaces the
genuine one in the environment.

`bad_rec_exploit T with f proving n : ty := v` also plants a theorem `n : ty := v` that relies on
the altered recursor, so that a kernel that accepts the recursor also accepts a false theorem.
-/

open Lean Elab Command Term Meta

def mutatedBlock (ind : Name) (f : RecursorVal → RecursorVal) : CoreM (Array ConstantInfo) := do
  let .inductInfo iv ← getConstInfo ind | throwError "{ind} is not an inductive type"
  let mut cis : Array ConstantInfo := #[.inductInfo iv]
  for c in iv.ctors do
    cis := cis.push (← getConstInfo c)
  let .recInfo rv ← getConstInfo (ind ++ `rec) | throwError "{ind}.rec is not a recursor"
  cis := cis.push (.recInfo (f rv))
  return cis

def evalRecMutation (fStx : Term) : TermElabM (RecursorVal → RecursorVal) := do
  let ty := Lean.mkForall `r .default (mkConst ``RecursorVal) (mkConst ``RecursorVal)
  let e ← elabTerm fStx (some ty)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  unsafe Meta.evalExpr (RecursorVal → RecursorVal) ty e

open TSyntax.Compat in
elab descr?:(Lean.Parser.Command.plainDocComment)? "bad_rec_mutation " ind:ident " with " f:term : command =>
  liftTermElabM do
    let descrStr? ← descr?.mapM (getDocStringText ·)
    let g ← evalRecMutation f
    let cis ← mutatedBlock ind.getId g
    addTestCaseCIsCore descrStr? cis .bad

open TSyntax.Compat in
elab descr?:(Lean.Parser.Command.plainDocComment)? "bad_rec_exploit " ind:ident " with " f:term
    " proving " n:ident " : " ty:term " := " v:term : command =>
  liftTermElabM do
    let descrStr? ← descr?.mapM (getDocStringText ·)
    let g ← evalRecMutation f
    let mut cis ← mutatedBlock ind.getId g
    -- the exploit is elaborated against the genuine recursor's name; its value refers to it by name
    let tyE ← elabTerm ty none
    synthesizeSyntheticMVarsNoPostponing
    let tyE ← instantiateMVars tyE
    let vE ← elabTerm v none
    synthesizeSyntheticMVarsNoPostponing
    let vE ← instantiateMVars vE
    if tyE.hasMVar || vE.hasMVar then throwError "exploit has metavariables"
    cis := cis.push (.thmInfo { name := n.getId, levelParams := [], type := tyE, value := vE })
    addTestCaseCIsCore descrStr? cis .bad
