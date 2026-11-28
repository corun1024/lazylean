import Suite.Meta

/-!
# Programmatic test generation

The commands of `Suite.Meta` introduce one test per command.  The helpers here are for *families*
of tests produced by a loop: `Gen.emit name verdict constants` plants the given constants in a
scratch copy of the environment (nothing checks them, and the environment is restored afterwards,
so a family can alter the same inductive type over and over), and exports the last of them,
with everything it depends on, to `$OUT/<verdict>/<name>.ndjson`.

The verdict is the *intended* one: `good` (must be accepted), `bad` (must be rejected) or `either`
(a kernel may answer either way, but must answer).  The runner asks Lean's own kernel for its
verdict on every export and reports an intended verdict that Lean does not confirm as a broken
test.  `overrides.txt` (next to the lakefile) can correct or drop individual generated tests by
name, with the reason next to it, without touching the generator.
-/

open Lean Meta Elab Term Command

namespace Gen

inductive Verdict where
  | good | bad | either | drop
  deriving BEq, Repr, Inhabited

def Verdict.dir : Verdict → String
  | .good => "good" | .bad => "bad" | .either => "either" | .drop => "drop"

def Verdict.ofString? : String → Option Verdict
  | "good" => some .good | "bad" => some .bad | "either" => some .either | "drop" => some .drop
  | _ => none

def Verdict.flip : Verdict → Verdict
  | .good => .bad | .bad => .good | v => v

initialize overridesRef : IO.Ref (Option (Std.HashMap String Verdict)) ← IO.mkRef none
initialize seenRef : IO.Ref (Std.HashSet String) ← IO.mkRef {}

/-- `overrides.txt`: lines of the form `File/test_name verdict   # reason`. -/
def loadOverrides : IO (Std.HashMap String Verdict) := do
  if let some m ← overridesRef.get then return m
  let mut m : Std.HashMap String Verdict := {}
  let path : System.FilePath := "overrides.txt"
  if ← path.pathExists then
    for line in (← IO.FS.lines path) do
      let line := (line.splitOn "#").head!
      match (line.splitOn " ").filter (· != "") with
      | [key, v] =>
        match Verdict.ofString? v with
        | some v => m := m.insert key v
        | none => throw <| IO.userError s!"overrides.txt: unknown verdict in: {line}"
      | [] => pure ()
      | _ => throw <| IO.userError s!"overrides.txt: cannot parse: {line}"
  overridesRef.set (some m)
  return m

/--
Plants `cis` in a scratch copy of the environment and exports `roots` (by default the last of
`cis`), with everything they depend on, as the test `name`.
-/
def emit (name : String) (verdict : Verdict) (cis : Array ConstantInfo) (descr : String := "")
    (roots : Array Name := #[]) (renamings : NameMap Name := {}) (autoRoots := true) : CoreM Unit := do
  let some outdir ← IO.getEnv "OUT" | return ()
  let file := (← IO.getEnv "SUITE_FILE").getD ""
  let key := s!"{file}/{name}"
  if (← seenRef.get).contains key then throwError "duplicate test name {key}"
  seenRef.modify (·.insert key)
  let verdict := (← loadOverrides).getD key verdict
  if verdict == .drop then return
  -- `gen.sh` may run a file in several processes, each writing its share of the tests
  if let some shard ← IO.getEnv "SUITE_SHARD" then
    if let [i, k] := (shard.splitOn "/").map String.toNat! then
      if (hash name).toNat % k != i then return
  let saved ← getEnv
  try
    addConstInfos cis
    let mut roots := if roots.isEmpty then #[cis.back!.name] else roots
    -- The kernel expands a string literal with `String.ofList` and `Char.ofNat`, which the
    -- exporter does not count among the literal's dependencies: export them too (or whatever
    -- the test puts in their place).
    let hasStr (e : Expr) : Bool := (e.find? fun e => e matches .lit (.strVal _)).isSome
    if autoRoots && cis.any (fun ci => hasStr ci.type || (ci.value?.map hasStr).getD false) then
      let mut pre := #[]
      for n in [``String.ofList, ``Char.ofNat] do
        match renamings.toList.find? (·.2 == n) with
        | some (fake, _) => pre := pre.push fake
        | none => pre := pre.push n
      roots := pre ++ roots
    let dir := System.FilePath.mk outdir / verdict.dir
    IO.FS.createDirAll dir
    IO.println s!"Writing {dir / name}"
    let h ← IO.FS.Handle.mk (dir / s!"{name}.ndjson") .write
    IO.withStdout (IO.FS.Stream.ofHandle h) do
      exportDeclsFromEnv (← getEnv) roots renamings
    if descr != "" then
      IO.FS.writeFile (dir / s!"{name}.info.json") <|
        Json.pretty <| .mkObj [("description", .str descr)]
  finally
    setEnv saved

/-! ## Building constants -/

def thmCI (n : Name) (type value : Expr) (lps : List Name := []) : ConstantInfo :=
  .thmInfo { name := n, levelParams := lps, type, value }

def defCI (n : Name) (type value : Expr) (lps : List Name := [])
    (hints : ReducibilityHints := .regular 0) (safety : DefinitionSafety := .safe) : ConstantInfo :=
  .defnInfo { name := n, levelParams := lps, type, value, hints, safety }

def axiomCI (n : Name) (type : Expr) (lps : List Name := []) (isUnsafe := false) : ConstantInfo :=
  .axiomInfo { name := n, levelParams := lps, type, isUnsafe }

def opaqueCI (n : Name) (type value : Expr) (lps : List Name := []) (isUnsafe := false) : ConstantInfo :=
  .opaqueInfo { name := n, levelParams := lps, type, value, isUnsafe }

def natE : Expr := .const ``Nat []
def boolE : Expr := .const ``Bool []
def nlit (n : Nat) : Expr := .lit (.natVal n)
def slit (s : String) : Expr := .lit (.strVal s)
def boolLit (b : Bool) : Expr := .const (if b then ``Bool.true else ``Bool.false) []

def mkEqE (α lhs rhs : Expr) (u : Level := 1) : Expr := mkApp3 (.const ``Eq [u]) α lhs rhs
def mkReflE (α a : Expr) (u : Level := 1) : Expr := mkApp2 (.const ``Eq.refl [u]) α a

/--
The proof by reflexivity of a statement `∀ xs, lhs = rhs` (also under `let`s): `fun xs => Eq.refl
lhs`.  Its type is `∀ xs, lhs = lhs`, so a kernel accepts it for the statement exactly when it
finds `lhs` and `rhs` definitionally equal under the binders.
-/
partial def reflProof (type : Expr) : CoreM Expr := do
  match type with
  | .forallE n d b bi => return .lam n d (← reflProof b) bi
  | .letE n t v b nd => return .letE n t v (← reflProof b) nd
  | .mdata _ e => reflProof e
  | _ =>
    match type.getAppFn, type.getAppArgs with
    | .const ``Eq [u], #[α, lhs, _] => return mkReflE α lhs u
    | _, _ => throwError "reflProof: not an equation: {type}"

def levelParamsOf (es : List Expr) : List Name :=
  (es.foldl (fun s e => collectLevelParams s e) {}).params.toList

/-- The test `name`: the theorem `stmt`, an equation under binders, proved by reflexivity. -/
def claim (name : String) (verdict : Verdict) (stmt : Expr) (extra : Array ConstantInfo := #[])
    (descr : String := "") (autoRoots := true) : CoreM Unit := do
  let pf ← reflProof stmt
  emit name verdict (extra.push (thmCI (.mkSimple name) stmt pf (levelParamsOf [stmt]))) descr
    (autoRoots := autoRoots)

/-- The test `name`: `lhs = rhs` at type `α`, proved by reflexivity. -/
def claimEq (name : String) (verdict : Verdict) (α lhs rhs : Expr) (extra : Array ConstantInfo := #[])
    (descr : String := "") (u : Level := 1) (autoRoots := true) : CoreM Unit :=
  claim name verdict (mkEqE α lhs rhs u) extra descr autoRoots

/-- Elaborates a term, with the universe names `u v w` available. -/
def el (stx : TermElabM Term) (expected? : Option Expr := none) : TermElabM Expr := do
  withLevelNames [`u, `v, `w] do
    let e ← elabTermAndSynthesize (← stx) expected?
    let e ← instantiateMVars e
    if e.hasMVar then throwError "term has metavariables: {e}"
    return e

def verdictOfIdent (v : Ident) : CommandElabM Verdict :=
  match Verdict.ofString? v.getId.toString with
  | some v => pure v
  | none => throwError "expected good, bad or either"

open TSyntax.Compat in
/-- `claim good|bad|either name : ∀ xs, lhs = rhs` — an equation proved by reflexivity, planted
without Lean checking it here. -/
elab descr?:(Lean.Parser.Command.plainDocComment)? "claim " v:ident n:ident " : " t:term : command => do
  let verdict ← verdictOfIdent v
  liftTermElabM do
    let descr := (← descr?.mapM (getDocStringText ·)).getD ""
    claim n.getId.toString verdict (← el (pure t)) #[] descr.trimAscii.copy

open TSyntax.Compat in
/-- `test_thm good|bad|either name : type := value` — a theorem planted without Lean checking it. -/
elab descr?:(Lean.Parser.Command.plainDocComment)? "test_thm " v:ident n:ident " : " t:term " := " val:term : command => do
  let verdict ← verdictOfIdent v
  liftTermElabM do
    let descr := (← descr?.mapM (getDocStringText ·)).getD ""
    let ty ← el (pure t)
    let value ← el (pure val) (some ty)
    emit n.getId.toString verdict #[thmCI n.getId ty value (levelParamsOf [ty, value])] descr.trimAscii.copy

open TSyntax.Compat in
/-- `test_def good|bad|either name : type := value` — a definition planted without Lean checking it. -/
elab descr?:(Lean.Parser.Command.plainDocComment)? "test_def " v:ident n:ident " : " t:term " := " val:term : command => do
  let verdict ← verdictOfIdent v
  liftTermElabM do
    let descr := (← descr?.mapM (getDocStringText ·)).getD ""
    let ty ← el (pure t)
    let value ← el (pure val) (some ty)
    emit n.getId.toString verdict #[defCI n.getId ty value (levelParamsOf [ty, value])] descr.trimAscii.copy

/-- `rawproj(S, i, e)`: the primitive projection `e.i` at structure `S`, with no check at all. -/
elab "rawproj(" s:ident ", " i:num ", " e:term ")" : term => do
  let e ← elabTerm e none
  let sName ← try realizeGlobalConstNoOverload s catch _ => pure s.getId
  return .proj sName i.getNat e

/-! ## Inductive blocks with one thing changed -/

/-- All the constants of the block of the inductive type `ind`: types, constructors, recursors. -/
def blockOf (ind : Name) : CoreM (Array ConstantInfo) := do
  let .inductInfo iv ← getConstInfo ind | throwError "{ind} is not an inductive type"
  let env ← getEnv
  let mut cis : Array ConstantInfo := #[]
  for t in iv.all do
    let .inductInfo tv ← getConstInfo t | throwError "{t} is not an inductive type"
    cis := cis.push (.inductInfo tv)
    for c in tv.ctors do
      cis := cis.push (← getConstInfo c)
  -- recursors, including the auxiliary ones of nested types (`rec_1`, …)
  for t in iv.all do
    let mut names := #[t ++ `rec]
    for i in [1:20] do
      names := names.push (t ++ .mkSimple s!"rec_{i}")
    for r in names do
      if let some ci@(.recInfo _) := env.find? r then
        cis := cis.push ci
  return cis

/-- Wraps `e` in a β-redex that reduces to it: a term convertible to `e` but not identical. -/
def betaWrap (e : Expr) : Expr :=
  mkApp (.lam `_x (.sort 1) (e.liftLooseBVars 0 1) .default) (.sort 0)

/-- Applies `f` to the body under the leading λs of `e`. -/
partial def underLams (f : Expr → Expr) : Expr → Expr
  | .lam n d b bi => .lam n d (underLams f b) bi
  | e => f e

/-- Applies `f` to the body under the leading ∀s of `e`. -/
partial def underPis (f : Expr → Expr) : Expr → Expr
  | .forallE n d b bi => .forallE n d (underPis f b) bi
  | e => f e

end Gen
