import Suite.Gen

/-!
# Shorthands for the test files

Every test is one declaration whose intended verdict is fixed by the command that introduces
it: `good_*` must be accepted and `bad_*` rejected.  `run.py` then asks Lean's own kernel for its
verdict on each exported test, independently, and only compares lazylean with that.

The commands here cover the most common shapes:

* `claim_ok n : lhs = rhs` — a true equation, proved by `rfl`.  Lean's kernel checks it while this
  file is built.
* `claim_bad n : lhs = rhs` — a false equation.  It is planted with the proof `Eq.refl lhs`, whose
  type is `lhs = lhs`, so a kernel accepts it only if it believes `lhs ≡ rhs`.  Nothing checks it
  while the file is built; the verdict is Lean's kernel's, on the export.
* `claim_unchecked_ok n : lhs = rhs` — like `claim_ok`, but planted without Lean checking it here,
  for equations that Lean's elaborator cannot handle but its kernel can.  Lean's verdict still
  comes from the export.
-/

open Lean Elab Command
open Lean.Parser.Command

elab descr?:(plainDocComment)? "good_unchecked_thm " name:declId ":" type:term ":=" value:term : command => do
  elabAndAddTestCaseDecl descr? name type value Outcome.good ConstantKind.thm true

macro "claim_ok " n:declId " : " lhs:term:51 " = " rhs:term:51 : command =>
  `(good_thm $n : $lhs = $rhs := rfl)

macro "claim_bad " n:declId " : " lhs:term:51 " = " rhs:term:51 : command =>
  `(bad_thm $n : $lhs = $rhs := unchecked (Eq.refl $lhs))

macro "claim_unchecked_ok " n:declId " : " lhs:term:51 " = " rhs:term:51 : command =>
  `(good_unchecked_thm $n : $lhs = $rhs := unchecked (Eq.refl $lhs))
