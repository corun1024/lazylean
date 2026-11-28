# lazylean's correctness suite

Several thousand small exports, generated from Lean, each checked by lazylean and by Lean's own
kernel (`leanchecker --from-export`, the Lean Kernel Arena's `official` checker).  Lean's verdict
on the export is the ground truth; a generated test whose intended verdict Lean does not confirm
is a broken test, and is reported as such.

The tests are organised by the classes of bugs that kernels have had in the arena (every test
there that some checker got wrong, crashed on or timed out on was read for this), each class
covered by a family of generated cases rather than by one example:

| file | class |
|---|---|
| `Tests/Levels.lean` | universe levels: `max`/`imax` identities and non-identities in sorts, binders, constants and unfoldings; level arity of constants; undeclared parameters |
| `Tests/NatLit.lean` | the Nat literal extension: every operation on literals, constructors and open terms, at 0, 1, 2^64±1 and large values; shifts and powers too large to compute; operations that are not native |
| `Tests/StrLit.lean` | string literals: UTF-8, literal against `String.ofList`, projections and recursion on literals |
| `Tests/Proj.lean` | projections: out of propositions, of non-structures, index out of range, reduction |
| `Tests/RecRules.lean` | recursors altered in every field (type, rules, counts, K, universe parameters), over a range of inductive shapes (`Suite/Shapes.lean`) |
| `Tests/Forged.lean` | inductive blocks whose exported metadata lies: `all`, parameter and field counts, constructor indices, sorts, flags |
| `Tests/Eta.lean` | eta for functions, structures and unit-like types; proof irrelevance |
| `Tests/Inductives.lean`, `Decls.lean`, `Sorts.lean`, `Functions.lean`, `Let.lean`, `Reduction.lean` | the theory itself: well-formed and ill-formed declarations, reduction rules |

```
./run_all.sh ~/lean-kernel-arena 16     # generate, compare with Lean, and run the arena's own tests
./gen.sh OUT 16 && ./run.py OUT         # the generated suite alone
./run_arena.py ~/lean-kernel-arena      # the arena's tests alone
```

`overrides.txt` records generated tests whose verdict by Lean differs from what the generator's
rule of thumb assumed.  `known_differences.txt` lists the tests on which lazylean differs from
Lean's *replay* on purpose (constants flagged unsafe, which the replay skips; metadata of the
later types of a mutual block, which it does not read; declarations the replay reaches before
`String.ofList`); they are not counted.  Anything else that `run.py` prints is a bug in lazylean
or in a test.

The toolchain is the arena's (`lean-toolchain`); the reference checker is that toolchain
family's `leanchecker` (`SUITE_OFFICIAL` overrides it, `SUITE_OFFICIAL2` adds a second one, and
tests on which two references differ are reported).
