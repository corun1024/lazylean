import Suite.Claims
-- shards: 12
set_option linter.unusedVariables false

/-!
# The `Nat` literal extension

The kernel computes `Nat.succ` and fourteen binary operations natively when their arguments
reduce to literals (or `Nat.zero`).  The arena's `nat-*` tests each probe one point of this; the
families here cover every operation on a grid of operands (around the 64-bit boundary and well
past it) and with the operands presented in every way that has to end up in the same place:
a literal, a constructor application, `OfNat.ofNat`, a definition to unfold, a β-redex, a `let`.

Expected results are computed by Lean's runtime (GMP), and Lean's kernel confirms them on the
export.
-/

open Lean Gen

namespace NatLit

def big : Nat := 2^300 - 153
def w64 : Nat := 2^64

structure BinOp where
  name : Name
  tag : String
  fn : Nat → Nat → Nat
  /-- the second operand is a count: keep it small enough for the result to be written down -/
  count : Bool := false

def ops : List BinOp := [
  ⟨``Nat.add, "add", Nat.add, false⟩, ⟨``Nat.sub, "sub", Nat.sub, false⟩,
  ⟨``Nat.mul, "mul", Nat.mul, false⟩, ⟨``Nat.div, "div", Nat.div, false⟩,
  ⟨``Nat.mod, "mod", Nat.mod, false⟩, ⟨``Nat.gcd, "gcd", Nat.gcd, false⟩,
  ⟨``Nat.land, "land", Nat.land, false⟩, ⟨``Nat.lor, "lor", Nat.lor, false⟩,
  ⟨``Nat.xor, "xor", Nat.xor, false⟩, ⟨``Nat.shiftRight, "shiftRight", Nat.shiftRight, true⟩,
  ⟨``Nat.shiftLeft, "shiftLeft", Nat.shiftLeft, true⟩, ⟨``Nat.pow, "pow", Nat.pow, true⟩ ]

def preds : List (Name × String × (Nat → Nat → Bool)) :=
  [(``Nat.beq, "beq", Nat.beq), (``Nat.ble, "ble", Nat.ble)]

def values : List (String × Nat) :=
  [("0", 0), ("1", 1), ("w64m1", w64 - 1), ("w64", w64), ("w64p1", w64 + 1), ("big", big)]
def counts : List (String × Nat) :=
  [("0", 0), ("1", 1), ("2", 2), ("63", 63), ("64", 64), ("65", 65), ("300", 300)]
def fewLeft : List (String × Nat) := [("0", 0), ("1", 1), ("w64", w64)]
def fewRight : List (String × Nat) := [("0", 0), ("w64", w64), ("big", big)]
def fewCounts : List (String × Nat) := [("0", 0), ("64", 64)]

/-- How an operand, or the whole application, is presented. -/
inductive Shape where
  | lit | ctor | ofNat | viaDef | viaAbbrev | beta | letv | idw | mixed
  deriving BEq

def Shape.tag : Shape → String
  | .lit => "lit" | .ctor => "ctor" | .ofNat => "ofNat" | .viaDef => "def" | .viaAbbrev => "abbrev"
  | .beta => "beta" | .letv => "let" | .idw => "id" | .mixed => "mixed"

def ctorForm (n : Nat) : Expr :=
  if n == 0 then .const ``Nat.zero [] else mkApp (.const ``Nat.succ []) (nlit (n - 1))
def ofNatForm (n : Nat) : Expr :=
  mkApp3 (.const ``OfNat.ofNat [0]) natE (nlit n) (mkApp (.const ``instOfNatNat []) (nlit n))
def idForm (n : Nat) : Expr := mkApp2 (.const ``id [1]) natE (nlit n)

/-- `op a b` in the given shape, with the constants it needs. -/
def app (s : Shape) (op : Expr) (a b : Nat) : Expr × Array ConstantInfo :=
  match s with
  | .lit => (mkApp2 op (nlit a) (nlit b), #[])
  | .ctor => (mkApp2 op (ctorForm a) (ctorForm b), #[])
  | .mixed => (mkApp2 op (ctorForm a) (nlit b), #[])
  | .ofNat => (mkApp2 op (ofNatForm a) (ofNatForm b), #[])
  | .idw => (mkApp2 op (idForm a) (idForm b), #[])
  | .viaDef =>
    (mkApp2 op (.const `NatLit.argA []) (.const `NatLit.argB []),
     #[defCI `NatLit.argA natE (nlit a), defCI `NatLit.argB natE (nlit b)])
  | .viaAbbrev =>
    (mkApp2 op (.const `NatLit.argA []) (.const `NatLit.argB []),
     #[defCI `NatLit.argA natE (nlit a) (hints := .abbrev), defCI `NatLit.argB natE (ctorForm b) (hints := .opaque)])
  | .beta =>
    (mkApp2 (.lam `x natE (.lam `y natE (mkApp2 op (.bvar 1) (.bvar 0)) .default) .default) (nlit a) (nlit b), #[])
  | .letv =>
    (.letE `x natE (nlit a) (.letE `y natE (nlit b) (mkApp2 op (.bvar 1) (.bvar 0)) false) false, #[])

def shapes : List Shape := [.ctor, .mixed, .ofNat, .viaDef, .viaAbbrev, .beta, .letv, .idw]

/-- A deterministic one-in-three choice, for the tests that claim a wrong result. -/
def pick (i : Nat) : Bool := i % 3 == 0

run_elab do
  let mut i := 0
  for op in ops do
    for s in Shape.lit :: shapes do
      let as := if s == .lit then values else fewLeft
      let bs := if op.count then (if s == .lit then counts else fewCounts)
                else (if s == .lit then values else fewRight)
      for (an, a) in as do
        for (bn, b) in bs do
          i := i + 1
          let r := op.fn a b
          let (lhs, extra) := app s (.const op.name []) a b
          let name := s!"{op.tag}_{s.tag}_{an}_{bn}"
          claimEq name .good natE lhs (nlit r) extra
          if pick i then
            claimEq (name ++ "_wrong") .bad natE lhs (nlit (if i % 2 == 0 || r == 0 then r + 1 else r - 1)) extra
  for (p, tag, fn) in preds do
    for s in Shape.lit :: shapes do
      for (an, a) in (if s == .lit then values else fewLeft) do
        for (bn, b) in (if s == .lit then values else fewRight) do
          i := i + 1
          let r := fn a b
          let (lhs, extra) := app s (.const p []) a b
          let name := s!"{tag}_{s.tag}_{an}_{bn}"
          claimEq name .good boolE lhs (boolLit r) extra
          if pick i then
            claimEq (name ++ "_wrong") .bad boolE lhs (boolLit !r) extra

/-! ## The result compared with something other than a literal -/

run_elab do
  for op in ops do
    for (an, a) in [("1", 1), ("big", big)] do
      for (bn, b) in (if op.count then fewCounts else [("1", 1), ("w64", w64)]) do
        let r := op.fn a b
        let lhs := mkApp2 (.const op.name []) (nlit a) (nlit b)
        let name := s!"{op.tag}_result_{an}_{bn}"
        -- against the constructor form of the result
        claimEq (name ++ "_ctor") .good natE lhs (ctorForm r)
        claimEq (name ++ "_ctor_wrong") .bad natE lhs (ctorForm (r + 1))
        -- the literal on the left
        claimEq (name ++ "_flipped") .good natE (nlit r) lhs
        -- against another application with the same value
        claimEq (name ++ "_add0") .good natE lhs (mkApp2 (.const ``Nat.add []) (nlit r) (nlit 0))

/-! ## `Nat.succ`, `Nat.zero` and literals -/

run_elab do
  let succ := Expr.const ``Nat.succ []
  let zero := Expr.const ``Nat.zero []
  for (vn, v) in values do
    claimEq s!"succ_lit_{vn}" .good natE (mkApp succ (nlit v)) (nlit (v + 1))
    claimEq s!"succ_lit_{vn}_wrong" .bad natE (mkApp succ (nlit v)) (nlit v)
    claimEq s!"succ_lit_{vn}_wrong2" .bad natE (mkApp succ (nlit v)) (nlit (v + 2))
    claimEq s!"lit_succ_{vn}" .good natE (nlit (v + 1)) (mkApp succ (nlit v))
    claimEq s!"lit_succ_{vn}_wrong" .bad natE (nlit v) (mkApp succ (nlit v))
    claimEq s!"succ_succ_{vn}" .good natE (mkApp succ (mkApp succ (nlit v))) (nlit (v + 2))
    claimEq s!"succ_inj_{vn}" .good natE (mkApp succ (nlit v)) (mkApp succ (ctorForm v))
    claimEq s!"succ_ofNat_{vn}" .good natE (mkApp succ (ofNatForm v)) (nlit (v + 1))
    claimEq s!"succ_id_{vn}" .good natE (mkApp succ (idForm v)) (nlit (v + 1))
    claimEq s!"ofNat_lit_{vn}" .good natE (ofNatForm v) (nlit v)
    claimEq s!"ofNat_lit_{vn}_wrong" .bad natE (ofNatForm v) (nlit (v + 1))
    claimEq s!"lit_lit_{vn}_wrong" .bad natE (nlit v) (nlit (v + 1))
    claimEq s!"lit_lit_{vn}" .good natE (nlit v) (nlit v)
  claimEq "zero_lit" .good natE zero (nlit 0)
  claimEq "lit_zero" .good natE (nlit 0) zero
  claimEq "zero_one_wrong" .bad natE zero (nlit 1)
  claimEq "one_zero_wrong" .bad natE (nlit 1) zero
  claimEq "succ_zero_wrong" .bad natE (mkApp succ zero) zero
  claimEq "zero_succ_wrong" .bad natE zero (mkApp succ (nlit 0))
  claimEq "big_zero_wrong" .bad natE (nlit big) zero
  -- chains of `Nat.succ`
  for n in [1, 2, 7, 40] do
    let chain := (List.range n).foldl (fun e _ => mkApp succ e) zero
    claimEq s!"chain_{n}" .good natE chain (nlit n)
    claimEq s!"chain_{n}_flipped" .good natE (nlit n) chain
    claimEq s!"chain_{n}_wrong" .bad natE chain (nlit (n + 1))
    claimEq s!"chain_{n}_wrong_flipped" .bad natE (nlit (n - 1)) chain
    let chainOnLit := (List.range n).foldl (fun e _ => mkApp succ e) (nlit w64)
    claimEq s!"chain_on_lit_{n}" .good natE chainOnLit (nlit (w64 + n))
    claimEq s!"chain_on_lit_{n}_wrong" .bad natE chainOnLit (nlit (w64 + n + 1))
  -- an unapplied or under-applied operation is no literal
  claimEq "add_partial" .good (.forallE `x natE natE .default)
    (mkApp (.const ``Nat.add []) (nlit 2)) (mkApp (.const ``Nat.add []) (nlit 2))
  claimEq "add_partial_wrong" .bad (.forallE `x natE natE .default)
    (mkApp (.const ``Nat.add []) (nlit 2)) (mkApp (.const ``Nat.add []) (nlit 3))
  claimEq "succ_unapplied_wrong" .bad (.forallE `x natE natE .default) succ (mkApp (.const ``Nat.add []) (nlit 1))

/-! ## The recursor, matching and decidable equality on literals -/

claim good rec_lit_zero : (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) 0) = true
claim good rec_lit_succ : (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) 5) = false
claim bad rec_lit_succ_wrong : (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) 5) = true
claim good rec_lit_pred : (Nat.rec (motive := fun _ => Nat) 0 (fun n _ => n) 18446744073709551616) = 18446744073709551615
claim bad rec_lit_pred_wrong : (Nat.rec (motive := fun _ => Nat) 0 (fun n _ => n) 18446744073709551616) = 18446744073709551616
claim good rec_big_pred : (Nat.rec (motive := fun _ => Nat) 0 (fun n _ => n) (2^300 - 153 : Nat)) = (2^300 - 154 : Nat)
claim good rec_computed_major : (Nat.rec (motive := fun _ => Nat) 7 (fun n _ => n) (Nat.sub 5 5)) = 7
claim bad rec_computed_major_wrong : (Nat.rec (motive := fun _ => Nat) 7 (fun n _ => n) (Nat.sub 5 4)) = 7
claim good rec_computed_major2 : (Nat.rec (motive := fun _ => Nat) 7 (fun n _ => n) (Nat.mul 3 4)) = 11
claim good casesOn_lit : (Nat.casesOn (motive := fun _ => Nat) 1000000 0 (fun n => n)) = 999999
claim bad casesOn_lit_wrong : (Nat.casesOn (motive := fun _ => Nat) 1000000 0 (fun n => n)) = 1000000
claim good rec_ih : (Nat.rec (motive := fun _ => Nat) 10 (fun _ ih => ih + 2) 5) = 20
claim bad rec_ih_wrong : (Nat.rec (motive := fun _ => Nat) 10 (fun _ ih => ih + 2) 5) = 22
claim good pred_lit : Nat.pred 18446744073709551616 = 18446744073709551615
claim bad pred_lit_wrong : Nat.pred 18446744073709551616 = 18446744073709551616
claim good pred_zero : Nat.pred 0 = 0
claim good match_lit : (match (37 : Nat) with | 0 => 1 | n + 1 => n) = 36
claim bad match_lit_wrong : (match (37 : Nat) with | 0 => 1 | n + 1 => n) = 37
claim good match_lit_pattern : (match (37 : Nat) with | 37 => true | _ => false) = true
claim bad match_lit_pattern_wrong : (match (38 : Nat) with | 37 => true | _ => false) = true
claim good decEq_lit : decide ((18446744073709551616 : Nat) = 18446744073709551616) = true
claim good decEq_lit_ne : decide ((18446744073709551616 : Nat) = 18446744073709551617) = false
claim bad decEq_lit_wrong : decide ((18446744073709551616 : Nat) = 18446744073709551617) = true
claim good decLt_lit : decide ((18446744073709551615 : Nat) < 18446744073709551616) = true
claim bad decLt_lit_wrong : decide ((18446744073709551616 : Nat) < 18446744073709551616) = true
claim good decLe_lit : decide ((18446744073709551616 : Nat) ≤ 18446744073709551616) = true
claim good blt_lit : Nat.blt 3 4 = true
claim bad blt_lit_wrong : Nat.blt 4 4 = true
claim good min_lit : Nat.min 18446744073709551616 5 = 5
claim good max_lit : Nat.max 18446744073709551616 5 = 18446744073709551616
claim bad max_lit_wrong : Nat.max 18446744073709551616 5 = 5

/-! ## Operators, as the elaborator writes them -/

claim good hadd : (2 : Nat) + 3 = 5
claim bad hadd_wrong : (2 : Nat) + 3 = 6
claim good hsub : (2 : Nat) - 3 = 0
claim good hmul : (123456789 : Nat) * 987654321 = 121932631112635269
claim bad hmul_wrong : (123456789 : Nat) * 987654321 = 121932631112635268
claim good hdiv : (10 : Nat) / 0 = 0
claim good hmod : (10 : Nat) % 0 = 10
claim bad hmod_wrong : (10 : Nat) % 0 = 0
claim good hpow : (2 : Nat) ^ 100 = 1267650600228229401496703205376
claim bad hpow_wrong : (2 : Nat) ^ 100 = 1267650600228229401496703205377
claim good hpow_zero_zero : (0 : Nat) ^ 0 = 1
claim good hshl : (1 : Nat) <<< 70 = 1180591620717411303424
claim good hshr : (1180591620717411303424 : Nat) >>> 70 = 1
claim good hand : (0xFFFFFFFFFFFFFFFFFF : Nat) &&& 0x10000000000000000 = 0x10000000000000000
claim good hor : (0x10000000000000000 : Nat) ||| 1 = 0x10000000000000001
claim good hxor : (0x10000000000000001 : Nat) ^^^ 0x10000000000000000 = 1
claim bad hxor_wrong : (0x10000000000000001 : Nat) ^^^ 0x10000000000000000 = 0
claim good nested_ops : ((2 : Nat) ^ 64 - 1) * (2 ^ 64 + 1) = 2 ^ 128 - 1
claim bad nested_ops_wrong : ((2 : Nat) ^ 64 - 1) * (2 ^ 64 + 1) = 2 ^ 128
claim good gcd_big : Nat.gcd (2 ^ 100) (6 ^ 50) = 2 ^ 50
claim good beq_eq : ((2 : Nat) ^ 64 == 18446744073709551616) = true
claim bad beq_eq_wrong : ((2 : Nat) ^ 64 == 18446744073709551615) = true

/-! ## Open terms: what holds by computation and what does not -/

claim good open_add_zero : ∀ x : Nat, x + 0 = x
claim bad open_zero_add : ∀ x : Nat, 0 + x = x
claim good open_add_one : ∀ x : Nat, x + 1 = Nat.succ x
claim good open_succ_add_one : ∀ x : Nat, Nat.succ x = x + 1
claim good open_add_two : ∀ x : Nat, x + 2 = Nat.succ (Nat.succ x)
claim bad open_add_two_wrong : ∀ x : Nat, x + 2 = Nat.succ x
claim good open_add_lit_succ : ∀ x : Nat, x + 3 = Nat.succ (x + 2)
claim bad open_one_add : ∀ x : Nat, 1 + x = Nat.succ x
claim good open_nat_add_zero : ∀ x : Nat, Nat.add x 0 = x
claim good open_nat_add_zero_ctor : ∀ x : Nat, Nat.add x Nat.zero = x
claim good open_nat_add_succ : ∀ x y : Nat, Nat.add x (Nat.succ y) = Nat.succ (Nat.add x y)
claim bad open_nat_add_comm : ∀ x y : Nat, Nat.add x y = Nat.add y x
claim good open_mul_zero : ∀ x : Nat, x * 0 = 0
claim bad open_zero_mul : ∀ x : Nat, 0 * x = 0
claim bad open_mul_one : ∀ x : Nat, x * 1 = x
claim good open_mul_one_unfolded : ∀ x : Nat, x * 1 = 0 + x
claim good open_sub_zero : ∀ x : Nat, x - 0 = x
claim bad open_sub_self : ∀ x : Nat, x - x = 0
claim good open_pow_zero : ∀ x : Nat, x ^ 0 = 1
claim bad open_pow_one : ∀ x : Nat, x ^ 1 = x
claim good open_pow_one_unfolded : ∀ x : Nat, x ^ 1 = 1 * x
claim bad open_succ_ne : ∀ x : Nat, Nat.succ x = x
claim good open_succ_lit_inside : ∀ x : Nat, Nat.succ (x + 0) = x + 1
claim good open_closed_inside : ∀ x : Nat, x + (2 + 3) = x + 5
claim bad open_closed_inside_wrong : ∀ x : Nat, x + (2 + 3) = x + 6
claim good open_closed_big_inside : ∀ x : Nat, x + (2 ^ 64 * 2 ^ 64) = x + 2 ^ 128
claim good open_unused_binder : ∀ x : Nat, Nat.mul 18446744073709551616 18446744073709551616 = 340282366920938463463374607431768211456
claim bad open_unused_binder_wrong : ∀ x : Nat, Nat.mul 18446744073709551616 18446744073709551616 = 340282366920938463463374607431768211457
claim good open_beq_succ : ∀ x : Nat, Nat.beq (Nat.succ x) 0 = false
claim good open_beq_zero_succ : ∀ x : Nat, Nat.beq 0 (Nat.succ x) = false
claim bad open_beq_self : ∀ x : Nat, Nat.beq x x = true
claim good open_ble_zero : ∀ x : Nat, Nat.ble 0 x = true
claim bad open_ble_self : ∀ x : Nat, Nat.ble x x = true
claim good open_ble_succ_zero : ∀ x : Nat, Nat.ble (Nat.succ x) 0 = false
claim good open_succ_lit_beq : ∀ x : Nat, Nat.beq (x + 1) 0 = false
claim good open_rec_on_add : ∀ x : Nat, (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) (x + 1)) = false
claim bad open_rec_on_add_wrong : ∀ x : Nat, (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) (x + 1)) = true
claim bad open_rec_on_zero_add : ∀ x : Nat, (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) (1 + x)) = false
/-- Open applications whose arguments become literals once a β-redex is reduced.  They sit in the
major premise of a recursor: Lean's kernel computes natively there, and not when it compares two
open terms (so `∀ x, Nat.shiftRight ((fun _ => 42) x) (2^64) = 0` by `rfl` does not terminate). -/
def isZero (k : Nat) : Prop := Nat.rec (motive := fun _ => Prop) True (fun _ _ => False) k
def const42 (_ : Nat) : Nat := 42
def const0 (_ : Nat) : Nat := 0
test_thm good open_const_fun : ∀ x : Nat, isZero (Nat.shiftRight (const42 x) 18446744073709551616) := unchecked (fun (_ : Nat) => True.intro)
test_thm good open_const_fun_shl : ∀ x : Nat, isZero (Nat.shiftLeft (const0 x) 18446744073709551616) := unchecked (fun (_ : Nat) => True.intro)
test_thm bad open_const_fun_wrong : ∀ x : Nat, isZero (Nat.shiftRight (const42 x) 2) := unchecked (fun (_ : Nat) => True.intro)
test_thm good open_const_fun_sub : ∀ x : Nat, isZero (Nat.sub (const0 x) (const42 x)) := unchecked (fun (_ : Nat) => True.intro)
test_thm good open_const_fun_mul : ∀ x : Nat, isZero (Nat.mul (const0 x) 340282366920938463463374607431768211456) := unchecked (fun (_ : Nat) => True.intro)
test_thm bad open_const_fun_pow : ∀ x : Nat, isZero (Nat.pow (const0 x) (const0 x)) := unchecked (fun (_ : Nat) => True.intro)
test_thm good open_const_fun_mod : ∀ x : Nat, isZero (Nat.mod 340282366920938463463374607431768211456 18446744073709551616) := unchecked (fun (_ : Nat) => True.intro)

/-! ## Counts past 2^32 and 2^64

Only the cases with a small result: the others are refused (see `Tests/NatLimits.lean`). -/

claim good shr_huge : Nat.shiftRight 42 18446744073709551616 = 0
claim bad shr_huge_wrong : Nat.shiftRight 42 18446744073709551616 = 42
claim good shr_huge_big : Nat.shiftRight (2^300 - 153) (2^200) = 0
claim good shr_2_32 : Nat.shiftRight (2^300) 4294967296 = 0
claim good shr_2_32m1 : Nat.shiftRight (2^300) 4294967295 = 0
claim good shr_exact : Nat.shiftRight (2^300) 300 = 1
claim good shr_exact_p1 : Nat.shiftRight (2^300) 301 = 0
claim good shl_zero_huge : Nat.shiftLeft 0 18446744073709551616 = 0
claim bad shl_zero_huge_wrong : Nat.shiftLeft 0 18446744073709551616 = 1
claim good shl_zero_2_32 : Nat.shiftLeft 0 4294967296 = 0
claim good div_by_huge : Nat.div 5 (2^300) = 0
claim good mod_by_huge : Nat.mod 5 (2^300) = 5
claim good sub_huge : Nat.sub 5 (2^300) = 0
claim good gcd_zero_huge : Nat.gcd 0 (2^300) = 2^300
claim good gcd_huge_zero : Nat.gcd (2^300) 0 = 2^300
claim good land_huge : Nat.land (2^300) (2^300 - 1) = 0
claim good pow_2_4096_shr : Nat.shiftRight (Nat.pow 2 4096) 4096 = 1
claim good pow_big_mod : Nat.mod (Nat.pow 3 1000) 1000 = 1
claim bad pow_big_mod_wrong : Nat.mod (Nat.pow 3 1000) 1000 = 3

/-! ## Functions that are *not* computed natively

They reduce by unfolding their definitions; with small arguments that is feasible, and the
answer has to be the definition's, whatever the name suggests. -/

claim good log2_small : Nat.log2 8 = 3
claim bad log2_small_wrong : Nat.log2 8 = 4
claim good log2_zero : Nat.log2 0 = 0
claim good testBit_small : Nat.testBit 5 2 = true
claim bad testBit_small_wrong : Nat.testBit 5 1 = true
claim good succ_pred : Nat.succ (Nat.pred 5) = 5
claim good double_def : (fun n : Nat => n + n) 18446744073709551616 = 36893488147419103232

end NatLit

/-! ## Constants that only *look* native

An export may bring its own definitions.  A definition named like a function that some checker
might compute natively, but that the kernel does not, has to be unfolded: here `Nat.log2` and
others are the identity or a constant function, and the theorems hold or fail accordingly. -/

namespace Fake
def unary (n : Nat) : Nat := n
def binaryFst (a b : Nat) : Nat := a
def binaryBool (a b : Nat) : Bool := true
end Fake

run_elab do
  let unary := [`Nat.log2, `Nat.pred, `Nat.sqrt, `Nat.succ', `Nat.double, `Nat.bit, `Nat.toNat,
                `Nat.size, `Nat.factorial, `Nat.clog2, `Nat.popCount, `Nat.not, `Nat.neg]
  for n in unary do
    let ren : NameMap Name := ({} : NameMap Name).insert `Fake.unary n
    let c := Expr.const `Fake.unary []
    let t := n.toString.replace "." "_"
    let stmt := mkEqE natE (mkApp c (nlit 8)) (nlit 8)
    emit s!"fake_{t}" .good #[thmCI `fakeThm stmt (mkReflE natE (mkApp c (nlit 8)))] (renamings := ren)
      (descr := s!"`{n}` is here an ordinary definition, the identity: `{n} 8 = 8`.")
    for wrong in [3, 7, 9, 0] do
      let stmt := mkEqE natE (mkApp c (nlit 8)) (nlit wrong)
      emit s!"fake_{t}_wrong_{wrong}" .bad #[thmCI `fakeThm stmt (mkReflE natE (mkApp c (nlit 8)))] (renamings := ren)
  let binary := [`Nat.min, `Nat.max, `Nat.lcm, `Nat.shiftl, `Nat.shiftr, `Nat.lxor, `Nat.bitwise,
                 `Nat.testBit', `Nat.choose, `Nat.dist, `Nat.addMod, `Nat.blt', `Nat.cmp']
  for n in binary do
    let ren : NameMap Name := ({} : NameMap Name).insert `Fake.binaryFst n
    let c := Expr.const `Fake.binaryFst []
    let t := n.toString.replace "." "_"
    let lhs := mkApp2 c (nlit 12) (nlit 18)
    emit s!"fake_{t}" .good #[thmCI `fakeThm (mkEqE natE lhs (nlit 12)) (mkReflE natE lhs)] (renamings := ren)
      (descr := s!"`{n}` is here an ordinary definition returning its first argument.")
    for wrong in [18, 6, 36, 30, 216, 0] do
      emit s!"fake_{t}_wrong_{wrong}" .bad #[thmCI `fakeThm (mkEqE natE lhs (nlit wrong)) (mkReflE natE lhs)] (renamings := ren)
  let predsFake := [`Nat.blt, `Nat.bne, `Nat.decEq', `Nat.bodd, `Nat.isPowerOfTwo', `Nat.lt', `Nat.ble', `Nat.beq']
  for n in predsFake do
    let ren : NameMap Name := ({} : NameMap Name).insert `Fake.binaryBool n
    let c := Expr.const `Fake.binaryBool []
    let t := n.toString.replace "." "_"
    let lhs := mkApp2 c (nlit 5) (nlit 3)
    emit s!"fake_{t}" .good #[thmCI `fakeThm (mkEqE boolE lhs (boolLit true)) (mkReflE boolE lhs)] (renamings := ren)
    emit s!"fake_{t}_wrong" .bad #[thmCI `fakeThm (mkEqE boolE lhs (boolLit false)) (mkReflE boolE lhs)] (renamings := ren)
