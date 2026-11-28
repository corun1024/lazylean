import Suite.Claims
-- shards: 4
set_option linter.unusedVariables false

/-!
# String literals

A string literal is, for the kernel, `String.ofList` applied to the list of its characters, each
`Char.ofNat` of a Unicode scalar value: not of a UTF-8 byte, and not of a UTF-16 code unit.  The
tests compare literals of every encoded length (and the boundaries between them) with that form
and with wrong ones, and literals with each other.

The expansion uses whatever `String.ofList` and `Char.ofNat` the export defines; the last section
has exports in which they are not the usual ones.
-/

open Lean Gen

namespace StrLit

def strE : Expr := .const ``String []
def charE : Expr := .const ``Char []
def charOfNat (n : Nat) : Expr := mkApp (.const ``Char.ofNat []) (nlit n)
def listOf (α : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons [0]) α x acc) (mkApp (.const ``List.nil [0]) α)
def ofList (cs : List Nat) : Expr := mkApp (.const ``String.ofList []) (listOf charE (cs.map charOfNat))

def samples : List (String × String) := [
  ("empty", ""), ("a", "a"), ("ab", "ab"), ("nul", "\x00"), ("del", "\x7f"),
  ("u80", "\u0080"), ("eacute", "é"), ("u7ff", "߿"), ("u800", "ࠀ"), ("euro", "€"),
  ("ud7ff", "퟿"), ("ue000", ""), ("ufffd", "�"), ("uffff", "￿"),
  ("u10000", "𐀀"), ("grin", "😀"), ("u10ffff", String.singleton (Char.ofNat 0x10ffff)),
  ("mixed", "aé€😀z"), ("escapes", "\"\\\n\t\r"), ("combining", "é"), ("bom", "﻿x"),
  ("spaces", "  a  "), ("ctrl", "\x01\x1f"), ("long", String.ofList (List.replicate 200 'x')),
  ("long_mixed", String.join (List.replicate 40 "é€😀")) ]

/-- The UTF-16 code units of a scalar value. -/
def utf16 (c : Nat) : List Nat :=
  if c < 0x10000 then [c] else [0xD800 + (c - 0x10000) / 0x400, 0xDC00 + (c - 0x10000) % 0x400]

run_elab do
  for (tag, s) in samples do
    let cs := s.toList.map Char.toNat
    let bytes := s.toUTF8.toList.map UInt8.toNat
    claimEq s!"{tag}_ofList" .good strE (slit s) (ofList cs)
    claimEq s!"{tag}_ofList_flipped" .good strE (ofList cs) (slit s)
    claimEq s!"{tag}_refl" .good strE (slit s) (slit s)
    -- one character more, one fewer, one changed
    claimEq s!"{tag}_extra_char" .bad strE (slit s) (ofList (cs ++ [97]))
    claimEq s!"{tag}_extra_char_front" .bad strE (ofList (0 :: cs)) (slit s)
    if let c :: rest := cs then
      claimEq s!"{tag}_dropped_char" .bad strE (slit s) (ofList rest)
      claimEq s!"{tag}_changed_char" .bad strE (slit s) (ofList ((c + 1) :: rest))
      claimEq s!"{tag}_lit_changed" .bad strE (slit s) (slit (String.ofList (Char.ofNat (c + 1) :: s.toList.drop 1)))
      claimEq s!"{tag}_lit_append" .bad strE (slit s) (slit (s ++ "a"))
      if rest.length > 0 then
        claimEq s!"{tag}_reversed" (if cs.reverse == cs then .good else .bad) strE (slit s) (ofList cs.reverse)
    if bytes != cs then
      claimEq s!"{tag}_utf8_bytes" .bad strE (slit s) (ofList bytes)
        (descr := "The literal against the list of its UTF-8 bytes.")
    if cs.any (· ≥ 0x10000) then
      claimEq s!"{tag}_utf16_units" .bad strE (slit s) (ofList (cs.flatMap utf16))
        (descr := "The literal against the list of its UTF-16 code units.")

/-! ## Scalar values at the edges -/

run_elab do
  -- `Char.ofNat` of something that is not a scalar value is `'\0'`
  for (tag, n) in [("surrogate_d800", 0xD800), ("surrogate_dfff", 0xDFFF), ("past_max", 0x110000), ("huge", 2^64)] do
    claimEq s!"char_ofNat_{tag}" .good charE (charOfNat n) (charOfNat 0)
    claimEq s!"char_ofNat_{tag}_wrong" .bad charE (charOfNat n) (charOfNat 1)
    claimEq s!"str_ofList_{tag}" .good strE (ofList [n]) (slit "\x00")
    claimEq s!"str_ofList_{tag}_wrong" .bad strE (ofList [n]) (slit "")
  for (tag, n) in [("d7ff", 0xD7FF), ("e000", 0xE000), ("10ffff", 0x10FFFF), ("7f", 0x7F), ("80", 0x80)] do
    claimEq s!"char_ofNat_{tag}_not_zero" .bad charE (charOfNat n) (charOfNat 0)
    claimEq s!"char_ofNat_{tag}" .good charE (charOfNat n) (charOfNat n)

/-! ## Exports without `String.ofList`

Lean's kernel expands a literal only when it has to, and then needs `String.ofList` (and what it
is made of) to be declared: an export that leaves it out is fine as long as no literal is
expanded, and rejected otherwise. -/

run_elab do
  claimEq "no_ofList_refl" .good strE (slit "é") (slit "é") (autoRoots := false)
  claimEq "no_ofList_distinct" .bad strE (slit "a") (slit "b") (autoRoots := false)
  let proj (s : String) : Expr := .proj ``String 0 (slit s)
  let ba := Expr.const ``ByteArray []
  claimEq "no_ofList_proj_refl" .good ba (proj "a") (proj "a") (autoRoots := false)
  claimEq "no_ofList_proj_empty" .bad ba (proj "") (.const ``ByteArray.empty []) (autoRoots := false)
    (descr := "A projection of a string literal needs the literal expanded; `String.ofList` is not declared.")
  claimEq "ofList_proj_empty" .good ba (proj "") (.const ``ByteArray.empty [])
  let rec' ← el `(fun (s : String) => String.rec (motive := fun _ => Nat) (fun _ _ => 1) s)
  claimEq "no_ofList_rec" .bad natE (mkApp rec' (slit "ab")) (nlit 1) (autoRoots := false)
  claimEq "ofList_rec" .good natE (mkApp rec' (slit "ab")) (nlit 1)
  claimEq "ofList_rec_wrong" .bad natE (mkApp rec' (slit "ab")) (nlit 2)

/-! ## Literals elsewhere -/

claim good lit_ne_lit_decide : decide ("a" = "b") = false
claim bad lit_ne_lit_decide_wrong : decide ("a" = "b") = true
claim good lit_eq_lit_decide : decide ("é€" = "é€") = true
claim good length_ascii : "abc".length = 3
claim bad length_ascii_wrong : "abc".length = 4
claim good length_utf8 : "é€😀".length = 3
claim bad length_utf8_bytes : "é€😀".length = 9
claim good utf8_size : "é€😀".utf8ByteSize = 9
claim bad utf8_size_wrong : "é€😀".utf8ByteSize = 3
claim good toList : "aé".toList = ['a', 'é']
claim bad toList_wrong : "aé".toList = ['a', 'e']
claim good append : "ab" ++ "cd" = "abcd"
claim bad append_wrong : "ab" ++ "cd" = "abdc"
claim good char_lit : 'é'.toNat = 233
claim bad char_lit_wrong : 'é'.toNat = 195
claim good char_val : ('€' : Char).val = 0x20AC
claim good under_binder : ∀ n : Nat, "é" = String.ofList [Char.ofNat 233]
claim bad under_binder_wrong : ∀ n : Nat, "é" = String.ofList [Char.ofNat 195, Char.ofNat 169]
claim good in_structure : ("é", 1).1 = String.ofList [Char.ofNat 233]
claim good string_eta : ∀ s : String, String.ofByteArray s.toByteArray s.isValidUTF8 = s
claim good name_like : (fun s : String => s) "x" = "x"
claim bad str_vs_nat_wrong : "1".length = 2

end StrLit

/-! ## The expansion uses the export's own definitions

`Char.ofNat` here is a constant function: every character of a literal is `'a'`.  (The names are
put in place when exporting; the suite cannot redefine prelude constants in Lean itself.) -/

namespace FakeStr
def charOfNat (n : Nat) : Char := ⟨97, by decide⟩
end FakeStr

run_elab do
  let ren : NameMap Name := ({} : NameMap Name).insert `FakeStr.charOfNat ``Char.ofNat
  let strE : Expr := .const ``String []
  let charE : Expr := .const ``Char []
  let a ← el `((⟨97, by decide⟩ : Char))
  let b ← el `((⟨98, by decide⟩ : Char))
  let fakeOf (n : Nat) : Expr := mkApp (.const `FakeStr.charOfNat []) (nlit n)
  let listOf (xs : List Expr) : Expr :=
    xs.foldr (fun x acc => mkApp3 (.const ``List.cons [0]) charE x acc) (mkApp (.const ``List.nil [0]) charE)
  let ofList (xs : List Expr) : Expr := mkApp (.const ``String.ofList []) (listOf xs)
  let t (name : String) (v : Verdict) (lhs rhs : Expr) (descr := "") : MetaM Unit :=
    emit name v #[thmCI `fakeThm (mkEqE strE lhs rhs) (mkReflE strE lhs)] descr (renamings := ren)
  t "fake_ofNat_b_is_a" .good (slit "b") (ofList [a])
    "`Char.ofNat` is here the constant function `'a'`, so the literal \"b\" is `String.ofList ['a']`."
  t "fake_ofNat_b_is_not_b" .bad (slit "b") (ofList [b])
  t "fake_ofNat_lit_eq_lit" .good (slit "b") (slit "c")
  t "fake_ofNat_lit_ne_longer" .bad (slit "b") (slit "bc")
  t "fake_ofNat_bytes" .good (slit "é") (ofList [a])
  t "fake_ofNat_bytes_two" .bad (slit "é") (ofList [a, a])
  t "fake_ofNat_explicit" .good (ofList [fakeOf 98]) (ofList [fakeOf 99])
  t "fake_ofNat_empty" .good (slit "") (ofList [])
  t "fake_ofNat_empty_wrong" .bad (slit "") (ofList [a])
