import Suite.Meta

/-- The type of `Prop` is `Type`. -/
good_def probeSortOk : Type := Prop

/-- `Type` does not live in `Prop`. -/
bad_def probeSortBad : Prop := unchecked Type

/-- Arithmetic on literals by `rfl`. -/
good_thm probeNatOk : 2 + 2 = 4 := rfl

/-- A false equation between literals. -/
bad_thm probeNatBad : 2 + 2 = 5 := unchecked (rfl : 2 + 2 = 2 + 2)
