import Counterexample

/-!
# Verification Summary Script

Run with:
  `lake env lean Main.lean`

This file imports `Counterexample` (which imports `Conjecture`), checks the exact
types of the headline theorems, and audits the axioms each theorem depends on.
It intentionally stays outside `defaultTargets` in `lakefile.toml` so that
`lake build` verifies `Conjecture` and `Counterexample` directly without
compiling Mathlib's C objects to link a native executable.
-/

open JavaheriArrangement

#check (disproof_conjecture_main : ¬ ConjectureMain)
#check (NVal_2_9 : NVal 2 9 = 2)
#check (NStar_2_9 : NStar 2 9 = 3)
#check (NVal_lt_NStar_1_6 : NVal 1 6 < NStar 1 6)
#check (NVal_lt_NStar_1_4 : NVal 1 4 < NStar 1 4)

#print axioms JavaheriArrangement.disproof_conjecture_main
#print axioms JavaheriArrangement.NVal_2_9
#print axioms JavaheriArrangement.NStar_2_9
#print axioms JavaheriArrangement.NVal_lt_NStar_1_6
#print axioms JavaheriArrangement.NVal_lt_NStar_1_4
