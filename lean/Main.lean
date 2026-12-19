import SymmetricCounterexample

/-!
# Verification Summary Script

Run with:
  `lake env lean Main.lean`

Checks the types and axioms of every headline theorem in `Counterexample.lean`
and `SymmetricCounterexample.lean`.
-/

open JavaheriArrangement

-- Asymmetric counterexamples (Counterexample.lean)
#check (disproof_conjecture_main : ¬ ConjectureMain)
#check (NVal_2_9 : NVal 2 9 = 2)
#check (NStar_2_9 : NStar 2 9 = 3)
#check (NVal_lt_NStar_1_6 : NVal 1 6 < NStar 1 6)
#check (NVal_lt_NStar_1_4 : NVal 1 4 < NStar 1 4)

-- Symmetric counterexamples (SymmetricCounterexample.lean)
#check (disproof_symmetric_conjecture : ¬ SymmetricConjecture)
#check (NVal_lt_NStar_quarter : NVal (1 / 4) (1 / 4) < NStar (1 / 4) (1 / 4))
#check (disproof_symmetric_strict_conjecture : ¬ SymmetricStrictConjecture)
#check (NVal_lt_NStar_sym_strict : NVal (125001 / 500000) (125001 / 500000) < NStar (125001 / 500000) (125001 / 500000))

-- Axiom audits (only standard Lean axioms expected)
#print axioms JavaheriArrangement.disproof_conjecture_main
#print axioms JavaheriArrangement.NVal_2_9
#print axioms JavaheriArrangement.NStar_2_9
#print axioms JavaheriArrangement.NVal_lt_NStar_1_6
#print axioms JavaheriArrangement.NVal_lt_NStar_1_4
#print axioms JavaheriArrangement.disproof_symmetric_conjecture
#print axioms JavaheriArrangement.NVal_lt_NStar_quarter
#print axioms JavaheriArrangement.disproof_symmetric_strict_conjecture
#print axioms JavaheriArrangement.NVal_lt_NStar_sym_strict
