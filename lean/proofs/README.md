# Lean Proof File Layout

To keep the existing Lake configuration (`lakefile.toml`) and imports (`import Conjecture`)
unchanged from the original verified build, the three library source files remain at the root
of `lean/`:

- `../Conjecture.lean` — formal statement of Equation (1.1), `N(a, b)`, `N*(a, b)`, and Conjecture 1.3 (`ConjectureMain`).
- `../Counterexample.lean` — formal proofs of the descent lemma (Proposition 4.1), the three exact asymmetric counterexamples `(2, 9)`, `(1, 6)`, and `(1, 4)`, and the main theorem `disproof_conjecture_main : ¬ ConjectureMain`.
- `../SymmetricCounterexample.lean` — formal proofs of the symmetric boundary counterexample `(1/4, 1/4)` and strict-interior counterexample `aSym = 125001/500000`, refuting `SymmetricConjecture` and `SymmetricStrictConjecture`, plus unproved `Prop` definitions for the three open corrected conjectures (`TriangleConjecture`, `SymmetricTriangleConjecture`, `LargeNConjecture`).
- `../Main.lean` — standalone verification and `#print axioms` audit script (`lake env lean Main.lean`) covering all 9 headline theorems.
