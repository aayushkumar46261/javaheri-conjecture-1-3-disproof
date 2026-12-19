import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Formal Statement of Conjecture 1.3 from Javaheri (2026)

Source:
  Mohammad Javaheri, "A new arrangement inequality (revised and extended version)",
  arXiv:2610.33653v1 (2026-10-24), Section 1, Equation (1.1), Theorem 1.2, and Conjecture 1.3.
  (Original published version: J. Inequal. Pure Appl. Math. 7 (2006), no. 5, Article 162.)

For real exponents `a, b ≥ 0` and integer `n ≥ 1`, let `c = (a + b + 1) / 2`.
Equation (1.1) states that for all `x₁, …, xₙ ≥ 0` (with indices taken modulo `n`):

  (∑ i, x i) * (∑ i, (x i)^a * (x (i + 1 mod n))^b) ≤ (∑ i, (x i)^c)^2.

Let `N(a, b)` be the largest `n ≥ 1` such that (1.1) holds for all nonnegative `n`-tuples,
and let
  N*(a, b) = max { n ≥ 1 : n = 1 ∨ (a + b - 1)^2 ≤ 8 * a * b * sin^2(π / n) }.

Conjecture 1.3 asserts that `N(a, b) = N*(a, b)` for all `a, b ≥ 0` with `a + b ≠ 1`.
-/

namespace JavaheriArrangement

open scoped BigOperators

/-- The cyclic inequality (1.1) holds for exponents `(a, b)` and tuple length `n ≥ 1`. -/
def CyclicIneqHolds (a b : ℝ) (n : ℕ) : Prop :=
  ∀ x : Fin n → ℝ,
    (∀ i, 0 ≤ x i) →
    (∑ i : Fin n, x i) *
      (∑ i : Fin n, (x i) ^ a * (x ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro h; subst h; exact Fin.elim0 i))⟩) ^ b) ≤
    (∑ i : Fin n, (x i) ^ ((a + b + 1) / 2)) ^ 2

/-- The set of positive tuple lengths `n ≥ 1` for which (1.1) holds for all nonnegative `n`-tuples. -/
def ValidLengths (a b : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ CyclicIneqHolds a b n}

/-- `N(a, b)`: the supremum (maximum when `a + b ≠ 1`, by Proposition 4.1) of valid lengths. -/
noncomputable def NVal (a b : ℝ) : ℕ :=
  sSup (ValidLengths a b)

/-- The set of positive integers satisfying the second-variation threshold (Theorem 1.2). -/
def StarSet (a b : ℝ) : Set ℕ :=
  {n : ℕ | n = 1 ∨ (2 ≤ n ∧ (a + b - 1) ^ 2 ≤ 8 * a * b * (Real.sin (Real.pi / n)) ^ 2)}

/-- `N*(a, b)`: the upper bound on `N(a, b)` obtained from the second variation at `(1, …, 1)`. -/
noncomputable def NStar (a b : ℝ) : ℕ :=
  sSup (StarSet a b)

/-- Conjecture 1.3 (`conj:main`) of Javaheri (2026), arXiv:2610.33653v1. -/
def ConjectureMain : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≠ 1 → NVal a b = NStar a b

end JavaheriArrangement
