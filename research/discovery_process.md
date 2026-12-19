# Discovery Process Log

**Date:** December 18, 2026.

## 1. Search Strategy

We queried the arXiv API (`export.arxiv.org`) and web search for papers in `math.CA` and `math.GM` (2015–2026) containing explicit, universally quantified, accessible conjectures (`"we conjecture"`, `"open problem"`, `"remains open"`) that could be tested computationally and formalized in Lean 4 + Mathlib.

## 2. Alternative Candidates Tested and Set Aside

1. **Wisniewska (2025), `arXiv:2512.07028v1` (Gurland’s ratio Open Problems 1–2):**
   - Analytical check showed $|x - y| < x + y < 2 + x + y$ for all $x, y > 0$, so the Hurwitz zeta series converges to $\ln \mathcal{G}_\star(x, y)$ universally. Appears *true*, not disprovable.
2. **Ash, Catoiu, and Fejzić (2022), `arXiv:2211.09209v1` (Gaussian Riemann Derivatives, Conjectures A & B):**
   - Conjectures are negated implications ($\exists f$ such that ...), which are not refuted by a single counterexample function.
3. **Dou et al. (2022), `arXiv:2212.02496v1` (Cosine Sign Correlation, `n = 4`):**
   - Fast numpy search over `(a₁, a₂, a₃, a₄)` with `a₁ ∈ {1, 2, 3, 5, 7}`, `a₂ < 30`, `a₃ < a₄ ≤ 200` (and `(1, 3, c, d)` up to `220`) found no tuple strictly smaller than `P(1, 3, 11, 33) = 1/33`.
4. **Hagelstein, Kosz, and Stempak (2024), `arXiv:2407.06734v3` (Conjecture `Δ`, centered maximal operator variation):**
   - Random, piecewise-constant, and adversarial discrete sequence tests found no violation of $\operatorname{Var}(MF) \le \operatorname{Var}(F) - \frac{1}{2}||F(\infty)| - |F(-\infty)||$.
5. **González-Riquelme, Kovač, and Madrid (2026), `arXiv:2603.12462v1` (Conjecture 1.2, path graphs `Pₙ`):**
   - Exhaustive binary checks for `n = 11, 12, 13` and differential evolution searches up to `n = 40` found maximum ratio `1 - 1/n` (attained by `e₀`).
   - *(Note: an apparent `+3e-6` float artifact during DE was caught by exact `fractions.Fraction` arithmetic and traced to catastrophic cancellation from adding a large constant shift `~279.5`.)*
6. **Chamberland–Meisters (1998) Conjecture 2.1 & Fasi–Higham (2019) Conjecture 3.2:**
   - Verified via web/arXiv search to have already been disproved in 2026; excluded.

## 3. Breakthrough: Javaheri (2026), Conjecture 1.3 (`arXiv:2610.33653v1`)

- Abstract immediately stood out because it conjectured equality between a **global** threshold `N(a, b)` and a **local** second-variation threshold `N*(a, b)`.
- Inspection of Section 8 showed all ten tabulated tests satisfied `b/a ≤ 3` and `a + b ≤ 5.5`.
- A 2-second Python scan of 228 pairs `(a, b)` at `n = N*(a, b)` using random log-normal vectors produced three immediate counterexamples:
  - `(0.2, 2.5)`, `n = 3`, ratio `≈ 1.00116`
  - `(0.3, 3.0)`, `n = 3`, ratio `≈ 1.00306`
  - `(0.8, 5.0)`, `n = 3`, ratio `≈ 1.00398`
- Restricting to integer exponents `a, b ∈ ℕ` with `a + b` odd (so `c = (a + b + 1)/2 ∈ ℕ`) yielded:
  - `(a, b, c) = (1, 6, 4)`, `n = 3` (boundary: `36 = 36`), minimal integer triple **`(2, 3, 4)`**.
  - `(a, b, c) = (2, 9, 6)`, `n = 3` (**strict interior:** `100 < 108`), minimal integer triple **`(5, 6, 7)`**.
  - `(a, b, c) = (1, 4, 3)`, `n = 4` (boundary: `16 = 16`), minimal integer quadruple **`(7, 7, 9, 10)`**.
- Exact polynomial division verified `n = 2` holds universally for `(2, 9)` and `(1, 6)`.
- Exact Taylor expansion of `F_{2,9,3}(1, 1+t, 1+2t)` confirmed `[t²] = -12` (matching Javaheri’s Eq. `(4.1)`), `[t³] = +69`, `[t⁴] = +441`, explaining why the strict local maximum at `t = 0` is overtaken on `t ∈ (0.1103, 0.2158)`.

## 4. Formal Verification & Follow-Up: Symmetric Cases and Large-`n` Sweep

- Installed Lean 4 (`v4.37.1`) and Mathlib (`v4.37.1`, rev `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
- Formalized definitions and `ConjectureMain` in `lean/Conjecture.lean` and all three asymmetric counterexamples, exact `NVal`/`NStar` determinations, and the descent lemma in `lean/Counterexample.lean`.
- Tested candidate corrected versions of Conjecture 1.3:
  - Discovered the symmetric boundary counterexample at `(a, b) = (1/4, 1/4)`, `n = 4`, via the two-mode quartic expansion `[t⁴] = -28 + 48s - 16s² = 8 - 16(s - 3/2)²`, yielding the integer witness `y = (10, 11, 13, 11)` (`34,328,558 > 34,327,881`).
  - Lifted it to the strict interior `aSym = 125001/500000 = 0.250002` using Bernoulli’s inequality (`one_add_mul_le_pow`).
  - Swept 22+ points inside triangle region `(1.4)` (`n = 4–15`) and 24+ boundary points at `n = 5, 6, 7, 8` (both lower and upper branches across `a ∈ [0.02, 3.0]`); 0 violations found.
  - Formalized the two symmetric disproofs and the three open corrected conjectures (`TriangleConjecture`, `SymmetricTriangleConjecture`, `LargeNConjecture`) in `lean/SymmetricCounterexample.lean`.
- Verified `lake build` (6707 jobs, exit 0), zero `sorry`/`admit`/custom axioms, and clean `#print axioms` output across all 9 headline theorems (`[propext, Classical.choice, Quot.sound]`).
