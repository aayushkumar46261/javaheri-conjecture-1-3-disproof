# Reading the Lean 4 Formalization

This guide translates our Lean 4 files (`../lean/Conjecture.lean`, `../lean/Counterexample.lean`, and `../lean/SymmetricCounterexample.lean`) into everyday math so you can read and verify every single line yourself.

---

## Quick Lean 4 Syntax Cheat Sheet

| Lean syntax | Meaning |
|---|---|
| `def Name : Type := ...` | Define a mathematical object or proposition |
| `theorem Name : P := by ...` | Prove proposition `P` using tactics |
| `Fin n` | The finite type `{0, 1, ..., n - 1}` |
| `x : Fin n → ℝ` | An `n`-tuple of real numbers `(x 0, ..., x (n-1))` |
| `![5, 6, 7]` | The explicit 3-tuple `fun 0 => 5, 1 => 6, 2 => 7` |
| `∑ i : Fin n, f i` | $\sum_{i=0}^{n-1} f(i)$ |
| `x ^ a` (for `a : ℝ`) | Real power `Real.rpow x a` |
| `sSup S` | Supremum (least upper bound) of a set `S : Set ℕ` |
| `IsGreatest S m` | `m ∈ S ∧ ∀ n ∈ S, n ≤ m` (i.e. $m = \max S$) |
| `norm_num` | Evaluate concrete numeric expressions and inequalities |
| `ring` | Prove polynomial identities by expanding and simplifying |
| `linarith` / `nlinarith` | Prove linear / simple nonlinear inequalities from hypotheses |
| `positivity` | Prove `0 ≤ expr` or `0 < expr` from nonnegative parts |
| `rw [h]` | Rewrite the goal (or hypothesis) using equality `h` |
| `simp` | Simplify using known rewrite lemmas |
| `omega` | Solve linear arithmetic over natural numbers (`ℕ`) and integers (`ℤ`) |
| `decide` | Prove decidable concrete propositions (like `((0 + 1) % 3) = 1`) |

---

## Part 1: `lean/Conjecture.lean`

### `CyclicIneqHolds`
```lean
def CyclicIneqHolds (a b : ℝ) (n : ℕ) : Prop :=
  ∀ x : Fin n → ℝ,
    (∀ i, 0 ≤ x i) →
    (∑ i : Fin n, x i) *
      (∑ i : Fin n, (x i) ^ a * (x ⟨(i.val + 1) % n, ...⟩) ^ b) ≤
    (∑ i : Fin n, (x i) ^ ((a + b + 1) / 2)) ^ 2
```
- **Mathematically:** This is Javaheri’s Equation `(1.1)` verbatim, for arbitrary real exponents `a, b` and tuple length `n`.
- **Why the proof inside `⟨(i.val + 1) % n, ...⟩`?** To construct a term of type `Fin n`, Lean requires a proof that `(i.val + 1) % n < n`. That holds whenever `n > 0` — and if `n = 0`, `i : Fin 0` is impossible (`Fin.elim0 i`), so the proof works cleanly for every `n : ℕ` without an extra typeclass hypothesis.

### `ValidLengths` and `NVal`
```lean
def ValidLengths (a b : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ CyclicIneqHolds a b n}

noncomputable def NVal (a b : ℝ) : ℕ :=
  sSup (ValidLengths a b)
```
- **Mathematically:** `ValidLengths a b` is $\mathcal{V}(a, b)$ and `NVal a b` is $N(a, b) = \sup \mathcal{V}(a, b)$.
- **Why `noncomputable`?** Because quantifying over all functions `x : Fin n → ℝ` and taking a supremum uses classical logic rather than a computable algorithm. That is standard in Mathlib for real-analysis definitions.

### `StarSet`, `NStar`, and `ConjectureMain`
```lean
def StarSet (a b : ℝ) : Set ℕ :=
  {n : ℕ | n = 1 ∨ (2 ≤ n ∧ (a + b - 1) ^ 2 ≤ 8 * a * b * (Real.sin (Real.pi / n)) ^ 2)}

noncomputable def NStar (a b : ℝ) : ℕ :=
  sSup (StarSet a b)

def ConjectureMain : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≠ 1 → NVal a b = NStar a b
```
- **Mathematically:** `ConjectureMain` is literally Conjecture 1.3 (`conj:main`) of Javaheri (2026).

---

## Part 2: `lean/Counterexample.lean`

### Trigonometric Bounds (`sin_sq_pi_div_le_half`, `sin_sq_pi_div_lt_half`)
- Uses `Real.strictMonoOn_sin` (Mathlib’s theorem that `sin` is strictly increasing on `[-(π/2), π/2]`) and `Real.sin_pi_div_four` (`sin(π/4) = √2 / 2`).
- Corresponds directly to **Lemma 6.1** in `paper/main.tex`.

### `cyclicIneqHolds_one`
- Proves `1 ∈ ValidLengths a b` for all `a, b ≥ 0`, handling `x 0 = 0` and `x 0 > 0` separately using `Real.rpow_add` and `Real.rpow_mul`.

### `dupAt`, `sum_dupAt`, `cycSum_dupAt`
- `dupAt y m j` inserts a second copy of `y m` directly after index `m` to create a `(k + 1)`-tuple.
- `sum_dupAt` uses `Fin.sum_univ_succAbove` to peel off the duplicated entry at index `m + 1`, proving that any sum $\sum f(\tilde{z}^{(m)}_j)$ equals $\sum f(y_i) + f(y_m)$.
- `cycSum_dupAt` peels off index `m` (whose pair is `(y m, y m)`) and verifies every remaining index maps bijectively onto the original cyclic pairs `(y i, y (i+1 mod k))`.

### `descent` and `not_cyclicIneqHolds_of_le`
- **Corresponds to Lemma 6.2** (Javaheri’s Proposition 4.1).
- Key tactics/lemmas:
  - Normalizes `z i := y i / P ^ (1 / c)`.
  - Applies `h (dupAt z m)` for every `m : Fin k`.
  - Applies Mathlib’s `Real.geom_mean_le_arith_mean2_weighted` to prove `A ≤ ∑ i, (z i)^(a + b)`.
  - Uses `Fintype.sum_equiv` with the cyclic shift bijection `cycNext` to show $\sum z_{i+1}^{a+b} = \sum z_i^{a+b}$.
  - Closes `(k + 2) * (S * A) ≤ k + 2` with `nlinarith`, then scales back by `P ^ 2`.
- `not_cyclicIneqHolds_of_le` uses induction on `d` (where `n = m + d`) to propagate failure upward to all `n ≥ m`.

### `not_cyclicIneqHolds_2_9_3`
```lean
theorem not_cyclicIneqHolds_2_9_3 : ¬ CyclicIneqHolds 2 9 3 := by
  intro h
  have hx := h ![5, 6, 7] (by intro i; fin_cases i <;> norm_num)
  ...
  norm_cast at hx
```
- Assumes for contradiction (`intro h`) that the inequality holds for all nonnegative 3-tuples.
- Plugs in `![5, 6, 7]` and checks nonnegativity of all 3 entries with `fin_cases i <;> norm_num`.
- Expands the sum of 3 terms (`Fin.sum_univ_three`), simplifies the cyclic indices with `decide`, and casts the real inequality to integers (`norm_cast at hx`), which Lean immediately discharges because `32406756786 ≤ 32374804900` is false!

### `cyclicIneqHolds_2_9_2`
- Expands the 2-term sums with `Fin.sum_univ_two`.
- Proves the exact algebraic factorization identity `hdiff` using `ring`.
- Proves nonnegativity of the factored right-hand side using `positivity`.
- Closes `LHS ≤ RHS` with `linarith`.

### `NVal_2_9`, `NStar_2_9`, and `disproof_conjecture_main`
```lean
theorem disproof_conjecture_main : ¬ ConjectureMain := by
  intro hconj
  have heq := hconj 2 9 (by norm_num) (by norm_num) (by norm_num)
  rw [NVal_2_9, NStar_2_9] at heq
  norm_num at heq
```
- `isGreatest_validLengths_2_9.csSup_eq` converts `IsGreatest` into `sSup (ValidLengths 2 9) = 2`.
- `isGreatest_starSet_2_9.csSup_eq` converts `IsGreatest` into `sSup (StarSet 2 9) = 3`.
- Assuming `ConjectureMain` forces `2 = 3`, contradiction!

### Secondary Counterexamples
- `NVal_lt_NStar_1_6` repeats the exact same pattern for `(1, 6)` with `![2, 3, 4]`.
- `NVal_lt_NStar_1_4` proves `NStar 1 4 = 4` (using `sin_sq_pi_div_lt_half` for `n ≥ 5`) and `NVal 1 4 ≤ 3` (using `csSup_le`, `cyclicIneqHolds_one`, and `not_cyclicIneqHolds_1_4_4`), hence `NVal 1 4 < NStar 1 4`.

---

## Part 3: `lean/SymmetricCounterexample.lean`

Extends `Conjecture.lean` and `Counterexample.lean` without modifying either file:
- **Refuted symmetric statements:** `SymmetricConjecture` (`a = b ≥ 0`, `2a ≠ 1`) and `SymmetricStrictConjecture` (`a = b > 1/4`, `2a ≠ 1`).
- **Open corrected conjectures** (recorded as unproved `Prop` definitions): `TriangleConjecture`, `SymmetricTriangleConjecture`, and `LargeNConjecture`.
- **`not_cyclicIneqHolds_quarter_4` & `disproof_symmetric_conjecture`:** Plugs `![10 ^ 4, 11 ^ 4, 13 ^ 4, 11 ^ 4]` into `CyclicIneqHolds (1 / 4) (1 / 4) 4`, rewrites `(y ^ 4) ^ (1/4) = y` and `(y ^ 4) ^ (3/4) = y ^ 3`, and discharges `34328558 ≤ 34327881` with `norm_num`.
- **`sin_sq_pi_div_lt_two_fifths`:** Bounds `sin(π / n) ≤ π / n ≤ π / 5 < 3.15 / 5` using `Real.sin_le` and `Real.pi_lt_d2`, giving `sin²(π / n) < 2/5` for all `n ≥ 5`.
- **`not_cyclicIneqHolds_sym_strict_4` & `disproof_symmetric_strict_conjecture`:** Sets `aSym := 125001 / 500000` and `e := 1 / 125000`, bounds `10^e ≤ y_i^e ≤ 13^e`, and derives a contradiction via a generic Bernoulli helper (`one_add_mul_le_pow` quantified over `(q, r, k)` so Lean never unfolds `npowRec` on `62500`).

---

## Trust & Axiom Audit

Lean checks proofs with a tiny trusted kernel. Running `lake env lean Main.lean` checks all nine headline theorems and reports for every single one:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those are Lean’s **three standard foundational axioms** — no `sorryAx`, no custom axioms, and no unverified computation.
