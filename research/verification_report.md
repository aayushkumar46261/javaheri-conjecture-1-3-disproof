# Independent Verification Report

**Audit Date:** December 18, 2026.

## 1. What Has Been Independently Verified

| Item | Method | Result |
|---|---|---|
| Exact statement & numbering of Conjecture 1.3 | Direct inspection of `arrangement_revised.tex` from `arXiv:2610.33653v1` | Verified: Section 1, Eq. `(1.1)`, Thm. `1.2`, Eq. `(1.3)`, Conj. `1.3`, Prop. `4.1`, Eq. `(4.1)`, Lemma `4.3` |
| Arithmetic for `(2, 9, 6)`, `n = 3`, `x = (5, 6, 7)` | Python exact integer arithmetic **and** Lean 4 `norm_cast` | `32,406,756,786 > 32,374,804,900` (diff `+31,951,886`) |
| Arithmetic for `(1, 6, 4)`, `n = 3`, `x = (2, 3, 4)` | Python exact integer arithmetic **and** Lean 4 `norm_cast` | `126,018 > 124,609` (diff `+1,409`) |
| Arithmetic for `(1, 4, 3)`, `n = 4`, `x = (7, 7, 9, 10)` | Python exact integer arithmetic **and** Lean 4 `norm_cast` | `5,832,552 > 5,832,225` (diff `+327`) |
| Exact Taylor expansion of `F_{2,9,3}(1, 1+t, 1+2t)` | Python exact integer polynomial expansion | `[t⁰]=0, [t¹]=0, [t²]=-12, [t³]=69, [t⁴]=441, [t⁵]=108, [t⁶]=-4962`; matches Eq. `(4.1)` |
| `n = 2` polynomial identities for `(2, 9)` and `(1, 6)` | Python check **and** Lean 4 `ring` + `positivity` | Verified for all `u, v ≥ 0` |
| Descent lemma (`(k+1) → k` for `a, b ≥ 0, a + b > 0`) | Manual proof review **and** Lean 4 theorem `descent` | Verified |
| Exact `N*(2, 9) = 3`, `N*(1, 6) = 3`, `N*(1, 4) = 4` | Manual trig proof **and** Lean 4 `IsGreatest` + `csSup_eq` | Verified |
| Exact `N(2, 9) = 2`, `N(1, 6) = 2`, and `N(1, 4) ≤ 3` | Lean 4 `IsGreatest` / `csSup_le` | Verified |
| Main refutation `¬ ConjectureMain` | Lean 4 `disproof_conjecture_main` | Verified |
| Axiom audit (`#print axioms`) | Lean 4 kernel output | Only `[propext, Classical.choice, Quot.sound]` |
| No `sorry`, `admit`, or custom `axiom` | Regex grep across `Conjecture.lean` and `Counterexample.lean` | 0 matches |
| Faithfulness of `Conjecture.lean` to paper | Manual review | Exact match; `IsGreatest` proofs eliminate `sSup` edge-case ambiguity |
| Previous mistake caught during audit | Corrected prior draft’s exact PDF page refs (omitted since TeX source was inspected) and re-verified exact TikZ plot coordinates in `paper/main.tex` | Fixed |

## 2. What Is *Not* Verified or Remains Uncertain

1. **Not formalized in Lean 4:**
   - Theorem 1.1 (`N(1, 1) = 8`), Theorem 1.2 (general second-variation proof that `N ≤ N*` and strict local maximality), Theorem 1.4 (ray monotonicity), Theorem 1.5 (rearrangements), Proposition 3.1 (`n = 4` in triangle region), and the finiteness half of Proposition 4.1 (`N(a, b) < ∞` for all `a + b ≠ 1`).
   - None of these are needed to prove `¬ ConjectureMain`.
2. **Exact value of `N(1, 4)`:** Only `N(1, 4) ≤ 3` is proved (`N(1, 4) = 3` is plausible but unproved here).
3. **Restricted versions of Conjecture 1.3:** Whether `N(a, b) = N*(a, b)` holds inside the triangle region `(1.4)` or for symmetric `a = b` remains open.
4. **Database coverage:** MathSciNet, zbMATH Open, and private/unindexed sources were not searched; novelty cannot be asserted with absolute certainty.
5. **Minor code note:** In `Counterexample.lean` line 152, `have h1 : m.val ≤ m.val := le_rfl` is an unused local binding retained verbatim from the originally verified build.
