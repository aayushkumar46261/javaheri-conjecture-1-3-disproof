# Start Here: A Guide to This Discovery

Welcome! This repository documents a complete, elementary, and formally verified **disproof of Conjecture 1.3** from Mohammad Javaheri’s October 2026 paper *"A new arrangement inequality (revised and extended version)"* ([arXiv:2610.33653v1](https://arxiv.org/abs/2610.33653v1)).

You do **not** need graduate-level analysis to understand any part of this result. Everything uses single-variable calculus, multivariable calculus (Calculus III), basic algebra, and weighted AM–GM.

---

## What Was Discovered?

We proved that **Conjecture 1.3 is false** — even when restricted to **symmetric** exponents ($a = b$) — by finding five explicit counterexamples (three asymmetric, two symmetric) and verifying every claim in **Lean 4 + Mathlib** with zero `sorry`, zero `admit`, and zero custom axioms.

Our **primary counterexample** is:

- **Exponents:** $a = 2, \enspace  b = 9$ (so $c = \frac{a+b+1}{2} = 6$)
- **Length:** $n = 3$
- **Test vector:** $(x_1, x_2, x_3) = (5, 6, 7)$

At this vector:
- **Left-hand side:** $(5 + 6 + 7)(5^2 \cdot 6^9 + 6^2 \cdot 7^9 + 7^2 \cdot 5^9) = \mathbf{32{,}406{,}756{,}786}$
- **Right-hand side:** $(5^6 + 6^6 + 7^6)^2 = \mathbf{32{,}374{,}804{,}900}$
- **Difference:** $+31{,}951{,}886 > 0$ (the inequality **fails**!)

Even better: at $(a, b) = (2, 9)$ and $n = 3$, the constant vector $(1, 1, 1)$ is a **strict local maximum** according to Calculus III’s second-derivative test ($100 < 108$). Yet the function climbs back above zero farther away at $(5, 6, 7)$!

---

## What Was the Original Conjecture?

Given exponents $a, b \ge 0$ (with $c = (a + b + 1)/2$), consider the cyclic inequality:

$$\sum_{i=1}^n x_i \sum_{i=1}^n x_i^a x_{i+1}^b  \le  \left(\sum_{i=1}^n x_i^c\right)^2 \qquad (x_1, \dots, x_n \ge 0, \text{ indices mod } n).$$

- Let $N(a, b)$ be the **largest** $n$ for which this inequality holds for **all** nonnegative $n$-tuples.
- Let $N^{\ast}(a, b)$ be the **largest** $n \ge 1$ satisfying either $n = 1$ or $(a + b - 1)^2 \le 8ab \sin^2(\pi/n)$ — an explicit threshold found by checking the **second derivative (Hessian)** at $(1, 1, \dots, 1)$.

**Conjecture 1.3** claimed: for all $a, b \ge 0$ with $a + b \neq 1$, **$N(a, b) = N^{\ast}(a, b)$**.

---

## Why Does It Matter?

It is a crystal-clear, published example of a fundamental lesson from Calculus III and real analysis:

> **A strict local maximum is not automatically a global maximum.**

Javaheri’s local second-variation test ($N^{\ast}$) correctly guarantees when the inequality *fails* near $(1, \dots, 1)$, so $N(a, b) \le N^{\ast}(a, b)$ is always true. Conjecture 1.3 guessed the converse—that if $(1, \dots, 1)$ is a local maximum, then no vector anywhere can violate the inequality. Our counterexample $(2, 9)$ proves that guess is false even in the strict interior where the second variation is strictly negative definite.

---

## What Does the Result Actually Establish?

1. **Definitely established (mathematically AND in Lean 4):**
   - `N(2, 9) = 2 < 3 = N*(2, 9)` (strict interior failure at `x = (5, 6, 7)`).
   - `N(1, 6) = 2 < 3 = N*(1, 6)` (boundary failure at `x = (2, 3, 4)`).
   - `N(1, 4) ≤ 3 < 4 = N*(1, 4)` (boundary failure at `n = 4`, `x = (7, 7, 9, 10)`).
   - `N(1/4, 1/4) ≤ 3 < 4 = N*(1/4, 1/4)` (symmetric boundary failure at `n = 4`, `x = (10^4, 11^4, 13^4, 11^4)`).
   - `N(a_sym, a_sym) ≤ 3 < 4 = N*(a_sym, a_sym)` for `a_sym = 125001/500000 = 0.250002` (symmetric strict-interior failure, same vector!).
   - Therefore `ConjectureMain`, `SymmetricConjecture`, and `SymmetricStrictConjecture` are all **false**.
2. **Not established (still open):**
   - We did **not** determine the exact values of $N(1, 4)$, $N(1/4, 1/4)$, or $N(a_{\text{sym}}, a_{\text{sym}})$ (only that each is $\le 3$).
   - Three restricted versions remain **open** (0 violations in our numerical tests): the triangle region ($b \le a + 1, \enspace  a \le b + 1, \enspace  a + b \ge 1$), the symmetric triangle ($a = b > 1/2$), and the large-$n$ threshold ($N^{\ast}(a, b) \ge 5$).
   - Novelty is assessed only relative to arXiv and web searches through December 18, 2026 (see `../research/literature_review.md`).

---

## Recommended Reading Order

1. **`START_HERE.md`** *(you are here)* — big picture in 2 minutes.
2. **`background.md`** — gentle definitions of cyclic sums, homogeneity, second variation, weighted AM–GM, and $\sup / \max$.
3. **`conjecture.md`** — every hypothesis and detail of Conjecture 1.3 and why it sounded reasonable.
4. **`counterexample.md`** — how `(2, 9)`, `(1, 6)`, and `(1, 4)` work and every single calculation checked by hand.
5. **`proof_explanation.md`** — step-by-step walkthrough of the entire proof (including the `n = 2` factorization and the descent lemma).
6. **`lean_explanation.md`** — line-by-line guide to reading `../lean/Conjecture.lean` and `../lean/Counterexample.lean`.
7. **`glossary.md`** — quick reference for every mathematical and Lean term.

Once you have read the learning guide, explore:
- **`../paper/main.pdf`** (and `../paper/main.tex`) — the formal academic paper.
- **`../research/`** — original paper notes, literature review, discovery log, and verification audit.
- **`../lean/`** — the compiling Lean 4 + Mathlib source code.
