# Original Paper Reference

## Bibliographic Details

- **Title:** *A new arrangement inequality (revised and extended version)*
- **Author:** Mohammad Javaheri
- **Affiliation:** Department of Mathematics and Statistics, Siena University, 515 Loudon Road, Loudonville, NY 12221, USA (`mjavaheri@siena.edu`)
- **Repository:** arXiv (`math.GM`), [arXiv:2610.33653v1](https://arxiv.org/abs/2610.33653v1)
- **Posted Date:** October 24, 2026 (`2026-10-24T13:09:35Z`)
- **Earlier Published Version:** M. Javaheri, *A new arrangement inequality*, Journal of Inequalities in Pure and Applied Mathematics (J. Inequal. Pure Appl. Math.), Vol. 7 (2006), no. 5, Article 162.
- **MSC (2020):** 26D15, 26D20
- **Disclosure in Source:** The Acknowledgement section of `arXiv:2610.33653v1` explicitly notes: *"This revised version is prepared by an AI assistant (Claude)."*

---

## Exact Locations Verified Against LaTeX Source (`arrangement_revised.tex`)

| Item | Label in Source | Section | Summary |
|---|---|---|---|
| Inequality `(1.1)` | `\label{eq:main}` | Section 1 | $\sum_{i=1}^n x_i \sum_{i=1}^n x_i^a x_{i+1}^b \le (\sum_{i=1}^n x_i^c)^2$, $c = (a+b+1)/2$ |
| Inequality `(1.2)` | `\label{eq:11}` | Section 1 | Special case $a = b = 1$ |
| Theorem `1.1` | `\label{thm:N11}` | Section 1 | $N(1, 1) = 8$ |
| Theorem `1.2` | `\label{thm:upper}` | Section 1 | Second-variation bound $N(a, b) \le N^{\ast}(a, b)$ and strict local maximality |
| Inequality `(1.3)` | `\label{eq:threshold}` | Section 1 | $(a + b - 1)^2 > 8ab \sin^2(\pi / n)$ |
| **Conjecture `1.3`** | **`\label{conj:main}`** | **Section 1** | **$N(a, b) = N^{\ast}(a, b)$ for all $a, b \ge 0$ with $a + b \neq 1$** |
| Triangle region `(1.4)` | `\label{eq:triangle}` | Section 1 | $b \le a + 1, \enspace  a \le b + 1, \enspace  1 \le a + b$ |
| Theorem `1.4` | `\label{thm:rays}` | Section 1 | Monotonicity of $N$ along rays from $a + b = 1$ |
| Theorem `1.5` | `\label{thm:arrangement}` | Section 1 | Rearrangement existence and volume bound |
| Proposition `3.1` | `\label{prop:n4}` | Section 3 | Inequality `(1.1)` holds for $n = 4$ in the triangle region `(1.4)` |
| Proposition `4.1` | `\label{prop:finite}` | Section 4 | Finiteness for $a + b \neq 1$ and descent $(k + 1) \implies k$ |
| Corollary `4.2` | `\label{cor:examples}` | Section 4 | $N(1, 1) \le 8$, $N(0, b) = 1$ ($b \neq 1$), upper bound on $N(a, b)$ |
| Lemma `4.3` | `\label{lem:sqrt-triangle}` | Section 4 | $N^{\ast}(a, b) \ge 4 \iff \sqrt{a}, \sqrt{b}, 1$ form a triangle |
| Quadratic form `(4.1)` | `\label{eq:quadform}` | Section 4 | Explicit second variation around $(1, \dots, 1)$ |
| Numerical evidence | `\label{sec:conj}` | Section 8 | Table of 10 tested pairs plus 5 points at $n = 4$ |

*(Note: exact PDF page numbers were not checked because we inspected the arXiv LaTeX source file directly rather than rendering the author's PDF.)*

---

## Key Points Checked Independently

1. Confirmed `Conjecture 1.3` has **no** hidden restriction requiring $a = b$ or $(a, b)$ inside the triangle region `(1.4)`.
2. Confirmed the formula for `(4.1)` and the resulting threshold `(1.3)` match the exact Taylor expansion coefficient `[t^2] = -12` for $(a, b) = (2, 9)$ along $x(t) = (1, 1 + t, 1 + 2t)$.
3. Confirmed the descent proof in Proposition `4.1` is valid for all $a, b \ge 0$ with $a + b > 0$ (and formalized it in Lean 4).
