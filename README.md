# Disproof of Javaheri’s Conjecture 1.3 (2026) — Formally Verified in Lean 4

This repository contains a complete, elementary, and formally verified **disproof of Conjecture 1.3** from Mohammad Javaheri’s paper *"A new arrangement inequality (revised and extended version)"* ([arXiv:2610.33653v1](https://arxiv.org/abs/2610.33653v1), October 24, 2026), together with an undergraduate-friendly learning guide and full research documentation.

## Summary of the Result

For $a, b \ge 0$ and $c = (a + b + 1)/2$, consider the cyclic inequality

$$\sum_{i=1}^n x_i \sum_{i=1}^n x_i^a x_{i+1}^b  \le  \left(\sum_{i=1}^n x_i^c\right)^2 \qquad (x_1, \dots, x_n \ge 0, \enspace  x_{n+1} = x_1).$$

Let $N(a, b)$ be the largest $n \ge 1$ for which this holds for all nonnegative $n$-tuples, and let $N^{\ast}(a, b)$ be the second-variation upper bound

$$N^{\ast}(a, b) = \max\left\lbrace n \ge 1 : n = 1  \text{ or }  (a + b - 1)^2 \le 8ab \sin^2\frac{\pi}{n}\right\rbrace.$$

Conjecture 1.3 asserts that $N(a, b) = N^{\ast}(a, b)$ for all $a, b \ge 0$ with $a + b \neq 1$.

We construct five exact counterexamples (three asymmetric, two symmetric):

| `(a, b)` | `c` | `n` | Vector `x` | `LHS` | `RHS` | Threshold | Proved Result |
|---|---|---:|---|---:|---:|---|---|
| **`(2, 9)`** | `6` | `3` | `(5, 6, 7)` | `32,406,756,786` | `32,374,804,900` | `100 < 108` *(strict)* | `N(2, 9) = 2 < 3 = N*(2, 9)` |
| `(1, 6)` | `4` | `3` | `(2, 3, 4)` | `126,018` | `124,609` | `36 = 36` *(boundary)* | `N(1, 6) = 2 < 3 = N*(1, 6)` |
| `(1, 4)` | `3` | `4` | `(7, 7, 9, 10)` | `5,832,552` | `5,832,225` | `16 = 16` *(boundary)* | `N(1, 4) ≤ 3 < 4 = N*(1, 4)` |
| **`(1/4, 1/4)`** | `3/4` | `4` | `(10^4, 11^4, 13^4, 11^4)` | `34,328,558` | `34,327,881` | `1/4 = 1/4` *(boundary, sym.)* | `N(1/4, 1/4) ≤ 3 < 4 = N*(1/4, 1/4)` |
| **`(a_sym, a_sym)`** | `3/4 + ε` | `4` | `(10^4, 11^4, 13^4, 11^4)` | `≥ 34,328,558·10^(2e)` | `≤ 34,327,881·13^(2e)` | strict *(sym., `a_sym = 125001/500000`)* | `N(a_sym, a_sym) ≤ 3 < 4 = N*(a_sym, a_sym)` |

Both `(2, 9)` and `(a_sym, a_sym)` lie **strictly inside** the second-variation stability region, showing that the conjecture fails even for symmetric exponents `a = b` and even when `(1, ..., 1)` is a strict local maximum modulo scaling.

### Open Candidate Corrected Conjectures

The following three restrictions survived all our numerical checks (including 22+ points in the triangle region and 24+ boundary points at `n = 5, 6, 7, 8` with 0 violations) and remain **open** (stated as unproved `Prop` definitions in `lean/SymmetricCounterexample.lean`):

- `TriangleConjecture`: `N(a, b) = N*(a, b)` for `b ≤ a + 1`, `a ≤ b + 1`, `a + b ≥ 1`, `a + b ≠ 1`.
- `SymmetricTriangleConjecture`: `N(a, a) = N*(a, a)` for `a > 1/2`.
- `LargeNConjecture`: `N(a, b) = N*(a, b)` for `N*(a, b) ≥ 5` (`a + b ≠ 1`).

## Contents

- **Paper:** [`paper/main.pdf`](paper/main.pdf) (source: [`paper/main.tex`](paper/main.tex)).
- **Learning guides:** [`explanation/START_HERE.md`](explanation/START_HERE.md), [`background.md`](explanation/background.md), [`conjecture.md`](explanation/conjecture.md), [`counterexample.md`](explanation/counterexample.md), [`proof_explanation.md`](explanation/proof_explanation.md), [`lean_explanation.md`](explanation/lean_explanation.md), and [`glossary.md`](explanation/glossary.md).
- **Lean 4 formalization:** [`lean/Conjecture.lean`](lean/Conjecture.lean), [`lean/Counterexample.lean`](lean/Counterexample.lean), and [`lean/SymmetricCounterexample.lean`](lean/SymmetricCounterexample.lean).
- **Literature:** [`research/literature_review.md`](research/literature_review.md) and [`research/original_paper.md`](research/original_paper.md).

## Repository Structure

```text
.
├── README.md
├── LICENSE
├── CITATION.cff
├── .gitignore
├── paper/
│   ├── main.tex
│   ├── main.pdf
│   ├── references.bib
│   └── figures/
│       ├── generate_figures.py
│       ├── f_along_line.svg
│       └── parameter_region.svg
├── explanation/
│   ├── START_HERE.md
│   ├── background.md
│   ├── conjecture.md
│   ├── counterexample.md
│   ├── proof_explanation.md
│   ├── lean_explanation.md
│   └── glossary.md
├── lean/
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   ├── lean-toolchain
│   ├── Conjecture.lean
│   ├── Counterexample.lean
│   ├── SymmetricCounterexample.lean
│   ├── Main.lean
│   └── proofs/
│       └── README.md
└── research/
    ├── original_paper.md
    └── literature_review.md
```

## Reproducing the Lean 4 Verification

### Prerequisites
- [Git](https://git-scm.com/)
- [elan](https://github.com/leanprover/elan) (Lean toolchain manager)
- Exact versions pinned by this repository:
  - **Lean:** `leanprover/lean4:v4.37.1` (see `lean/lean-toolchain`)
  - **Mathlib:** `v4.37.1`, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (see `lean/lake-manifest.json`)

### Build & Verify

```bash
cd lean
lake exe cache get
lake build
```

To run the summary check and axiom audit in one command:

```bash
lake env lean Main.lean
```

Expected output confirms the types of all nine main theorems and reports:
`depends on axioms: [propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero custom axioms).

### Opening in VS Code
1. Install the **Lean 4** extension (`leanprover.lean4`).
2. Open the **`lean/`** subdirectory (so the extension detects `lean-toolchain` and `lakefile.toml`).
3. Open `Counterexample.lean` and inspect the Infoview panel.

## Compiling the Paper & Figures

With [Tectonic](https://tectonic-typesetting.github.io/):

```bash
cd paper
tectonic -X compile main.tex
```

With standard TeX Live / MiKTeX:

```bash
cd paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

To regenerate the standalone SVG figures in `paper/figures/` (requires Python 3, standard library only):

```bash
python paper/figures/generate_figures.py
```

## License

MIT License — see [`LICENSE`](LICENSE).
