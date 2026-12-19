# The Counterexamples, Step by Step

We found three all-integer counterexamples to Conjecture 1.3. The **primary** one — $(a, b) = (2, 9)$ — is the strongest because it sits *strictly inside* the second-variation stability region.

---

## Primary Counterexample: $(a, b) = (2, 9)$, $c = 6$, $n = 3$, $x = (5, 6, 7)$

### Step 1: Check every assumption of Conjecture 1.3
- $a = 2 \ge 0$ ✓
- $b = 9 \ge 0$ ✓
- $a + b = 11 \neq 1$ ✓
- $c = \frac{2 + 9 + 1}{2} = 6$ ✓
- $x = (5, 6, 7)$ has all nonnegative entries ($5, 6, 7 \ge 0$) ✓

### Step 2: Compute $N^{\ast}(2, 9)$
Compute the two sides of the threshold condition $(a + b - 1)^2 \le 8ab \sin^2(\pi/n)$:
- $(a + b - 1)^2 = (2 + 9 - 1)^2 = 10^2 = \mathbf{100}$.
- $8ab = 8 \cdot 2 \cdot 9 = \mathbf{144}$.

Now test values of $n$:
- **$n = 2$:** $\sin(\pi/2) = 1 \implies 144 \cdot 1^2 = 144 \ge 100$ (holds).
- **$n = 3$:** $\sin(\pi/3) = \frac{\sqrt{3}}{2} \implies \sin^2(\pi/3) = \frac{3}{4} \implies 144 \cdot \frac{3}{4} = \mathbf{108} > 100$ (**strictly** holds!).
- **$n = 4$:** $\sin(\pi/4) = \frac{\sqrt{2}}{2} \implies \sin^2(\pi/4) = \frac{1}{2} \implies 144 \cdot \frac{1}{2} = \mathbf{72} < 100$ (fails!).
- **$n \ge 5$:** Since $\sin$ increases on $[0, \pi/2]$ and $0 < \frac{\pi}{n} \le \frac{\pi}{4}$, we have $\sin^2(\pi/n) \le \frac{1}{2}$, so $144 \sin^2(\pi/n) \le 72 < 100$ (fails for every $n \ge 4$!).

Therefore **$N^{\ast}(2, 9) = 3$**.

### Step 3: Evaluate the inequality at $x = (5, 6, 7)$
With cyclic indexing, the pairs $(x_i, x_{i+1})$ are $(5, 6)$, $(6, 7)$, and $(7, 5)$:

- **Sum $S(x)$:**

  $$5 + 6 + 7 = 18.$$

- **Cyclic sum $A_{2,9}(x)$:**
  - $5^2 \cdot 6^9 = 25 \cdot 10{,}077{,}696 = 251{,}942{,}400$
  - $6^2 \cdot 7^9 = 36 \cdot 40{,}353{,}607 = 1{,}452{,}729{,}852$
  - $7^2 \cdot 5^9 = 49 \cdot 1{,}953{,}125 = 95{,}703{,}125$
  - Total: $A_{2,9}(x) = 1{,}800{,}375{,}377$.
- **Left-hand side $S(x) A_{2,9}(x)$:**

  $$18 \times 1{,}800{,}375{,}377 = \mathbf{32{,}406{,}756{,}786}.$$

- **Power sum $P_{2,9}(x)$:**
  - $5^6 = 15{,}625$
  - $6^6 = 46{,}656$
  - $7^6 = 117{,}649$
  - Total: $P_{2,9}(x) = 179{,}930$.
- **Right-hand side $P_{2,9}(x)^2$:**

  $$179{,}930^2 = \mathbf{32{,}374{,}804{,}900}.$$

Compare the two sides:

$$\text{LHS} - \text{RHS} = 32{,}406{,}756{,}786 - 32{,}374{,}804{,}900 = \mathbf{+31{,}951{,}886 > 0}.$$

The inequality **fails** at $n = 3$! (Ratio $\text{LHS}/\text{RHS} \approx 1.00098694$.)

### Step 4: Why this happens visually
Look at the slice $x(t) = (1, 1 + t, 1 + 2t)$:
- At $t = 0$, $x(0) = (1, 1, 1)$ gives $F = 0$.
- Near $t = 0$, $F(t) = -12t^2 + 69t^3 + 441t^4 + \cdots$, so $F$ goes **down** on both sides (`F(-0.1) ≈ -0.149`, `F(+0.1) ≈ -0.013`).
- Around $t \approx 0.1103$, the positive cubic term $+69t^3$ and quartic term $+441t^4$ overwhelm $-12t^2$, lifting $F$ **above zero** until $t \approx 0.2158$.
- At $t = 1/5 = 0.2$, $x(1/5) = (1, 6/5, 7/5)$ has $F \approx +0.1309 > 0$. Multiplying by $5$ (using homogeneity!) gives $(5, 6, 7)$!

See `../paper/figures/f_along_line.svg` for a plot of this curve!

---

## How the Counterexample Was Discovered

1. We noticed that Javaheri’s proof of $N(a, b) \le N^{\ast}(a, b)$ uses only a *second-order* (local) test at $(1, \dots, 1)$, and that all pairs tested in Section 8 had relatively small $b/a \le 3$.
2. We wrote a short Python script to sample random log-normal vectors at $n = N^{\ast}(a, b)$ across 228 pairs $(a, b)$ with larger asymmetry $b/a$.
3. Within 2 seconds, it flagged three decimal violations (`(0.2, 2.5)`, `(0.3, 3.0)`, `(0.8, 5.0)` at `n = 3`).
4. Restricting to integer exponents $a, b \in \mathbb{N}$ with $a + b$ odd (so $c \in \mathbb{N}$ is an integer too!) immediately turned up `(1, 6)`, `(2, 9)`, and `(1, 4)`, and a brute-force scan over small positive integers found the clean triples `(2, 3, 4)`, `(5, 6, 7)`, and `(7, 7, 9, 10)`.

---

## Symmetric Counterexamples ($a = b$): Why Even Symmetry Fails

Wait — if $a = b$, the third derivative vanishes for $n = 4$ by symmetry. So could symmetry save Conjecture 1.3? **No!**

### 1. Boundary: $(a, b) = (1/4, 1/4)$, $c = 3/4$, $n = 4$
Here $(2a - 1)^2 = 1/4 = 4a^2$, and for $n \ge 5$, $\sin^2(\pi/n) < 1/2$, so $N^{\ast}(1/4, 1/4) = 4$.

Set $x_i = y_i^4$ so the inequality becomes $\sum y_i^4 \sum y_i y_{i+1} \le (\sum y_i^3)^2$. Along the two-mode curve

$$y(t) = (1, 1, 1, 1) + t(-1, 0, 1, 0) + s t^2 (1, -1, 1, -1),$$

the $t^0, t^1, t^2, t^3$ terms all vanish, and the $t^4$ coefficient is $-28 + 48s - 16s^2 = 8 - 16(s - 3/2)^2$. So a pure wave ($s = 0$) looks fine ($-28 < 0$), but adding the second harmonic ($s = 3/2$) flips it positive ($+8 > 0$)!

For $y = (10, 11, 13, 11)$, i.e. $x = (10^4, 11^4, 13^4, 11^4)$:
- $S(x) = 10^4 + 11^4 + 13^4 + 11^4 = 67{,}843$
- $A(x) = 10 \cdot 11 + 11 \cdot 13 + 13 \cdot 11 + 11 \cdot 10 = 506$
- $\text{LHS} = 67{,}843 \times 506 = \mathbf{34{,}328{,}558}$
- $P(x) = 10^3 + 11^3 + 13^3 + 11^3 = 5{,}859$
- $\text{RHS} = 5{,}859^2 = \mathbf{34{,}327{,}881}$
- $\text{LHS} - \text{RHS} = \mathbf{+677 > 0}$, so $N(1/4, 1/4) \le 3 < 4 = N^{\ast}(1/4, 1/4)$.

### 2. Strict Interior: $a = b = a_{\text{sym}} = 125001/500000 = 0.250002$
Let $e = 4(a_{\text{sym}} - 1/4) = 1/125000$. Strictly inside the $N^{\ast} = 4$ region:
- $(2a_{\text{sym}} - 1)^2 = 0.249996000016 < 0.250004000016 = 4a_{\text{sym}}^2$, while for $n \ge 5$, $\sin^2(\pi/n) < (3.15/5)^2 < 2/5$, giving $N^{\ast}(a_{\text{sym}}, a_{\text{sym}}) = 4$.
- On the same vector $x = (10^4, 11^4, 13^4, 11^4)$ (with $y_i \in [10, 13]$), we have $\text{LHS} \ge 34{,}328{,}558 \cdot (10^e)^2$ and $\text{RHS} \le 34{,}327{,}881 \cdot (13^e)^2$.
- If $\text{LHS} \le \text{RHS}$, raising $34{,}328{,}558 / 34{,}327{,}881 \le (13/10)^{2e}$ to the $62{,}500$-th power gives $(1 + 677/34{,}327{,}881)^{62500} \le 13/10$.
- By Bernoulli’s inequality, the left side is at least $1 + 62{,}500 \cdot 677 / 34{,}327{,}881 \approx 2.2326 > 1.3$ — contradiction!

---

## Summary of All Five Counterexamples

| $(a, b)$ | $c$ | $n$ | $x$ | LHS | RHS | LHS $-$ RHS | Threshold | Status |
|---|---|---|---|---:|---:|---:|---|---|
| **$(2, 9)$** | $6$ | $3$ | $(5, 6, 7)$ | $32{,}406{,}756{,}786$ | $32{,}374{,}804{,}900$ | $+31{,}951{,}886$ | $100 < 108$ (strict) | $N = 2 < N^{\ast} = 3$ |
| $(1, 6)$ | $4$ | $3$ | $(2, 3, 4)$ | $126{,}018$ | $124{,}609$ | $+1{,}409$ | $36 = 36$ (boundary) | $N = 2 < N^{\ast} = 3$ |
| $(1, 4)$ | $3$ | $4$ | $(7, 7, 9, 10)$ | $5{,}832{,}552$ | $5{,}832{,}225$ | $+327$ | $16 = 16$ (boundary) | $N \le 3 < N^{\ast} = 4$ |
| **$(1/4, 1/4)$** | $3/4$ | $4$ | $(10^4, 11^4, 13^4, 11^4)$ | $34{,}328{,}558$ | $34{,}327{,}881$ | $+677$ | $1/4 = 1/4$ (sym. boundary) | $N \le 3 < N^{\ast} = 4$ |
| **$(a_{\text{sym}}, a_{\text{sym}})$** | $3/4 + \varepsilon$ | $4$ | $(10^4, 11^4, 13^4, 11^4)$ | $\ge 34{,}328{,}558 \cdot 10^{2e}$ | $\le 34{,}327{,}881 \cdot 13^{2e}$ | $> 0$ (Bernoulli) | sym. strict | $N \le 3 < N^{\ast} = 4$ |

Notice that $(1, 6)$ has the smallest numbers to check by hand, while $(2, 9)$ and $(a_{\text{sym}}, a_{\text{sym}})$ are the strongest logically because they lie *strictly inside* the second-variation stability region.
