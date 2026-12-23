# Mathematical Background

This guide introduces every mathematical concept used in our disproof, assuming you have completed Calculus I–III and are currently learning real analysis and proofs.

---

## 1. Nonnegative Tuples and Cyclic Indexing

- **Definition:** An $n$-tuple of nonnegative real numbers is a list $x = (x_1, x_2, \dots, x_n)$ with $x_i \ge 0$ for every $i \in \lbrace 1, \dots, n\rbrace$. With **cyclic indexing** (indices taken modulo $n$), the index after $n$ wraps back to $1$, so $x_{n+1} = x_1$.
- **Intuition:** Imagine placing the numbers $x_1, x_2, \dots, x_n$ in order around a clock face. Every number has a unique clockwise neighbor.
- **Simple example:** For $n = 3$ and $x = (5, 6, 7)$, the consecutive cyclic pairs $(x_i, x_{i+1})$ are $(5, 6)$, $(6, 7)$, and $(7, 5)$.
- **How it is used here:** The middle sum $\sum_{i=1}^n x_i^a x_{i+1}^b$ multiplies each entry raised to power $a$ by its clockwise neighbor raised to power $b$. Note that when $a \neq b$, reversing the order around the clock changes the sum!

---

## 2. Homogeneity (Scale Invariance)

- **Definition:** A function $F : [0, \infty)^n \to \mathbb{R}$ is **homogeneous of degree $d$** if

  $$F(\lambda x_1, \dots, \lambda x_n) = \lambda^d F(x_1, \dots, x_n)$$

  for all $\lambda > 0$.
- **Intuition:** Rescaling all inputs by the same positive factor $\lambda$ just multiplies the output by $\lambda^d$. Crucially, since $\lambda^d > 0$, **scaling never changes the sign** (positive, negative, or zero) of $F(x)$.
- **Simple example:** $f(x, y) = x^2 + y^2$ is homogeneous of degree $2$: $f(3x, 3y) = 9(x^2 + y^2)$.
- **How it is used here:** In

  $$F_{a,b,n}(x) = \left(\sum_{i=1}^n x_i\right)\left(\sum_{i=1}^n x_i^a x_{i+1}^b\right) - \left(\sum_{i=1}^n x_i^c\right)^2, \qquad c = \frac{a+b+1}{2},$$

  the first product has total degree $1 + (a + b)$, and the squared sum has degree $2c = 1 + a + b$. So $F$ is homogeneous of degree $2c$. That is why finding a violation at $x = (1, 6/5, 7/5)$ immediately gives the clean integer counterexample $5x = (5, 6, 7)$!

---

## 3. Local vs. Global Maximum (Second Variation)

- **Definition:** For a smooth function $g : \mathbb{R} \to \mathbb{R}$:
  - $t = 0$ is a **strict local maximum** if there exists $\delta > 0$ such that $g(t) < g(0)$ for all $0 < |t| < \delta$.
  - $t = 0$ is a **global maximum** if $g(t) \le g(0)$ for *all* $t \in \mathbb{R}$ (or all $t$ in the domain).
  - The **second variation** at $x_0$ in direction $v$ is the second derivative $\left.\frac{d^2}{d\varepsilon^2} F(x_0 + \varepsilon v)\right|_{\varepsilon=0}$, which appears as the quadratic term $\frac{1}{2} F''(0) \varepsilon^2$ in the Taylor expansion.
- **Intuition:** In Calculus I, $g'(0) = 0$ and $g''(0) < 0$ guarantee the graph curves *downward* right next to $0$—like standing at the top of a hill. It does **not** guarantee there isn't a taller mountain farther away!
- **Simple example:** $g(t) = -t^2 + t^3$ satisfies $g'(0) = 0$ and $g''(0) = -2 < 0$, so $t = 0$ is a strict local maximum. Yet at $t = 2$, $g(2) = -4 + 8 = +4 > 0 = g(0)$.
- **How it is used here:** Javaheri’s $N^{\ast}(a, b)$ checks only whether the quadratic term at $(1, \dots, 1)$ is $\le 0$. For $(a, b) = (2, 9)$ along $x(t) = (1, 1+t, 1+2t)$, the Taylor expansion is

  $$F_{2,9,3}(1, 1+t, 1+2t) = -12t^2 + 69t^3 + 441t^4 + 108t^5 - 4962t^6 + \cdots,$$

  which behaves just like $-t^2 + t^3$: downward near $t = 0$, then positive at $t = 1/5$!

---

## 4. Weighted AM–GM Inequality

- **Definition:** For nonnegative real numbers $u, v \ge 0$ and nonnegative weights $\alpha, \beta \ge 0$ with $\alpha + \beta = 1$,

  $$u^\alpha v^\beta \le \alpha u + \beta v.$$

- **Intuition:** This generalizes the familiar AM–GM inequality $\sqrt{uv} \le \frac{u+v}{2}$ (which is $\alpha = \beta = 1/2$). A weighted geometric mean never exceeds the matching weighted arithmetic mean.
- **Simple example:** With $u = 1$, $v = 8$, $\alpha = 2/3$, $\beta = 1/3$: $1^{2/3} \cdot 8^{1/3} = 2 \le \frac{2}{3}(1) + \frac{1}{3}(8) = \frac{10}{3}$.
- **How it is used here:** In the **descent lemma** (showing that validity for $k + 1$ implies validity for $k$), we choose $\alpha = \frac{a}{a+b}$, $\beta = \frac{b}{a+b}$, $u = z_i^{a+b}$, and $v = z_{i+1}^{a+b}$ to bound

  $$z_i^a z_{i+1}^b \le \frac{a}{a+b} z_i^{a+b} + \frac{b}{a+b} z_{i+1}^{a+b}.$$

---

## 5. Supremum (`sSup`) vs. Maximum (`IsGreatest`)

- **Definition:** For a subset $S \subseteq \mathbb{N}$:
  - $m$ is the **maximum** (in Lean: `IsGreatest S m`) if $m \in S$ and every $n \in S$ satisfies $n \le m$.
  - The **supremum** $\sup S$ (in Lean: `sSup S`) is the *least upper bound* of $S$. When $S$ is nonempty and bounded above in $\mathbb{N}$, its maximum exists and equals $\sup S$.
- **Intuition:** Think of `max` as the largest element *inside* the set.
- **Simple example:** For $S = \lbrace 1, 2, 3\rbrace$, both $\max S$ and $\sup S$ equal $3$.
- **How it is used here:** We define `NVal a b := sSup (ValidLengths a b)` and `NStar a b := sSup (StarSet a b)`. For `(2, 9)` we explicitly prove `IsGreatest (ValidLengths 2 9) 2` and `IsGreatest (StarSet 2 9) 3`, which guarantees `NVal 2 9 = 2` and `NStar 2 9 = 3` cleanly with no edge-case ambiguity.

---

## 6. Polynomial Factorization for Nonnegativity

- **Intuition:** To prove a polynomial $p(u, v) \ge 0$ for all $u, v \ge 0$, an ideal strategy is to rewrite it as a **sum of products of squares and nonnegative monomials**.
- **Simple example:** $u^2 - 2uv + v^2 = (u - v)^2 \ge 0$.
- **How it is used here:** To prove the inequality holds for *all* pairs $(u, v) \ge 0$ at $n = 2$ for $(a, b) = (2, 9)$, we factor $(u^6 + v^6)^2 - (u+v)(u^2v^9 + v^2u^9)$ as $(u - v)^2$ times a sum of visibly nonnegative terms!
