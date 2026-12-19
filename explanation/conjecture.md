# Understanding the Original Conjecture

## Exact Statement

From Mohammad Javaheri, *"A new arrangement inequality (revised and extended version)"*, [arXiv:2610.33653v1](https://arxiv.org/abs/2610.33653v1) (October 24, 2026), Section 1:

Let $a, b \ge 0$ be real numbers, and set $c = \frac{a + b + 1}{2}$. For an integer $n \ge 1$ and nonnegative reals $x_1, \dots, x_n \ge 0$ (indices modulo $n$), consider Equation `(1.1)`:

$$\sum_{i=1}^n x_i \sum_{i=1}^n x_i^a x_{i+1}^b  \le  \left(\sum_{i=1}^n x_i^c\right)^2.$$

Define:
- **$N(a, b)$:** the largest integer $n \ge 1$ such that `(1.1)` holds for *all* nonnegative $n$-tuples $x_1, \dots, x_n \ge 0$. (When $a + b = 1$, `(1.1)` holds for all $n$, so $N(a, b) = \infty$.)
- **$N^{\ast}(a, b)$:**

  $$N^{\ast}(a, b) = \max\left\lbrace  n \ge 1 : n = 1  \text{ or }  (a + b - 1)^2 \le 8ab \sin^2\frac{\pi}{n} \right\rbrace.$$

> **Conjecture 1.3 (`conj:main`):**
> $N(a, b) = N^{\ast}(a, b)$ for all $a, b \ge 0$ with $a + b \neq 1$.

---

## Plain-English Interpretation

Take any two nonnegative exponents $a$ and $b$ (not summing to $1$). As you increase the number of variables $n$:
- For small $n$, the cyclic inequality `(1.1)` tends to hold for every nonnegative list of $n$ numbers.
- Once $n$ gets too large, you can find lists of $n$ numbers that violate it.
- $N(a, b)$ is the **true** cutoff length where the inequality stops holding universally.
- $N^{\ast}(a, b)$ is the **predicted** cutoff length obtained purely by checking whether small wiggles around $(1, 1, \dots, 1)$ can break the inequality.

Conjecture 1.3 asks: **Is the true cutoff always equal to the small-wiggle cutoff?**

---

## Every Assumption Listed Explicitly

1. $a \in \mathbb{R}$ and $a \ge 0$.
2. $b \in \mathbb{R}$ and $b \ge 0$.
3. $a + b \neq 1$ (because when $a + b = 1$, $c = 1$, and `(1.1)` reduces to the classical rearrangement inequality, holding for all $n$).
4. In `(1.1)`, $x_1, \dots, x_n \in \mathbb{R}$ with $x_i \ge 0$ for all $i$.
5. Indices are cyclic: $x_{n+1} = x_1$.
6. $c = \frac{a + b + 1}{2}$ (chosen so both sides have the same total degree $2c = 1 + a + b$).

Notice there is **no** assumption that $a = b$, and **no** assumption that $(a, b)$ lies in the triangle region $b \le a + 1, \enspace  a \le b + 1, \enspace  1 \le a + b$.

---

## Why Someone Might Reasonably Believe It Is True

1. **Exact match for the flagship case $(a, b) = (1, 1)$:** Javaheri proved $N(1, 1) = 8 = N^{\ast}(1, 1)$ with a substantial, computer-assisted proof!
2. **Exact match on boundary axes:** When $a = 0$ or $b = 0$ (and $a + b \neq 1$), Cauchy–Schwarz is reversed for $n = 2$, so $N(a, b) = 1 = N^{\ast}(a, b)$.
3. **Exact match inside the triangle region when $N^{\ast}(a, b) = 4$:** Proposition 3.1 proves `(1.1)` holds for $n = 4$ whenever $b \le a + 1, a \le b + 1, 1 \le a + b$. Since Theorem 1.2 gives $N(a, b) \le N^{\ast}(a, b)$, any point in that triangle with $N^{\ast} = 4$ automatically has $N = 4 = N^{\ast}$.
4. **Impressive numerical evidence:** In Section 8 of the paper, Javaheri tested ten pairs $(a, b)$ with $3 \le n \le N^{\ast}(a, b) + 1$ using Nelder–Mead and BFGS optimization, plus five $n = 4$ points outside the triangle region (`(0.2, 1.5)`, `(0.1, 1.3)`, `(1, 2.6)`, `(3, 6)`, `(0.05, 0.8)`). Every single test gave `N = N*`!

**The subtle blind spot:** Every one of those ten table entries had $b/a \le 3$ and $a + b \le 5.5$. The conjecture breaks when $b/a$ is larger (like $b/a = 4.5$ at $(2, 9)$, or $b/a = 6$ at $(1, 6)$, or $b/a = 4$ at $(1, 4)$).
