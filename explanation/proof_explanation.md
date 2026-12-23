# Detailed Proof Walkthrough

This guide walks through every single step of our proof that Conjecture 1.3 is false, with no skipped algebra or hidden assumptions.

---

## Logical Roadmap

To prove `ConjectureMain` is false, we need **one** pair `(a, b)` with `a ≥ 0`, `b ≥ 0`, `a + b ≠ 1` such that `N(a, b) ≠ N*(a, b)`.

For `(a, b) = (2, 9)`, we prove four self-contained claims:
1. **Claim A:** $N^{\ast}(2, 9) = 3$ (uses trigonometry: $\sin(\pi/3) = \sqrt{3}/2$ and $\sin^2(\pi/n) \le 1/2$ for $n \ge 4$).
2. **Claim B:** The inequality fails for $n = 3$ at $x = (5, 6, 7)$ (pure integer arithmetic).
3. **Claim C (Descent Lemma):** If the inequality fails at $m$, it fails at *every* $n \ge m$ (weighted AM–GM + duplicating one entry). Combined with Claim B, no $n \ge 3$ belongs to $\mathcal{V}(2, 9)$.
4. **Claim D:** The inequality holds for *all* nonnegative pairs $(u, v)$ at $n = 2$ (exact polynomial factorization). Combined with Claim C, $N(2, 9) = 2$.

Putting Claims A and D together gives $N(2, 9) = 2 \neq 3 = N^{\ast}(2, 9)$, **disproving Conjecture 1.3**.

---

## Step 1: Trigonometric Bound (Lemma 6.1)

**Statement:** For every integer $n \ge 4$, $\sin^2(\pi/n) \le 1/2$. For $n \ge 5$, $\sin^2(\pi/n) < 1/2$.

**Why every step is valid:**
1. Since $n \ge 4 > 0$, dividing the positive number $\pi$ by a larger number yields a smaller number:

   $$0 < \frac{\pi}{n} \le \frac{\pi}{4} < \frac{\pi}{2}.$$

2. On the interval $[-\pi/2, \pi/2]$, $\sin$ is **strictly increasing** (its derivative $\cos\theta > 0$ on $(-\pi/2, \pi/2)$).
3. Therefore $0 \le \sin(\pi/n) \le \sin(\pi/4) = \frac{\sqrt{2}}{2}$.
4. Since both sides are nonnegative, squaring preserves the inequality:

   $$\sin^2\frac{\pi}{n} \le \left(\frac{\sqrt{2}}{2}\right)^2 = \frac{2}{4} = \frac{1}{2}.$$

5. For $n \ge 5$, we have $\pi/n < \pi/4$ strictly, so strict monotonicity gives $\sin(\pi/n) < \sqrt{2}/2$, and squaring two nonnegative numbers preserves strict inequality: $\sin^2(\pi/n) < 1/2$.

---

## Step 2: Computing $N^{\ast}(2, 9) = 3$

Recall:

$$\mathcal{S}(2, 9) = \left\lbrace  n \in \mathbb{N} : n = 1  \text{ or }  \left( n \ge 2 \text{ and } 100 \le 144 \sin^2\frac{\pi}{n} \right) \right\rbrace.$$

- **Show $3 \in \mathcal{S}(2, 9)$:**
  $3 \ge 2$, and $\sin(\pi/3) = \sqrt{3}/2$, so

  $$144 \sin^2\frac{\pi}{3} = 144 \cdot \frac{3}{4} = 108 \ge 100.$$

  *(In fact, $108 > 100$ strictly!)*
- **Show every $n \in \mathcal{S}(2, 9)$ satisfies $n \le 3$:**
  - If $n = 1$, then $1 \le 3$.
  - Otherwise $n \ge 2$ and $100 \le 144 \sin^2(\pi/n)$. Suppose for contradiction that $n > 3$, i.e., $n \ge 4$. By Step 1, $\sin^2(\pi/n) \le 1/2$, so

    $$144 \sin^2\frac{\pi}{n} \le 144 \cdot \frac{1}{2} = 72 < 100,$$

    contradicting $100 \le 144 \sin^2(\pi/n)$!
- Since $3$ is both in $\mathcal{S}(2, 9)$ and an upper bound for $\mathcal{S}(2, 9)$, it is the **maximum** (and supremum): $N^{\ast}(2, 9) = 3$.

---

## Step 3: Checking Failure at $n = 3$

Set $x = (5, 6, 7)$. Every entry is nonnegative ($5, 6, 7 \ge 0$), and $c = \frac{2+9+1}{2} = 6$.
- $S = 5 + 6 + 7 = 18$.
- $A = 5^2 \cdot 6^9 + 6^2 \cdot 7^9 + 7^2 \cdot 5^9$:
  - $6^9 = 10{,}077{,}696 \implies 25 \cdot 6^9 = 251{,}942{,}400$.
  - $7^9 = 40{,}353{,}607 \implies 36 \cdot 7^9 = 1{,}452{,}729{,}852$.
  - $5^9 = 1{,}953{,}125 \implies 49 \cdot 5^9 = 95{,}703{,}125$.
  - Sum: $A = 1{,}800{,}375{,}377$.
- $\text{LHS} = 18 \cdot 1{,}800{,}375{,}377 = 32{,}406{,}756{,}786$.
- $P = 5^6 + 6^6 + 7^6 = 15{,}625 + 46{,}656 + 117{,}649 = 179{,}930$.
- $\text{RHS} = 179{,}930^2 = 32{,}374{,}804{,}900$.
- Since $32{,}406{,}756{,}786 > 32{,}374{,}804{,}900$, the inequality fails at $n = 3$.

---

## Step 4: The Descent Lemma (Lemma 6.2)

**Question:** Knowing the inequality fails at $n = 3$ immediately proves $3 \notin \mathcal{V}(2, 9)$, so $N(2, 9) \neq 3$ — *Wait!* Could some *larger* $n$ (like $n = 4$ or $n = 100$) still be in $\mathcal{V}(2, 9)$, making `sSup (ValidLengths 2 9) ≥ 3`?

**No!** The descent lemma proves: if the inequality holds for all $(k+1)$-tuples, it holds for all $k$-tuples.

**The clever trick (Javaheri’s Proposition 4.1):**
Take any $y = (y_1, \dots, y_k) \in [0, \infty)^k$, and let $P = \sum_{i=1}^k y_i^c$.
1. If $P = 0$, every $y_i = 0$ (since $c > 0$), so $0 \le 0$ holds trivially.
2. If $P > 0$, rescale $z_i = y_i / P^{1/c}$. Because $F$ is homogeneous, proving the inequality for $y$ is equivalent to proving $SA \le 1$ for $z$, where $\sum z_i^c = 1$, $S = \sum z_i$, and $A = \sum z_i^a z_{i+1}^b$.
3. For each index $m \in \lbrace 1, \dots, k\rbrace$, **duplicate entry $z_m$** right after itself:

   $$\tilde{z}^{(m)} = (z_1, \dots, z_m, z_m, z_{m+1}, \dots, z_k).$$

   Check how each of the three sums changes:
   - Linear sum: adds one $z_m$ $\implies S + z_m$.
   - $c$-power sum: adds one $z_m^c$ $\implies 1 + z_m^c$.
   - Cyclic $(a, b)$-sum: the old pair $(z_m, z_{m+1})$ is still adjacent, and one new pair $(z_m, z_m)$ appears $\implies A + z_m^a z_m^b = A + z_m^{a+b}$! *(Even when $z_m = 0$, since $a + b > 0$, both sides equal $0$.)*
4. Apply the $(k+1)$-tuple inequality to $\tilde{z}^{(m)}$:

   $$(S + z_m)(A + z_m^{a+b}) \le (1 + z_m^c)^2.$$

   Expand both sides:

   $$SA + S z_m^{a+b} + A z_m + z_m^{1+a+b} \le 1 + 2 z_m^c + z_m^{2c}.$$

   Since $1 + a + b = 2c$, the highest powers $z_m^{1+a+b}$ and $z_m^{2c}$ **cancel identically**!
5. Sum over all $m = 1, \dots, k$ (using $\sum z_m = S$ and $\sum z_m^c = 1$):

   $$kSA + S \sum_{m=1}^k z_m^{a+b} + AS \le k + 2.$$

6. Bound $\sum z_m^{a+b}$ from below using **weighted AM–GM** with weights $\frac{a}{a+b} + \frac{b}{a+b} = 1$:

   $$z_i^a z_{i+1}^b = (z_i^{a+b})^{\frac{a}{a+b}} (z_{i+1}^{a+b})^{\frac{b}{a+b}} \le \frac{a}{a+b} z_i^{a+b} + \frac{b}{a+b} z_{i+1}^{a+b}.$$

   Summing over all $i$ (every $z_i^{a+b}$ appears once with weight $\frac{a}{a+b}$ and once with weight $\frac{b}{a+b}$, because $i \mapsto i+1 \pmod k$ is a bijection!) yields:

   $$A \le \sum_{i=1}^k z_i^{a+b}.$$

7. Substitute $S \cdot A \le S \sum z_m^{a+b}$ (valid since $S \ge 0$):

   $$kSA + SA + SA = (k + 2)SA \le k + 2 \implies SA \le 1!$$

8. By contrapositive and induction: since `(1.1)` fails at $n = 3$, it fails at **every** $n \ge 3$!

---

## Step 5: Proving $n = 2$ Holds for $(2, 9)$ (Exact Factorization)

For $n = 2$ and $x = (u, v)$ with $u, v \ge 0$:
- $\text{LHS} = (u + v)(u^2 v^9 + v^2 u^9)$.
- $\text{RHS} = (u^6 + v^6)^2 = u^{12} + 2u^6 v^6 + v^{12}$.

Take their difference:

$$D(u, v) = u^{12} - u^{10}v^2 - u^9v^3 + 2u^6v^6 - u^3v^9 - u^2v^{10} + v^{12}.$$

Since equality holds at $u = v$, we divide by $(u - v)^2 = u^2 - 2uv + v^2$ (synthetic division on $t = u/v$):

$$D(u, v) = (u - v)^2\bigl(u^{10} + 2u^9v + 2u^8v^2 + u^7v^3 - u^5v^5 + u^3v^7 + 2u^2v^8 + 2uv^9 + v^{10}\bigr).$$

Notice the only negative term inside the parentheses is $-u^5v^5$. Group it with its two neighbors:

$$u^7v^3 - u^5v^5 + u^3v^7 = u^3v^3(u^4 - 2u^2v^2 + v^4) + u^5v^5 = u^3v^3(u^2 - v^2)^2 + u^5v^5.$$

Every single term is now manifestly nonnegative for $u, v \ge 0$! Therefore $D(u, v) \ge 0$, so $2 \in \mathcal{V}(2, 9)$, and combined with Step 4 we get **$N(2, 9) = 2 < 3 = N^{\ast}(2, 9)$**.

---

## Step 6: The Other Two Counterexamples

The exact same structure works for:
- **$(a, b) = (1, 6)$, $c = 4$:**
  - $N^{\ast}(1, 6) = 3$ (boundary: $36 = 48 \cdot \frac{3}{4}$).
  - Fails at $n = 3$, $x = (2, 3, 4)$: $126{,}018 > 124{,}609$.
  - Holds at $n = 2$:

    $$(u^4+v^4)^2 - (u+v)(uv^6+vu^6) = (u-v)^2\bigl(u^6 + uv(u^2-v^2)^2 + u^3v^3 + v^6\bigr) \ge 0.$$

  - Hence $N(1, 6) = 2 < 3 = N^{\ast}(1, 6)$.
- **$(a, b) = (1, 4)$, $c = 3$:**
  - $N^{\ast}(1, 4) = 4$ (boundary: $16 = 32 \cdot \frac{1}{2}$, and strict bound $\sin^2(\pi/n) < 1/2$ for $n \ge 5$).
  - Fails at $n = 4$, $x = (7, 7, 9, 10)$: $5{,}832{,}552 > 5{,}832{,}225$.
  - By Step 4, no $n \ge 4$ belongs to $\mathcal{V}(1, 4)$, and since $1 \in \mathcal{V}(1, 4)$, we get $N(1, 4) \le 3 < 4 = N^{\ast}(1, 4)$.
