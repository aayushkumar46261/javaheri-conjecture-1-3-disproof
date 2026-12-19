import Counterexample
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Symmetric Counterexamples (Boundary and Strict Interior) & Refined Conjecture Statements

This module extends `Conjecture.lean` and `Counterexample.lean` (without modifying them)
by formally proving that Conjecture 1.3 fails even under the **symmetric** restriction
`a = b`, both on the second-variation boundary (`a = b = 1/4`) and strictly inside the
stability region (`a = b = 125001/500000 = 0.250002`, where `(2a - 1)^2 < 4a^2`).

We also record (as unproved `Prop` definitions) the three remaining open corrected
conjectures that survive all our numerical tests:
- `TriangleConjecture` (restricting to Javaheri's triangle region `(1.4)`),
- `SymmetricTriangleConjecture` (restricting to `a = b > 1/2`),
- `LargeNConjecture` (restricting to `N*(a, b) ≥ 5`).
-/

namespace JavaheriArrangement

open scoped BigOperators

/-! ## Refined Conjecture Statements (Refuted vs. Open) -/

/-- Disproved candidate: restricting Conjecture 1.3 to symmetric exponents `a = b`. -/
def SymmetricConjecture : Prop :=
  ∀ a : ℝ, 0 ≤ a → 2 * a ≠ 1 → NVal a a = NStar a a

/-- Disproved candidate: restricting to symmetric exponents AND strict second variation
at `n = N*(a, a)` (here specialized to `n = 4`: `(2a - 1)^2 < 4a^2`, i.e. `a > 1/4`). -/
def SymmetricStrictConjecture : Prop :=
  ∀ a : ℝ, 1 / 4 < a → 2 * a ≠ 1 → NVal a a = NStar a a

/-- OPEN corrected conjecture (1): Conjecture 1.3 restricted to triangle region `(1.4)`. -/
def TriangleConjecture : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    b ≤ a + 1 → a ≤ b + 1 → 1 ≤ a + b → a + b ≠ 1 →
    NVal a b = NStar a b

/-- OPEN corrected conjecture (2): symmetric slice of `TriangleConjecture` (`a = b > 1/2`). -/
def SymmetricTriangleConjecture : Prop :=
  ∀ a : ℝ, 1 / 2 < a → NVal a a = NStar a a

/-- OPEN corrected conjecture (3): large-`n` threshold (`N*(a, b) ≥ 5`). -/
def LargeNConjecture : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≠ 1 → 5 ≤ NStar a b → NVal a b = NStar a b

/-! ## Helper: Concrete Upper Bound on `sin^2(π / n)` for `n ≥ 5` -/

lemma sin_sq_pi_div_lt_two_fifths {n : ℕ} (hn : 5 ≤ n) :
    (Real.sin (Real.pi / n)) ^ 2 < 2 / 5 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ Real.pi / n := div_nonneg Real.pi_pos.le hn_pos.le
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by
      have := Real.pi_pos
      exact (div_le_self this.le (by exact_mod_cast (by omega : 1 ≤ n))))
  have hsin_le : Real.sin (Real.pi / n) ≤ Real.pi / n := Real.sin_le h0
  have hpi_lt : Real.pi / n < 3.15 / 5 := by
    calc Real.pi / n ≤ Real.pi / 5 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn_ge
      _ < 3.15 / 5 := div_lt_div_of_pos_right Real.pi_lt_d2 (by norm_num)
  have hsq : (Real.sin (Real.pi / n)) ^ 2 < (3.15 / 5 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (lt_of_le_of_lt hsin_le hpi_lt) hsin_nonneg (by norm_num)
  linarith

/-! ## Exact Symmetric Counterexample (Boundary): `(a, b) = (1/4, 1/4)`, `n = 4` -/

/-- Helper: for `y : ℝ` with `0 ≤ y`, `(y^4)^(1/4) = y` and `(y^4)^(3/4) = y^3`. -/
private lemma rpow_four_quarter {y : ℝ} (hy : 0 ≤ y) : (y ^ 4) ^ ((1 : ℝ) / 4) = y := by
  have : (y ^ 4 : ℝ) = y ^ (4 : ℝ) := by norm_cast
  rw [this, ← Real.rpow_mul hy]
  norm_num

private lemma rpow_four_three_quarters {y : ℝ} (hy : 0 ≤ y) : (y ^ 4) ^ ((3 : ℝ) / 4) = y ^ 3 := by
  have : (y ^ 4 : ℝ) = y ^ (4 : ℝ) := by norm_cast
  rw [this, ← Real.rpow_mul hy]
  norm_num

theorem not_cyclicIneqHolds_quarter_4 : ¬ CyclicIneqHolds (1 / 4) (1 / 4) 4 := by
  intro h
  let x : Fin 4 → ℝ := ![10 ^ 4, 11 ^ 4, 13 ^ 4, 11 ^ 4]
  have hx := h x (by intro i; fin_cases i <;> norm_num [x])
  have hc : ((1 / 4 : ℝ) + 1 / 4 + 1) / 2 = (3 : ℝ) / 4 := by norm_num
  rw [hc] at hx
  simp only [Fin.sum_univ_four, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx
  have h01 : (⟨((0 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 1 := by decide
  have h12 : (⟨((1 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 2 := by decide
  have h23 : (⟨((2 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 3 := by decide
  have h30 : (⟨((3 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 0 := by decide
  rw [h01, h12, h23, h30] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx
  rw [rpow_four_quarter (by norm_num), rpow_four_quarter (by norm_num),
      rpow_four_quarter (by norm_num),
      rpow_four_three_quarters (by norm_num), rpow_four_three_quarters (by norm_num),
      rpow_four_three_quarters (by norm_num)] at hx
  norm_num at hx

theorem isGreatest_starSet_quarter : IsGreatest (StarSet (1 / 4) (1 / 4)) 4 := by
  constructor
  · right
    refine ⟨by norm_num, ?_⟩
    rw [show (Real.pi / (4 : ℕ)) = Real.pi / 4 by norm_num, Real.sin_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · intro n hn
    rcases hn with rfl | ⟨_, hcond⟩
    · norm_num
    · by_contra hgt
      push Not at hgt
      have hsin : (Real.sin (Real.pi / n)) ^ 2 < 1 / 2 := sin_sq_pi_div_lt_half (by omega)
      nlinarith

theorem NStar_quarter : NStar (1 / 4) (1 / 4) = 4 :=
  isGreatest_starSet_quarter.csSup_eq

theorem NVal_le_three_quarter : NVal (1 / 4) (1 / 4) ≤ 3 := by
  have hne : (ValidLengths (1 / 4) (1 / 4)).Nonempty :=
    ⟨1, le_rfl, cyclicIneqHolds_one (1 / 4) (1 / 4) (by norm_num) (by norm_num)⟩
  refine csSup_le hne fun n ⟨_, hn⟩ => ?_
  by_contra hgt
  push Not at hgt
  exact not_cyclicIneqHolds_of_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega : 4 ≤ n) not_cyclicIneqHolds_quarter_4 hn

theorem NVal_lt_NStar_quarter : NVal (1 / 4) (1 / 4) < NStar (1 / 4) (1 / 4) := by
  rw [NStar_quarter]
  exact lt_of_le_of_lt NVal_le_three_quarter (by norm_num)

/-- Even restricting Conjecture 1.3 to symmetric exponents `a = b` is FALSE. -/
theorem disproof_symmetric_conjecture : ¬ SymmetricConjecture := by
  intro hsym
  have heq := hsym (1 / 4) (by norm_num) (by norm_num)
  have hlt := NVal_lt_NStar_quarter
  omega

/-! ## Strict-Interior Symmetric Counterexample: `a = b = 125001/500000 = 0.250002`, `n = 4` -/

/-- Exact rational exponent `a₀ = 1/4 + 1/500000 = 125001/500000`. -/
noncomputable abbrev aSym : ℝ := 125001 / 500000

private lemma rpow_four_aSym_lower {y : ℝ} (h10 : 10 ≤ y) :
    y * (10 : ℝ) ^ ((1 : ℝ) / 125000) ≤ (y ^ 4) ^ aSym := by
  have hy : 0 ≤ y := by linarith
  have h4a : (4 : ℝ) * aSym = 1 + 1 / 125000 := by dsimp [aSym]; norm_num
  have hpow : (y ^ 4 : ℝ) ^ aSym = y ^ (1 + (1 : ℝ) / 125000) := by
    have : (y ^ 4 : ℝ) = y ^ (4 : ℝ) := by norm_cast
    rw [this, ← Real.rpow_mul hy, h4a]
  rw [hpow, Real.rpow_add (by linarith : 0 < y), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by norm_num) h10 (by norm_num)) hy

private lemma rpow_four_cSym_upper {y : ℝ} (hy : 0 ≤ y) (h13 : y ≤ 13) :
    (y ^ 4) ^ ((aSym + aSym + 1) / 2) ≤ y ^ 3 * (13 : ℝ) ^ ((1 : ℝ) / 125000) := by
  have h4c : (4 : ℝ) * ((aSym + aSym + 1) / 2) = 3 + 1 / 125000 := by dsimp [aSym]; norm_num
  have hpow : (y ^ 4 : ℝ) ^ ((aSym + aSym + 1) / 2) = y ^ ((3 : ℝ) + 1 / 125000) := by
    have : (y ^ 4 : ℝ) = y ^ (4 : ℝ) := by norm_cast
    rw [this, ← Real.rpow_mul hy, h4c]
  rw [hpow]
  by_cases hy0 : y = 0
  · subst hy0
    rw [Real.zero_rpow (by norm_num)]
    norm_num
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    rw [Real.rpow_add hy_pos, show (y : ℝ) ^ (3 : ℝ) = y ^ 3 by norm_cast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy h13 (by norm_num)) (by positivity)

theorem not_cyclicIneqHolds_sym_strict_4 : ¬ CyclicIneqHolds aSym aSym 4 := by
  intro h
  let x : Fin 4 → ℝ := ![10 ^ 4, 11 ^ 4, 13 ^ 4, 11 ^ 4]
  have hx := h x (by intro i; fin_cases i <;> norm_num [x])
  simp only [Fin.sum_univ_four, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx
  have h01 : (⟨((0 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 1 := by decide
  have h12 : (⟨((1 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 2 := by decide
  have h23 : (⟨((2 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 3 := by decide
  have h30 : (⟨((3 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 0 := by decide
  rw [h01, h12, h23, h30] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx
  set e : ℝ := (1 : ℝ) / 125000
  have he_pos : 0 ≤ (10 : ℝ) ^ e := Real.rpow_nonneg (by norm_num) e
  have h13_pos : 0 ≤ (13 : ℝ) ^ e := Real.rpow_nonneg (by norm_num) e
  -- Lower bound each factor `(y_i^4)^aSym` using `10 ≤ y_i`.
  have hl10 : (10 : ℝ) * (10 : ℝ) ^ e ≤ ((10 : ℝ) ^ 4) ^ aSym := rpow_four_aSym_lower (by norm_num)
  have hl11 : (11 : ℝ) * (10 : ℝ) ^ e ≤ ((11 : ℝ) ^ 4) ^ aSym := rpow_four_aSym_lower (by norm_num)
  have hl13 : (13 : ℝ) * (10 : ℝ) ^ e ≤ ((13 : ℝ) ^ 4) ^ aSym := rpow_four_aSym_lower (by norm_num)
  -- Upper bound each term `(y_i^4)^cSym` using `y_i ≤ 13`.
  have hu10 : ((10 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) ≤ (10 : ℝ) ^ 3 * (13 : ℝ) ^ e :=
    rpow_four_cSym_upper (by norm_num) (by norm_num)
  have hu11 : ((11 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) ≤ (11 : ℝ) ^ 3 * (13 : ℝ) ^ e :=
    rpow_four_cSym_upper (by norm_num) (by norm_num)
  have hu13 : ((13 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) ≤ (13 : ℝ) ^ 3 * (13 : ℝ) ^ e :=
    rpow_four_cSym_upper (by norm_num) (by norm_num)
  have h10_nn : 0 ≤ ((10 : ℝ) ^ 4) ^ aSym := Real.rpow_nonneg (by norm_num) _
  have h11_nn : 0 ≤ ((11 : ℝ) ^ 4) ^ aSym := Real.rpow_nonneg (by norm_num) _
  have h13_nn : 0 ≤ ((13 : ℝ) ^ 4) ^ aSym := Real.rpow_nonneg (by norm_num) _
  have hA_lb :
      (506 : ℝ) * ((10 : ℝ) ^ e) ^ 2 ≤
      ((10 : ℝ) ^ 4) ^ aSym * ((11 : ℝ) ^ 4) ^ aSym +
      ((11 : ℝ) ^ 4) ^ aSym * ((13 : ℝ) ^ 4) ^ aSym +
      ((13 : ℝ) ^ 4) ^ aSym * ((11 : ℝ) ^ 4) ^ aSym +
      ((11 : ℝ) ^ 4) ^ aSym * ((10 : ℝ) ^ 4) ^ aSym := by
    have p1 := mul_le_mul hl10 hl11 (mul_nonneg (by norm_num) he_pos) h10_nn
    have p2 := mul_le_mul hl11 hl13 (mul_nonneg (by norm_num) he_pos) h11_nn
    have p3 := mul_le_mul hl13 hl11 (mul_nonneg (by norm_num) he_pos) h13_nn
    have p4 := mul_le_mul hl11 hl10 (mul_nonneg (by norm_num) he_pos) h11_nn
    have hsum := add_le_add (add_le_add (add_le_add p1 p2) p3) p4
    have hlhs : ((10 : ℝ) * (10 : ℝ) ^ e) * ((11 : ℝ) * (10 : ℝ) ^ e) +
        ((11 : ℝ) * (10 : ℝ) ^ e) * ((13 : ℝ) * (10 : ℝ) ^ e) +
        ((13 : ℝ) * (10 : ℝ) ^ e) * ((11 : ℝ) * (10 : ℝ) ^ e) +
        ((11 : ℝ) * (10 : ℝ) ^ e) * ((10 : ℝ) * (10 : ℝ) ^ e) =
        (506 : ℝ) * ((10 : ℝ) ^ e) ^ 2 := by ring
    exact hlhs.symm.trans_le hsum
  have hP_ub :
      ((10 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) +
      ((11 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) +
      ((13 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) +
      ((11 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) ≤
      (5859 : ℝ) * (13 : ℝ) ^ e := by
    have hsum := add_le_add (add_le_add (add_le_add hu10 hu11) hu13) hu11
    have hrhs : (10 : ℝ) ^ 3 * (13 : ℝ) ^ e + (11 : ℝ) ^ 3 * (13 : ℝ) ^ e +
        (13 : ℝ) ^ 3 * (13 : ℝ) ^ e + (11 : ℝ) ^ 3 * (13 : ℝ) ^ e =
        (5859 : ℝ) * (13 : ℝ) ^ e := by ring
    exact hsum.trans_eq hrhs
  have hP_nonneg :
      0 ≤ ((10 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) +
          ((11 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) +
          ((13 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) +
          ((11 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) := by
    have h1 := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 4) ((aSym + aSym + 1) / 2)
    have h2 := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (11 : ℝ) ^ 4) ((aSym + aSym + 1) / 2)
    have h3 := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (13 : ℝ) ^ 4) ((aSym + aSym + 1) / 2)
    exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h2
  have hL_lb : (34328558 : ℝ) * ((10 : ℝ) ^ e) ^ 2 ≤
      ((10 : ℝ) ^ 4 + (11 : ℝ) ^ 4 + (13 : ℝ) ^ 4 + (11 : ℝ) ^ 4) *
      (((10 : ℝ) ^ 4) ^ aSym * ((11 : ℝ) ^ 4) ^ aSym +
       ((11 : ℝ) ^ 4) ^ aSym * ((13 : ℝ) ^ 4) ^ aSym +
       ((13 : ℝ) ^ 4) ^ aSym * ((11 : ℝ) ^ 4) ^ aSym +
       ((11 : ℝ) ^ 4) ^ aSym * ((10 : ℝ) ^ 4) ^ aSym) := by
    have hS : ((10 : ℝ) ^ 4 + (11 : ℝ) ^ 4 + (13 : ℝ) ^ 4 + (11 : ℝ) ^ 4) = 67843 := by norm_num
    rw [hS]
    have hm := mul_le_mul_of_nonneg_left hA_lb (by norm_num : (0 : ℝ) ≤ 67843)
    have hlhs : (67843 : ℝ) * ((506 : ℝ) * ((10 : ℝ) ^ e) ^ 2) = (34328558 : ℝ) * ((10 : ℝ) ^ e) ^ 2 := by ring
    exact hlhs.symm.trans_le hm
  have hR_ub :
      (((10 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) +
       ((11 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) +
       ((13 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2) +
       ((11 : ℝ) ^ 4) ^ ((aSym + aSym + 1) / 2)) ^ 2 ≤
      (34327881 : ℝ) * ((13 : ℝ) ^ e) ^ 2 := by
    have hsq := pow_le_pow_left₀ hP_nonneg hP_ub 2
    have hmul : ((5859 : ℝ) * (13 : ℝ) ^ e) ^ 2 = (34327881 : ℝ) * ((13 : ℝ) ^ e) ^ 2 := by ring
    exact hsq.trans_eq hmul
  -- From `hx`, deduce `(13/10)^8 ≤ (34328558/34327881)^500000`? Actually the reverse!
  have hmain : (34328558 : ℝ) * ((10 : ℝ) ^ e) ^ 2 ≤ (34327881 : ℝ) * ((13 : ℝ) ^ e) ^ 2 :=
    (hL_lb.trans hx).trans hR_ub
  -- From `hmain`, divide by `34327881 * (10^e)^2` and raise to the 62500th power!
  have h10e_sq_pos : 0 < ((10 : ℝ) ^ e) ^ 2 :=
    pow_pos (Real.rpow_pos_of_pos (by norm_num) e) 2
  have hbase : (34328558 : ℝ) / 34327881 ≤ ((13 : ℝ) / 10) ^ (2 * e) := by
    have hdiv : (34328558 : ℝ) / 34327881 ≤ ((13 : ℝ) ^ e) ^ 2 / ((10 : ℝ) ^ e) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) h10e_sq_pos]
      exact hmain.trans_eq (mul_comm _ _)
    have hpow_eq : ((13 : ℝ) ^ e) ^ 2 / ((10 : ℝ) ^ e) ^ 2 = ((13 : ℝ) / 10) ^ (2 * e) := by
      rw [← div_pow, ← Real.div_rpow (by norm_num) (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
      ring_nf
    rwa [hpow_eq] at hdiv
  -- Raise both sides to the 62500th power via a generic lemma so Lean never unfolds `npowRec`.
  have hcontra : ∀ (q r : ℝ) (k : ℕ), 0 ≤ r → q = 1 + r →
      (13 : ℝ) / 10 < 1 + (k : ℝ) * r → q ≤ ((13 : ℝ) / 10) ^ (1 / (k : ℝ)) → False := by
    intro q r k hr hq hlt hle
    have hq_nonneg : 0 ≤ q := by rw [hq]; exact add_nonneg zero_le_one hr
    have hk_pos : (0 : ℝ) < k := by
      by_contra h
      push Not at h
      have hk0 : (k : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg k)
      rw [hk0] at hlt
      norm_num at hlt
    have hpow_le : q ^ k ≤ (13 : ℝ) / 10 := by
      have h1 := pow_le_pow_left₀ hq_nonneg hle k
      have hrhs : (((13 : ℝ) / 10) ^ (1 / (k : ℝ))) ^ k = (13 : ℝ) / 10 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [one_div_mul_cancel hk_pos.ne', Real.rpow_one]
      rwa [hrhs] at h1
    have hbern : 1 + (k : ℝ) * r ≤ q ^ k := by
      rw [hq]
      exact one_add_mul_le_pow (le_trans (by norm_num : (-2 : ℝ) ≤ 0) hr) k
    exact not_le_of_gt (lt_of_lt_of_le hlt hbern) hpow_le
  have h2e : 2 * e = 1 / ((62500 : ℕ) : ℝ) := by dsimp [e]; norm_num
  rw [h2e] at hbase
  exact hcontra ((34328558 : ℝ) / 34327881) ((677 : ℝ) / 34327881) 62500
    (by norm_num) (by norm_num) (by norm_num) hbase

theorem isGreatest_starSet_sym_strict : IsGreatest (StarSet aSym aSym) 4 := by
  constructor
  · right
    refine ⟨by norm_num, ?_⟩
    rw [show (Real.pi / (4 : ℕ)) = Real.pi / 4 by norm_num, Real.sin_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [aSym]; norm_num
  · intro n hn
    rcases hn with rfl | ⟨_, hcond⟩
    · norm_num
    · by_contra hgt
      push Not at hgt
      have hsin : (Real.sin (Real.pi / n)) ^ 2 < 2 / 5 := sin_sq_pi_div_lt_two_fifths (by omega)
      dsimp [aSym] at hcond
      have h8a_pos : (0 : ℝ) < 8 * (125001 / 500000) * (125001 / 500000) := by norm_num
      have hmul : 8 * ((125001 : ℝ) / 500000) * (125001 / 500000) * (Real.sin (Real.pi / n)) ^ 2 <
          8 * (125001 / 500000) * (125001 / 500000) * (2 / 5) :=
        mul_lt_mul_of_pos_left hsin h8a_pos
      have hcmp : 8 * ((125001 : ℝ) / 500000) * (125001 / 500000) * (2 / 5) <
          (125001 / 500000 + 125001 / 500000 - 1) ^ 2 := by norm_num
      exact not_le_of_gt (hmul.trans hcmp) hcond

theorem NStar_sym_strict : NStar aSym aSym = 4 :=
  isGreatest_starSet_sym_strict.csSup_eq

theorem NVal_le_three_sym_strict : NVal aSym aSym ≤ 3 := by
  have ha_nonneg : 0 ≤ aSym := by dsimp [aSym]; norm_num
  have hne : (ValidLengths aSym aSym).Nonempty :=
    ⟨1, le_rfl, cyclicIneqHolds_one aSym aSym ha_nonneg ha_nonneg⟩
  refine csSup_le hne fun n ⟨_, hn⟩ => ?_
  by_contra hgt
  push Not at hgt
  exact not_cyclicIneqHolds_of_le ha_nonneg ha_nonneg (by dsimp [aSym]; norm_num)
    (by norm_num) (by omega : 4 ≤ n) not_cyclicIneqHolds_sym_strict_4 hn

theorem NVal_lt_NStar_sym_strict : NVal aSym aSym < NStar aSym aSym := by
  rw [NStar_sym_strict]
  exact lt_of_le_of_lt NVal_le_three_sym_strict (by norm_num)

/-- Even restricting Conjecture 1.3 to symmetric exponents `a = b` with strict
second-variation inequality (`(2a - 1)^2 < 4a^2`) at `n = N*(a, a) = 4` is FALSE. -/
theorem disproof_symmetric_strict_conjecture : ¬ SymmetricStrictConjecture := by
  intro hsym
  have heq := hsym aSym (by dsimp [aSym]; norm_num) (by dsimp [aSym]; norm_num)
  have hlt := NVal_lt_NStar_sym_strict
  omega

end JavaheriArrangement
