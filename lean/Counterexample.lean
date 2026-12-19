import Conjecture
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Formal Disproof of Conjecture 1.3 from Javaheri (2026)

We construct explicit, elementary, all-integer counterexamples to Conjecture 1.3 (`conj:main`)
of Mohammad Javaheri, "A new arrangement inequality (revised and extended version)",
arXiv:2610.33653v1 (2026-10-24).

## Primary Counterexample: `(a, b) = (2, 9)`, `c = 6`, `n = 3`, `x = (5, 6, 7)`
- Strictly satisfies the second-variation threshold at `n = 3`:
    `(a + b - 1)^2 = 100 < 108 = 8 * 2 * 9 * sin^2(π / 3)`,
  so by Theorem 1.2 the constant vector `(1, 1, 1)` is a *strict* local maximum (modulo scaling).
- Fails the threshold for all `n ≥ 4`:
    `8 * 2 * 9 * sin^2(π / n) ≤ 144 * sin^2(π / 4) = 72 < 100`.
  Hence `N*(2, 9) = 3`.
- At `x = (5, 6, 7)`, LHS = `32406756786 > 32374804900` = RHS, so `¬ CyclicIneqHolds 2 9 3`.
- Using the exact polynomial identity for `n = 2` and Proposition 4.1 (descent), we prove
  `N(2, 9) = 2 < 3 = N*(2, 9)`, refuting `ConjectureMain`.

## Additional Verified Counterexamples
- `(a, b) = (1, 6)`, `c = 4`, `n = 3`, `x = (2, 3, 4)`: `126018 > 124609`, with
  `N(1, 6) = 2 < 3 = N*(1, 6)` (boundary of the `n = 3` threshold: `36 = 48 * 3/4`).
- `(a, b) = (1, 4)`, `c = 3`, `n = 4`, `x = (7, 7, 9, 10)`: `5832552 > 5832225`, with
  `N(1, 4) ≤ 3 < 4 = N*(1, 4)` (boundary of the `n = 4` threshold: `16 = 32 * 1/2`).
-/

namespace JavaheriArrangement

open scoped BigOperators

section Helpers

/-- Trigonometric upper bound: for `n ≥ 4`, `sin^2(π / n) ≤ 1 / 2`. -/
lemma sin_sq_pi_div_le_half {n : ℕ} (hn : 4 ≤ n) :
    (Real.sin (Real.pi / n)) ^ 2 ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ Real.pi / n := div_nonneg Real.pi_pos.le hn_pos.le
  have hle : Real.pi / n ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn_ge
  have hpi4 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (Real.pi / n) ≤ Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [Real.pi_pos], hpi4⟩ hle
  rw [Real.sin_pi_div_four] at hsin_le
  have hsq : (Real.sin (Real.pi / n)) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 :=
    pow_le_pow_left₀ hsin_nonneg hsin_le 2
  have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

/-- Strict trigonometric upper bound: for `n ≥ 5`, `sin^2(π / n) < 1 / 2`. -/
lemma sin_sq_pi_div_lt_half {n : ℕ} (hn : 5 ≤ n) :
    (Real.sin (Real.pi / n)) ^ 2 < 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_gt : (4 : ℝ) < n := by exact_mod_cast (by omega : 4 < n)
  have h0 : 0 ≤ Real.pi / n := div_nonneg Real.pi_pos.le hn_pos.le
  have hlt : Real.pi / n < Real.pi / 4 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) hn_gt
  have hpi4 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Real.pi / n) < Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith [Real.pi_pos], hpi4⟩ hlt
  rw [Real.sin_pi_div_four] at hsin_lt
  have hsq : (Real.sin (Real.pi / n)) ^ 2 < (Real.sqrt 2 / 2) ^ 2 :=
    pow_lt_pow_left₀ hsin_lt hsin_nonneg (by norm_num)
  have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

/-- For every `a, b ≥ 0`, equation (1.1) holds trivially for `n = 1`. -/
lemma cyclicIneqHolds_one (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    CyclicIneqHolds a b 1 := by
  intro x hx
  simp only [Fin.sum_univ_one]
  have hx0 : 0 ≤ x 0 := hx 0
  have hidx : (⟨((0 : Fin 1).val + 1) % 1, Nat.mod_lt _ (by norm_num)⟩ : Fin 1) = 0 := by
    ext; simp
  rw [hidx]
  by_cases h0 : x 0 = 0
  · simp [h0, Real.zero_rpow (by linarith : (a + b + 1) / 2 ≠ 0)]
  · have hpos : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm h0)
    have hL : x 0 * ((x 0) ^ a * (x 0) ^ b) = (x 0) ^ (1 + a + b) := by
      rw [← Real.rpow_add hpos, ← Real.rpow_one_add' hx0 (by linarith)]
      ring_nf
    have hR : ((x 0) ^ ((a + b + 1) / 2)) ^ 2 = (x 0) ^ (1 + a + b) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      ring_nf
    linarith

/-- Cyclic shift helper on `Fin k` for `k ≥ 1`. -/
private def cycNext {k : ℕ} (hk : 1 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩

/-- Insert a duplicate of coordinate `m` directly after index `m` in a `k`-tuple. -/
private def dupAt {k : ℕ} (y : Fin k → ℝ) (m : Fin k) (j : Fin (k + 1)) : ℝ :=
  if h : j.val ≤ m.val then y ⟨j.val, by omega⟩ else y ⟨j.val - 1, by omega⟩

private lemma dupAt_nonneg {k : ℕ} {y : Fin k → ℝ} (hy : ∀ i, 0 ≤ y i)
    (m : Fin k) (j : Fin (k + 1)) : 0 ≤ dupAt y m j := by
  unfold dupAt
  split_ifs <;> exact hy _

private lemma sum_dupAt {k : ℕ} (f : ℝ → ℝ) (y : Fin k → ℝ) (m : Fin k) :
    (∑ j : Fin (k + 1), f (dupAt y m j)) = (∑ i : Fin k, f (y i)) + f (y m) := by
  -- Use `Fin.succAbove` at `m.succ` to drop the duplicate entry at index `m.val + 1`.
  let d : Fin (k + 1) := ⟨m.val + 1, by omega⟩
  have h := Fin.sum_univ_succAbove (fun j : Fin (k + 1) => f (dupAt y m j)) d
  rw [h]
  have hd : dupAt y m d = y m := by
    unfold dupAt
    simp [d]
  rw [hd]
  have hrest : ∀ i : Fin k, dupAt y m (d.succAbove i) = y i := by
    intro i
    unfold dupAt Fin.succAbove
    by_cases hlt : i.castSucc < d
    · simp only [hlt, ite_true, Fin.val_castSucc]
      have hi : i.val ≤ m.val := Nat.lt_succ_iff.mp hlt
      simp [hi]
    · simp only [hlt, ite_false, Fin.val_succ]
      have hi : ¬ (i.val + 1 ≤ m.val) := by
        intro hle
        apply hlt
        exact show i.val < m.val + 1 by omega
      simp [hi]
  have hsum : (∑ i : Fin k, f (dupAt y m (d.succAbove i))) = ∑ i : Fin k, f (y i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrest i]
  rw [hsum, add_comm]

private lemma cycSum_dupAt {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) (y : Fin k → ℝ) (m : Fin k) :
    (∑ j : Fin (k + 1),
      (dupAt y m j) ^ a * (dupAt y m ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) ^ b) =
    (∑ i : Fin k, (y i) ^ a * (y (cycNext hk i)) ^ b) + (y m) ^ a * (y m) ^ b := by
  let g : Fin (k + 1) → ℝ := fun j =>
    (dupAt y m j) ^ a * (dupAt y m ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) ^ b
  have h := Fin.sum_univ_succAbove g m.castSucc
  change (∑ j : Fin (k + 1), g j) = _
  rw [h]
  have hgm : g m.castSucc = (y m) ^ a * (y m) ^ b := by
    dsimp [g, dupAt]
    have h1 : m.val ≤ m.val := le_rfl
    have hmod : (m.val + 1) % (k + 1) = m.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : ¬ (m.val + 1 ≤ m.val) := by omega
    simp [hmod, h2]
  rw [hgm]
  have hrest : ∀ i : Fin k,
      g (m.castSucc.succAbove i) = (y i) ^ a * (y (cycNext hk i)) ^ b := by
    intro i
    dsimp [g, dupAt, cycNext, Fin.succAbove]
    by_cases hlt : i.castSucc < m.castSucc
    · have hi : i.val < m.val := hlt
      have h1 : i.val ≤ m.val := le_of_lt hi
      have hmod : (i.val + 1) % (k + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : i.val + 1 ≤ m.val := hi
      have hmodk : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp [hlt, h1, hmod, h2, hmodk]
    · have hi : m.val ≤ i.val := not_lt.mp hlt
      have h1 : ¬ (i.val + 1 ≤ m.val) := by omega
      by_cases hlast : i.val + 1 = k
      · have hmod : (i.val + 1 + 1) % (k + 1) = 0 := by
          have : i.val + 1 + 1 = k + 1 := by omega
          rw [this, Nat.mod_self]
        have hmodk : (i.val + 1) % k = 0 := by
          rw [hlast, Nat.mod_self]
        simp [hlt, h1, hmod, hmodk]
      · have hlt_k : i.val + 1 < k := by omega
        have hmod : (i.val + 1 + 1) % (k + 1) = i.val + 2 := Nat.mod_eq_of_lt (by omega)
        have h2 : ¬ (i.val + 2 ≤ m.val) := by omega
        have hmodk : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlt_k
        have hidx : i.val + 2 - 1 = i.val + 1 := by omega
        simp [hlt, h1, hmod, h2, hmodk, hidx]
  have hsum :
      (∑ i : Fin k, g (m.castSucc.succAbove i)) =
      ∑ i : Fin k, (y i) ^ a * (y (cycNext hk i)) ^ b := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hrest i
  rw [hsum, add_comm]

/-- Proposition 4.1 (Descent) of Javaheri (2026):
if (1.1) holds for all nonnegative `(k + 1)`-tuples, then it holds for all nonnegative `k`-tuples. -/
theorem descent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    {k : ℕ} (hk : 1 ≤ k) (h : CyclicIneqHolds a b (k + 1)) :
    CyclicIneqHolds a b k := by
  intro y hy
  set c : ℝ := (a + b + 1) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  set P : ℝ := ∑ i : Fin k, (y i) ^ c
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hy i) c
  by_cases hP0 : P = 0
  · have hy0 : ∀ i, y i = 0 := by
      intro i
      have hle : (y i) ^ c ≤ P :=
        Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hy j) c) (Finset.mem_univ i)
      have heq : (y i) ^ c = 0 := le_antisymm (hP0 ▸ hle) (Real.rpow_nonneg (hy i) c)
      exact (Real.rpow_eq_zero (hy i) hc_pos.ne').mp heq
    have hL : (∑ i : Fin k, y i) *
        (∑ i : Fin k, (y i) ^ a * (y (cycNext hk i)) ^ b) = 0 := by
      have : (∑ i : Fin k, y i) = 0 := Finset.sum_eq_zero fun i _ => hy0 i
      simp [this]
    change (∑ i : Fin k, y i) * (∑ i : Fin k, (y i) ^ a * (y (cycNext hk i)) ^ b) ≤ P ^ 2
    rw [hL, hP0]
    norm_num
  · have hP_pos : 0 < P := lt_of_le_of_ne hP_nonneg (Ne.symm hP0)
    -- Normalize `z i = y i / P^(1/c)` so `∑ z_i^c = 1`.
    set t : ℝ := P ^ (1 / c)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hP_pos (1 / c)
    let z : Fin k → ℝ := fun i => y i / t
    have hz_nonneg : ∀ i, 0 ≤ z i := fun i => div_nonneg (hy i) ht_pos.le
    have htc : t ^ c = P := by
      dsimp [t]
      rw [← Real.rpow_mul hP_pos.le, one_div_mul_cancel hc_pos.ne', Real.rpow_one]
    have hPz : (∑ i : Fin k, (z i) ^ c) = 1 := by
      have hterm : ∀ i : Fin k, (z i) ^ c = (y i) ^ c / P := fun i => by
        dsimp [z]
        rw [Real.div_rpow (hy i) ht_pos.le, htc]
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self hP_pos.ne'
    set S : ℝ := ∑ i : Fin k, z i
    set A : ℝ := ∑ i : Fin k, (z i) ^ a * (z (cycNext hk i)) ^ b
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => hz_nonneg i
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hz_nonneg i) a) (Real.rpow_nonneg (hz_nonneg _) b)
    -- Apply hypothesis to `dupAt z m` for each `m : Fin k`.
    have hstep : ∀ m : Fin k,
        S * (z m) ^ (a + b) + A * z m ≤ 1 + 2 * (z m) ^ c - S * A := by
      intro m
      have hm := h (dupAt z m) (dupAt_nonneg hz_nonneg m)
      have hs1 : (∑ j : Fin (k + 1), dupAt z m j) = S + z m := by
        simpa [id_eq, S] using sum_dupAt id z m
      have hs2 :
          (∑ j : Fin (k + 1),
            (dupAt z m j) ^ a * (dupAt z m ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) ^ b) =
          A + (z m) ^ a * (z m) ^ b := by
        simpa [A] using cycSum_dupAt hk a b z m
      have hs3 : (∑ j : Fin (k + 1), (dupAt z m j) ^ ((a + b + 1) / 2)) = 1 + (z m) ^ c := by
        simpa [hPz, c] using sum_dupAt (fun r => r ^ c) z m
      rw [hs1, hs2, hs3] at hm
      have hpow_add : (z m) ^ a * (z m) ^ b = (z m) ^ (a + b) := by
        by_cases hzm : z m = 0
        · have hab_ne : a + b ≠ 0 := hab.ne'
          rw [hzm, Real.zero_rpow hab_ne]
          by_cases ha0 : a = 0
          · have hb_ne : b ≠ 0 := by linarith
            simp [ha0, Real.zero_rpow hb_ne]
          · simp [Real.zero_rpow ha0]
        · exact (Real.rpow_add (lt_of_le_of_ne (hz_nonneg m) (Ne.symm hzm)) a b).symm
      have hpow_2c : z m * (z m) ^ (a + b) = ((z m) ^ c) ^ 2 := by
        by_cases hzm : z m = 0
        · rw [hzm, zero_mul, Real.zero_rpow hc_pos.ne']
          norm_num
        · have hz_pos : 0 < z m := lt_of_le_of_ne (hz_nonneg m) (Ne.symm hzm)
          calc z m * (z m) ^ (a + b)
              = (z m) ^ (1 + (a + b)) := by rw [Real.rpow_one_add' hz_pos.le (by linarith)]
            _ = (z m) ^ (c * 2) := by congr 1; dsimp [c]; ring
            _ = ((z m) ^ c) ^ 2 := by rw [Real.rpow_mul hz_pos.le]; norm_cast
      rw [hpow_add] at hm
      change (S + z m) * (A + (z m) ^ (a + b)) ≤ (1 + (z m) ^ c) ^ 2 at hm
      linarith
    -- Sum `hstep` over all `m : Fin k`.
    have hsum_le :
        (∑ m : Fin k, (S * (z m) ^ (a + b) + A * z m)) ≤
        ∑ m : Fin k, (1 + 2 * (z m) ^ c - S * A) :=
      Finset.sum_le_sum fun m _ => hstep m
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hPz] at hsum_le
    -- By weighted AM-GM, `A ≤ ∑ (z i)^(a + b)`.
    have hA_le : A ≤ ∑ i : Fin k, (z i) ^ (a + b) := by
      have hw : a / (a + b) + b / (a + b) = 1 := by
        rw [← add_div, div_self hab.ne']
      have hterm : ∀ i : Fin k,
          (z i) ^ a * (z (cycNext hk i)) ^ b ≤
          (a / (a + b)) * (z i) ^ (a + b) + (b / (a + b)) * (z (cycNext hk i)) ^ (a + b) := by
        intro i
        have hgm := Real.geom_mean_le_arith_mean2_weighted
          (div_nonneg ha hab.le) (div_nonneg hb hab.le)
          (Real.rpow_nonneg (hz_nonneg i) (a + b))
          (Real.rpow_nonneg (hz_nonneg (cycNext hk i)) (a + b)) hw
        have h1 : ((z i) ^ (a + b)) ^ (a / (a + b)) = (z i) ^ a := by
          rw [← Real.rpow_mul (hz_nonneg i), mul_div_cancel₀ _ hab.ne']
        have h2 : ((z (cycNext hk i)) ^ (a + b)) ^ (b / (a + b)) = (z (cycNext hk i)) ^ b := by
          rw [← Real.rpow_mul (hz_nonneg (cycNext hk i)), mul_div_cancel₀ _ hab.ne']
        rwa [h1, h2] at hgm
      calc A ≤ ∑ i : Fin k,
            ((a / (a + b)) * (z i) ^ (a + b) + (b / (a + b)) * (z (cycNext hk i)) ^ (a + b)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (a / (a + b)) * (∑ i : Fin k, (z i) ^ (a + b)) +
            (b / (a + b)) * (∑ i : Fin k, (z (cycNext hk i)) ^ (a + b)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (a / (a + b)) * (∑ i : Fin k, (z i) ^ (a + b)) +
            (b / (a + b)) * (∑ i : Fin k, (z i) ^ (a + b)) := by
            congr 2
            refine Fintype.sum_equiv
              { toFun := cycNext hk
                invFun := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
                left_inv := fun i => by
                  ext; dsimp [cycNext]
                  by_cases hlast : i.val + 1 = k
                  · rw [hlast, Nat.mod_self, zero_add]
                    have : k - 1 = i.val := by omega
                    rw [this, Nat.mod_eq_of_lt i.isLt]
                  · have hlt : i.val + 1 < k := by omega
                    rw [Nat.mod_eq_of_lt hlt]
                    have : i.val + 1 + k - 1 = i.val + k := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
                right_inv := fun i => by
                  ext; dsimp [cycNext]
                  by_cases hz : i.val = 0
                  · rw [hz, zero_add]
                    have : k - 1 < k := by omega
                    rw [Nat.mod_eq_of_lt this]
                    have : k - 1 + 1 = k := by omega
                    rw [this, Nat.mod_self]
                  · have hlt : i.val - 1 < k := by omega
                    have : i.val + k - 1 = (i.val - 1) + k := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
                    have : i.val - 1 + 1 = i.val := by omega
                    rw [this, Nat.mod_eq_of_lt i.isLt] }
              _ _ fun i => rfl
        _ = ∑ i : Fin k, (z i) ^ (a + b) := by
            rw [← add_mul, hw, one_mul]
    have hSA_le_one : S * A ≤ 1 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hmul : ((k : ℝ) + 2) * (S * A) ≤ (k : ℝ) + 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hA_le hS_nonneg]
      nlinarith
    -- Scale back from `z` to `y`.
    have hS_scale : (∑ i : Fin k, y i) = t * S := by
      dsimp [S, z]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by field_simp
    have hA_scale :
        (∑ i : Fin k, (y i) ^ a * (y (cycNext hk i)) ^ b) = t ^ (a + b) * A := by
      dsimp [A, z]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.div_rpow (hy i) ht_pos.le, Real.div_rpow (hy (cycNext hk i)) ht_pos.le,
        Real.rpow_add ht_pos]
      field_simp
    have ht_sq : t * t ^ (a + b) = P ^ 2 := by
      calc t * t ^ (a + b)
          = t ^ (1 + (a + b)) := by rw [Real.rpow_one_add' ht_pos.le (by linarith)]
        _ = t ^ (c * 2) := by congr 1; dsimp [c]; ring
        _ = (t ^ c) ^ 2 := by rw [Real.rpow_mul ht_pos.le]; norm_cast
        _ = P ^ 2 := by rw [htc]
    change (∑ i : Fin k, y i) * (∑ i : Fin k, (y i) ^ a * (y (cycNext hk i)) ^ b) ≤ P ^ 2
    rw [hS_scale, hA_scale]
    calc (t * S) * (t ^ (a + b) * A)
        = (t * t ^ (a + b)) * (S * A) := by ring
      _ = P ^ 2 * (S * A) := by rw [ht_sq]
      _ ≤ P ^ 2 * 1 := mul_le_mul_of_nonneg_left hSA_le_one (sq_nonneg P)
      _ = P ^ 2 := mul_one _

/-- If (1.1) fails for `m ≥ 1`, then it fails for every `n ≥ m`. -/
lemma not_cyclicIneqHolds_of_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hfail : ¬ CyclicIneqHolds a b m) :
    ¬ CyclicIneqHolds a b n := by
  intro hn
  apply hfail
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hgen : ∀ d : ℕ, CyclicIneqHolds a b (m + d) → CyclicIneqHolds a b m := by
    intro d
    induction d with
    | zero => intro h; simpa using h
    | succ d ih =>
      intro h
      exact ih (descent ha hb hab (by omega) (by simpa [Nat.add_assoc] using h))
  exact hgen d hn

end Helpers

/-! ## Primary Counterexample: `(a, b) = (2, 9)`, `c = 6`, `n = 3`, `x = (5, 6, 7)` -/

theorem not_cyclicIneqHolds_2_9_3 : ¬ CyclicIneqHolds 2 9 3 := by
  intro h
  have hx := h ![5, 6, 7] (by intro i; fin_cases i <;> norm_num)
  have hc : ((2 : ℝ) + 9 + 1) / 2 = (6 : ℝ) := by norm_num
  rw [hc] at hx
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hx
  have h01 : (⟨((0 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 := by decide
  have h12 : (⟨((1 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 := by decide
  have h20 : (⟨((2 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 := by decide
  rw [h01, h12, h20] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hx
  norm_cast at hx

theorem cyclicIneqHolds_2_9_2 : CyclicIneqHolds 2 9 2 := by
  intro x hx
  have hc : ((2 : ℝ) + 9 + 1) / 2 = (6 : ℝ) := by norm_num
  rw [hc]
  simp only [Fin.sum_univ_two]
  have h01 : (⟨((0 : Fin 2).val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 1 := by decide
  have h10 : (⟨((1 : Fin 2).val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 0 := by decide
  rw [h01, h10]
  norm_cast
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  set u := x 0
  set v := x 1
  have hdiff :
      (u ^ 6 + v ^ 6) ^ 2 - (u + v) * (u ^ 2 * v ^ 9 + v ^ 2 * u ^ 9) =
      (u - v) ^ 2 *
        (u ^ 10 + 2 * u ^ 9 * v + 2 * u ^ 8 * v ^ 2 + 2 * u ^ 2 * v ^ 8 + 2 * u * v ^ 9 + v ^ 10 +
          (u ^ 3 * v ^ 3 * (u ^ 2 - v ^ 2) ^ 2 + u ^ 5 * v ^ 5)) := by
    ring
  have hnonneg : 0 ≤ (u ^ 6 + v ^ 6) ^ 2 - (u + v) * (u ^ 2 * v ^ 9 + v ^ 2 * u ^ 9) := by
    rw [hdiff]
    positivity
  linarith

theorem isGreatest_validLengths_2_9 : IsGreatest (ValidLengths 2 9) 2 := by
  constructor
  · exact ⟨by norm_num, cyclicIneqHolds_2_9_2⟩
  · intro n ⟨_, hn⟩
    by_contra hgt
    push Not at hgt
    exact not_cyclicIneqHolds_of_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by omega : 3 ≤ n) not_cyclicIneqHolds_2_9_3 hn

theorem NVal_2_9 : NVal 2 9 = 2 :=
  isGreatest_validLengths_2_9.csSup_eq

theorem isGreatest_starSet_2_9 : IsGreatest (StarSet 2 9) 3 := by
  constructor
  · right
    refine ⟨by norm_num, ?_⟩
    rw [show (Real.pi / (3 : ℕ)) = Real.pi / 3 by norm_num, Real.sin_pi_div_three]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · intro n hn
    rcases hn with rfl | ⟨_, hcond⟩
    · norm_num
    · by_contra hgt
      push Not at hgt
      have hsin : (Real.sin (Real.pi / n)) ^ 2 ≤ 1 / 2 := sin_sq_pi_div_le_half (by omega)
      nlinarith

theorem NStar_2_9 : NStar 2 9 = 3 :=
  isGreatest_starSet_2_9.csSup_eq

/-- Main theorem: Conjecture 1.3 of Javaheri (2026) is FALSE. -/
theorem disproof_conjecture_main : ¬ ConjectureMain := by
  intro hconj
  have heq := hconj 2 9 (by norm_num) (by norm_num) (by norm_num)
  rw [NVal_2_9, NStar_2_9] at heq
  norm_num at heq

/-! ## Secondary Counterexample: `(a, b) = (1, 6)`, `c = 4`, `n = 3`, `x = (2, 3, 4)` -/

theorem not_cyclicIneqHolds_1_6_3 : ¬ CyclicIneqHolds 1 6 3 := by
  intro h
  have hx := h ![2, 3, 4] (by intro i; fin_cases i <;> norm_num)
  have hc : ((1 : ℝ) + 6 + 1) / 2 = (4 : ℝ) := by norm_num
  rw [hc] at hx
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hx
  have h01 : (⟨((0 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 := by decide
  have h12 : (⟨((1 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 := by decide
  have h20 : (⟨((2 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 := by decide
  rw [h01, h12, h20] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hx
  norm_cast at hx

theorem cyclicIneqHolds_1_6_2 : CyclicIneqHolds 1 6 2 := by
  intro x hx
  have hc : ((1 : ℝ) + 6 + 1) / 2 = (4 : ℝ) := by norm_num
  rw [hc]
  simp only [Fin.sum_univ_two]
  have h01 : (⟨((0 : Fin 2).val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 1 := by decide
  have h10 : (⟨((1 : Fin 2).val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 0 := by decide
  rw [h01, h10]
  norm_cast
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  set u := x 0
  set v := x 1
  have hdiff :
      (u ^ 4 + v ^ 4) ^ 2 - (u + v) * (u ^ 1 * v ^ 6 + v ^ 1 * u ^ 6) =
      (u - v) ^ 2 * (u ^ 6 + v ^ 6 + (u * v * (u ^ 2 - v ^ 2) ^ 2 + u ^ 3 * v ^ 3)) := by
    ring
  have hnonneg : 0 ≤ (u ^ 4 + v ^ 4) ^ 2 - (u + v) * (u ^ 1 * v ^ 6 + v ^ 1 * u ^ 6) := by
    rw [hdiff]
    positivity
  linarith

theorem isGreatest_validLengths_1_6 : IsGreatest (ValidLengths 1 6) 2 := by
  constructor
  · exact ⟨by norm_num, cyclicIneqHolds_1_6_2⟩
  · intro n ⟨_, hn⟩
    by_contra hgt
    push Not at hgt
    exact not_cyclicIneqHolds_of_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by omega : 3 ≤ n) not_cyclicIneqHolds_1_6_3 hn

theorem NVal_1_6 : NVal 1 6 = 2 :=
  isGreatest_validLengths_1_6.csSup_eq

theorem isGreatest_starSet_1_6 : IsGreatest (StarSet 1 6) 3 := by
  constructor
  · right
    refine ⟨by norm_num, ?_⟩
    rw [show (Real.pi / (3 : ℕ)) = Real.pi / 3 by norm_num, Real.sin_pi_div_three]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · intro n hn
    rcases hn with rfl | ⟨_, hcond⟩
    · norm_num
    · by_contra hgt
      push Not at hgt
      have hsin : (Real.sin (Real.pi / n)) ^ 2 ≤ 1 / 2 := sin_sq_pi_div_le_half (by omega)
      nlinarith

theorem NStar_1_6 : NStar 1 6 = 3 :=
  isGreatest_starSet_1_6.csSup_eq

theorem NVal_lt_NStar_1_6 : NVal 1 6 < NStar 1 6 := by
  rw [NVal_1_6, NStar_1_6]; norm_num

/-! ## Tertiary Counterexample (`n = 4`): `(a, b) = (1, 4)`, `c = 3`, `x = (7, 7, 9, 10)` -/

theorem not_cyclicIneqHolds_1_4_4 : ¬ CyclicIneqHolds 1 4 4 := by
  intro h
  have hx := h ![7, 7, 9, 10] (by intro i; fin_cases i <;> norm_num)
  have hc : ((1 : ℝ) + 4 + 1) / 2 = (3 : ℝ) := by norm_num
  rw [hc] at hx
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx
  have h01 : (⟨((0 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 1 := by decide
  have h12 : (⟨((1 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 2 := by decide
  have h23 : (⟨((2 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 3 := by decide
  have h30 : (⟨((3 : Fin 4).val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 0 := by decide
  rw [h01, h12, h23, h30] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx
  norm_cast at hx

theorem isGreatest_starSet_1_4 : IsGreatest (StarSet 1 4) 4 := by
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

theorem NStar_1_4 : NStar 1 4 = 4 :=
  isGreatest_starSet_1_4.csSup_eq

theorem NVal_le_three_1_4 : NVal 1 4 ≤ 3 := by
  have hne : (ValidLengths 1 4).Nonempty := ⟨1, le_rfl, cyclicIneqHolds_one 1 4 (by norm_num) (by norm_num)⟩
  refine csSup_le hne fun n ⟨_, hn⟩ => ?_
  by_contra hgt
  push Not at hgt
  exact not_cyclicIneqHolds_of_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega : 4 ≤ n) not_cyclicIneqHolds_1_4_4 hn

theorem NVal_lt_NStar_1_4 : NVal 1 4 < NStar 1 4 := by
  rw [NStar_1_4]
  exact lt_of_le_of_lt NVal_le_three_1_4 (by norm_num)

end JavaheriArrangement
