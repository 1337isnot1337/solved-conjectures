import Conjectures.GeLeEssentialComponents.Counting
import Conjectures.GriffithsRestrictedSums.Window
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Local limits for binomial coefficients

The scaled binomial profile `√m * C(m, u) / 2 ^ m` is
uniformly close to `√(2 / π) * exp (-z ^ 2 / 2)` for bounded `z = (2 * u - m) / √m`. We also bound consecutive differences.
-/

namespace GriffithsRestrictedSums

open Finset Filter Topology

/-! ### Differences -/

lemma sum_pascal (n : ℕ) (f : ℕ → ℝ) : ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) * f k =
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (f k + f (k + 1)) := by
  rw [sum_range_succ']
  have h1 : ∀ k, ((n + 1).choose (k + 1) : ℝ) = n.choose k + n.choose (k + 1) := by
    intro k; rw [Nat.choose_succ_succ]; push_cast; rfl
  have h2 : ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * f (k + 1) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * f k - f 0 := by
    have h3 := sum_range_succ' (fun k => (n.choose k : ℝ) * f k) (n + 1)
    rw [sum_range_succ, Nat.choose_succ_self] at h3
    simp at h3
    linarith
  simp only [h1, add_mul, mul_add, sum_add_distrib, h2]
  simp; ring

lemma sum_choose_real (n : ℕ) : ∑ k ∈ range (n + 1), (n.choose k : ℝ) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

lemma second_moment (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2 = (n : ℝ) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (sum_pascal n fun k => (2 * (k : ℝ) - (n + 1 : ℕ)) ^ 2).trans ?_
    have : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * ((2 * (k : ℝ) - (n + 1 : ℕ)) ^ 2 +
        (2 * ((k + 1 : ℕ) : ℝ) - (n + 1 : ℕ)) ^ 2) =
        2 * ((n.choose k : ℝ) * (2 * k - n) ^ 2) + 2 * n.choose k := by
      intro k _; push_cast; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, ih, sum_choose_real]
    push_cast; ring

lemma choose_sq_le (m k : ℕ) : (m.choose k : ℝ) ^ 2 * (m + 1) ≤ (2 ^ m) ^ 2 := by
  have := GeLeEssentialComponents.choose_sq_mul_le m k
  rw [← pow_mul, mul_comm m 2, pow_mul]
  norm_num
  exact_mod_cast this

lemma dev_mul_choose (n k : ℕ) :
    ((2 * k - n : ℝ) ^ 2 * (n.choose k : ℝ) ^ 2) ^ 2 ≤ n * (2 ^ n) ^ 4 := by
  by_cases hk : k ≤ n
  · have h1 : (n.choose k : ℝ) * (2 * k - n) ^ 2 ≤ n * 2 ^ n := by
      rw [← second_moment]
      exact single_le_sum (f := fun k : ℕ => (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2)
        (fun _ _ => by positivity) (by simpa [Nat.lt_succ_iff] using hk)
    have h2 := choose_sq_le n k
    have h3 : (n.choose k : ℝ) ^ 2 * n ≤ (2 ^ n) ^ 2 := by nlinarith [sq_nonneg (n.choose k : ℝ)]
    have h4 : ((n.choose k : ℝ) * (2 * k - n) ^ 2) ^ 2 ≤ (n * 2 ^ n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : k = 0 := by omega
      subst this; simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_of_mul_le_mul_right ?_ hn'
    calc _ = ((n.choose k : ℝ) * (2 * k - n) ^ 2) ^ 2 * ((n.choose k : ℝ) ^ 2 * n) := by ring
      _ ≤ (n * 2 ^ n) ^ 2 * (2 ^ n) ^ 2 := mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = _ := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; positivity

/-- A bound for consecutive differences of binomial coefficients. -/
noncomputable def Dd (m : ℕ) : ℝ := 2 * 2 ^ m * (√(√(m + 1)) / (m + 1))

lemma cz_step (m : ℕ) (z : ℤ) : |cz m (z + 1) - cz m z| ≤ Dd m := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ k : ℕ, cz m k - cz m (k - 1) = (m + 1 - 2 * k) * (m + 1).choose k / (m + 1) := by
    intro k
    rw [cz_nat, eq_div_iff hm.ne']
    rcases k with _ | k
    · simp [cz]
    · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) by push_cast; ring, cz_nat]
      have h1 := congrArg (fun x : ℕ => (x : ℝ)) (Nat.add_one_mul_choose_eq m k)
      have h2 : ((m + 1).choose (k + 1) : ℝ) = m.choose k + m.choose (k + 1) := by
        rw [Nat.choose_succ_succ]; push_cast; rfl
      push_cast at h1 ⊢
      linear_combination (-(m + 1) : ℝ) * h2 - 2 * h1
  by_cases hz : 0 ≤ z + 1
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hz
    have hz' : z = (k : ℤ) - 1 := by omega
    rw [hz', sub_add_cancel, key, abs_div, abs_of_pos hm]
    unfold Dd
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hm.le
    have h := dev_mul_choose (m + 1) k
    refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num : 4 ≠ 0)).1 ?_
    rw [Even.pow_abs (by decide)]
    have e1 : (2 * 2 ^ m * √(√(m + 1)) : ℝ) ^ 4 = (m + 1) * (2 ^ (m + 1)) ^ 4 := by
      rw [mul_pow, show (√(√((m : ℝ) + 1))) ^ 4 = ((√(√((m : ℝ) + 1))) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), pow_succ]
      ring
    push_cast at h
    calc _ = ((2 * (k : ℝ) - (m + 1)) ^ 2 * ((m + 1).choose k : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := by rw [← e1]
  · have h1 : cz m (z + 1) = 0 := by unfold cz; rw [ite_eq_right hz]
    have h2 : cz m z = 0 := by unfold cz; rw [ite_eq_right (by omega)]
    rw [h1, h2]; unfold Dd; simp; positivity

/-! ### The central coefficient -/

/-- The scaled binomial profile. -/
noncomputable def wm (m u : ℕ) : ℝ := √m * m.choose u / 2 ^ m

lemma wm_nonneg (m u : ℕ) : 0 ≤ wm m u := by unfold wm; positivity

lemma wm_le_one (m u : ℕ) : wm m u ≤ 1 := by
  unfold wm
  rw [div_le_one (by positivity)]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [choose_sq_le m u, sq_nonneg (m.choose u : ℝ)]

lemma tendsto_central_even : Tendsto (fun k : ℕ => wm (2 * k) k) atTop (𝓝 √(2 / Real.pi)) := by
  have h1 : ∀ k : ℕ, wm (2 * k) k = √(2 * (k / (2 * k + 1)) / Real.Wallis.W k) := by
    intro k
    have h2 := congrArg (fun x : ℕ => (x : ℝ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k))
    rw [show 2 * k - k = k by omega] at h2
    push_cast at h2
    have h3 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have h4 : (0 : ℝ) < (2 * k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
    symm
    rw [Real.Wallis.W_eq_factorial_ratio, ← h2, Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (wm_nonneg _ _)]
    unfold wm
    have h5 : √((2 * k : ℕ) : ℝ) * √((2 * k : ℕ) : ℝ) = 2 * k := by
      rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    rw [show √((2 * k : ℕ) : ℝ) * (2 * k).choose k / 2 ^ (2 * k) *
      (√((2 * k : ℕ) : ℝ) * (2 * k).choose k / 2 ^ (2 * k)) =
      (√((2 * k : ℕ) : ℝ) * √((2 * k : ℕ) : ℝ)) * (2 * k).choose k ^ 2 / (2 ^ (2 * k)) ^ 2 by ring,
      h5, show 4 * k = 2 * k + 2 * k by ring, pow_add]
    field_simp
  simp only [h1]
  refine (Real.continuous_sqrt.tendsto _).comp ?_
  have := (Stirling.tendsto_self_div_two_mul_self_add_one.const_mul 2).div
    Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)
  have h2 : (2 : ℝ) * (1 / 2) / (Real.pi / 2) = 2 / Real.pi := by field_simp
  rw [h2] at this
  exact this

lemma wm_odd (k : ℕ) : wm (2 * k + 1) k =
    √((2 * k + 1) / (2 * k + 2)) * wm (2 * (k + 1)) (k + 1) := by
  have h1 : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  unfold wm
  rw [h1, Real.sqrt_div (by positivity)]
  have h2 : √((2 * (k + 1) : ℕ) : ℝ) = √(2 * k + 2) := by congr 1; push_cast; ring
  have h3 : √((2 * k + 1 : ℕ) : ℝ) = √(2 * k + 1) := by congr 1; push_cast; ring
  have h4 : (0 : ℝ) < √(2 * k + 2) := Real.sqrt_pos.2 (by positivity)
  rw [h2, h3, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ (2 : ℝ) (2 * k + 1)]
  push_cast
  field_simp

lemma tendsto_central : Tendsto (fun m : ℕ => wm m (m / 2)) atTop (𝓝 √(2 / Real.pi)) := by
  have h1 := tendsto_central_even
  have h2 : Tendsto (fun k : ℕ => wm (2 * k + 1) k) atTop (𝓝 √(2 / Real.pi)) := by
    have h3 : Tendsto (fun k : ℕ => √((2 * (k : ℝ) + 1) / (2 * k + 2))) atTop (𝓝 1) := by
      have h4 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
        have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)).const_sub 1
        rwa [mul_zero, sub_zero] at this
      have h5 := (Real.continuous_sqrt.tendsto 1).comp h4
      rw [Real.sqrt_one] at h5
      refine h5.congr fun k => ?_
      simp only [Function.comp]
      congr 1
      field_simp; ring
    have := h3.mul (h1.comp (tendsto_add_atTop_nat 1))
    rw [one_mul] at this
    exact this.congr fun k => (wm_odd k).symm
  rw [Metric.tendsto_atTop] at h1 h2 ⊢
  intro ε hε
  obtain ⟨N1, h1⟩ := h1 ε hε
  obtain ⟨N2, h2⟩ := h2 ε hε
  refine ⟨2 * (N1 + N2) + 2, fun m hm => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [show 2 * k / 2 = k by omega]; exact h1 k (by omega)
  · rw [show (2 * k + 1) / 2 = k by omega]; exact h2 k (by omega)

/-! ### The local limit -/

lemma abs_log_sub_le {y : ℝ} (h : |y| ≤ 1 / 2) : |Real.log (1 + y) - y| ≤ 2 * y ^ 2 := by
  have h1 := abs_le.1 h
  have hp : 0 < 1 + y := by linarith
  have h2 := Real.log_le_sub_one_of_pos hp
  have h3 := Real.one_sub_inv_le_log_of_pos hp
  have h4 : y - 2 * y ^ 2 ≤ 1 - (1 + y)⁻¹ := by
    rw [← sub_nonneg]
    have : 1 - (1 + y)⁻¹ - (y - 2 * y ^ 2) = y ^ 2 * (1 + 2 * y) / (1 + y) := by
      field_simp; ring
    rw [this]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hp.le
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]

/-- The logarithm of a binomial coefficient, corrected by the Gaussian exponent. -/
noncomputable def lgc (m u : ℕ) : ℝ := Real.log (m.choose u) + (2 * u - m : ℝ) ^ 2 / (2 * m)

lemma lgc_step {m u : ℕ} {B : ℝ} (hm : 16 ≤ m) (hB : 16 * B ^ 2 ≤ m)
    (h : (2 * u - m : ℝ) ^ 2 ≤ B ^ 2 * m) :
    |lgc m (u + 1) - lgc m u| ≤ (6 * B ^ 2 + 16) / m := by
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set x : ℝ := (2 * u - m) / m
  have hxm : x * m = 2 * u - m := by simp only [x]; field_simp
  have hx2 : x ^ 2 ≤ B ^ 2 / m := by
    simp only [x]; rw [div_pow, div_le_div_iff₀ (by positivity) hm0]; nlinarith
  have hx1 : x ^ 2 ≤ (1 / 4) ^ 2 := by
    refine hx2.trans ?_
    rw [div_le_iff₀ hm0]; nlinarith
  have hx := abs_le_of_sq_le_sq hx1 (by norm_num)
  have hxa := abs_le.1 hx
  set y : ℝ := x + 2 / m
  have hm2 : (0 : ℝ) < 2 / m := by positivity
  have hm3 : 2 / (m : ℝ) ≤ 1 / 8 := by rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have hy : |y| ≤ 1 / 2 := by simp only [y]; rw [abs_le]; constructor <;> linarith
  have hu : (u : ℝ) < m := by
    have := mul_le_mul_of_nonneg_right hxa.2 hm0.le
    linarith
  have hu' : u < m := by exact_mod_cast hu
  have c1 : (0 : ℝ) < m.choose u := by exact_mod_cast Nat.choose_pos hu'.le
  have c2 : (0 : ℝ) < m.choose (u + 1) := by exact_mod_cast Nat.choose_pos hu'
  have hr : (m.choose (u + 1) : ℝ) = m.choose u * ((1 + -x) / (1 + y)) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq m u)
    push_cast [Nat.cast_sub hu'.le] at this
    have p1 : 0 < 1 + y := by have := abs_le.1 hy; linarith
    rw [mul_div_assoc', eq_div_iff p1.ne']
    have e1 : (1 + y) * m = 2 * (u + 1) := by
      simp only [y]; field_simp; linarith
    have e2 : (1 + -x) * m = 2 * (m - u) := by linarith
    refine mul_right_cancel₀ hm0.ne' ?_
    rw [mul_assoc, e1, mul_assoc, e2]; linarith
  have p1 : 0 < 1 + y := by have := abs_le.1 hy; linarith
  have p2 : 0 < 1 + -x := by linarith
  have hl : Real.log (m.choose (u + 1)) = Real.log (m.choose u) +
      (Real.log (1 + -x) - Real.log (1 + y)) := by
    rw [hr, Real.log_mul c1.ne' (by positivity), Real.log_div p2.ne' p1.ne']
  have l1 := abs_le.1 (abs_log_sub_le (y := -x) (by rw [abs_neg]; linarith))
  have l2 := abs_le.1 (abs_log_sub_le hy)
  have hq : (2 * ((u + 1 : ℕ) : ℝ) - m) ^ 2 / (2 * m) = (2 * u - m : ℝ) ^ 2 / (2 * m) + (x + y) := by
    push_cast; simp only [y, x]; field_simp; ring
  have hy2 : y ^ 2 ≤ 2 * x ^ 2 + 2 * (2 / m) ^ 2 := by
    simp only [y]; nlinarith [sq_nonneg (x - 2 / m)]
  have h4 : (2 / (m : ℝ)) ^ 2 ≤ 1 / m := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hm0]; nlinarith
  have h5 : (6 * B ^ 2 + 16) / m = 6 * (B ^ 2 / m) + 16 * (1 / m) := by ring
  have h6 : (0 : ℝ) < 1 / m := by positivity
  unfold lgc
  rw [hl, hq, h5]
  rw [neg_sq] at l1
  rw [abs_le]; constructor <;> linarith

lemma lgc_far {m : ℕ} {B : ℝ} (hm : 16 ≤ m) (hB : 16 * B ^ 2 ≤ m) (u : ℕ) : ∀ k : ℕ,
    (2 * u - m : ℝ) ^ 2 ≤ B ^ 2 * m → (2 * (u + k : ℕ) - m : ℝ) ^ 2 ≤ B ^ 2 * m →
    |lgc m (u + k) - lgc m u| ≤ k * ((6 * B ^ 2 + 16) / m)
  | 0, _, _ => by simp
  | k + 1, h1, h2 => by
    have h3 : (2 * (u + k : ℕ) - m : ℝ) ^ 2 ≤ B ^ 2 * m := by
      push_cast at h1 h2 ⊢
      have hk : (0 : ℝ) ≤ k := by positivity
      rcases le_total (2 * (u + k : ℝ) - m) 0 with h | h
      · refine le_trans ?_ h1; nlinarith
      · refine le_trans ?_ h2; nlinarith
    have h4 := lgc_far hm hB u k h1 h3
    have h5 := lgc_step hm hB h3
    have h6 := abs_sub_le (lgc m (u + (k + 1))) (lgc m (u + k)) (lgc m u)
    rw [← add_assoc] at h6 ⊢
    push_cast
    linarith

lemma lgc_close {m : ℕ} {B : ℝ} (hB0 : 0 ≤ B) (hm : 16 ≤ m) (hB : 16 * B ^ 2 ≤ m) (u v : ℕ)
    (h1 : (2 * u - m : ℝ) ^ 2 ≤ B ^ 2 * m) (h2 : (2 * v - m : ℝ) ^ 2 ≤ B ^ 2 * m) :
    |lgc m u - lgc m v| ≤ B * (6 * B ^ 2 + 16) / √m := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm]; exact this v u h2 h1 (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hs2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
  refine (lgc_far hm hB v k h2 h1).trans ?_
  have a1 := abs_le.1 (abs_le_of_sq_le_sq (a := 2 * ((v + k : ℕ) : ℝ) - m) (b := B * √m) (by rw [mul_pow, hs2]; exact h1)
    (by positivity))
  have a2 := abs_le.1 (abs_le_of_sq_le_sq (a := 2 * (v : ℝ) - m) (b := B * √m) (by rw [mul_pow, hs2]; exact h2)
    (by positivity))
  push_cast at a1
  have hk : (k : ℝ) ≤ B * √m := by linarith
  calc _ ≤ B * √m * ((6 * B ^ 2 + 16) / m) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by
      nth_rewrite 2 [← hs2]
      field_simp

/-- Local limit theorem for symmetric binomial variables on bounded normalized deviations. -/
lemma local_limit {B : ℝ} (hB1 : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ u : ℕ,
    (2 * u - m : ℝ) ^ 2 ≤ B ^ 2 * m →
      |wm m u - √(2 / Real.pi) * Real.exp (-((2 * u - m : ℝ) ^ 2 / (2 * m)))| ≤ ε := by
  have t1 : Tendsto (fun m : ℕ => B * (6 * B ^ 2 + 16) / √(m : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have t2 : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have t3 := (t1.add t2)
  rw [add_zero] at t3
  have e1 := t3.eventually_le_const (show (0 : ℝ) < min 1 (ε / 4) by positivity)
  have e2 := (Metric.tendsto_nhds.1 tendsto_central) (ε / 2) (by positivity)
  have e3 : ∀ᶠ m : ℕ in atTop, 16 * B ^ 2 ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [e1, e2, e3, eventually_ge_atTop 16] with m h1 h2 h3 h4 u hu
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hc : (2 * (m / 2 : ℕ) - m : ℝ) ^ 2 ≤ 1 := by
    rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
    · rw [show m / 2 = k by omega, hk]; push_cast; ring_nf; norm_num
    · rw [show m / 2 = k by omega, hk]; push_cast; ring_nf; norm_num
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hc' : (2 * (m / 2 : ℕ) - m : ℝ) ^ 2 ≤ B ^ 2 * m := by nlinarith
  have h5 := lgc_close (by linarith) h4 h3 u (m / 2) hu hc'
  set δ : ℝ := lgc m u - lgc m (m / 2) + (2 * (m / 2 : ℕ) - m : ℝ) ^ 2 / (2 * m)
  have hδ : |δ| ≤ min 1 (ε / 4) := by
    refine le_trans ?_ h1
    refine (abs_add_le _ _).trans (add_le_add h5 ?_)
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have hu0 : (u : ℝ) ≤ m := by nlinarith
  have hu1 : u ≤ m := by exact_mod_cast hu0
  have c1 : (0 : ℝ) < m.choose u := by exact_mod_cast Nat.choose_pos hu1
  have c2 : (0 : ℝ) < m.choose (m / 2) := by exact_mod_cast Nat.choose_pos (by omega)
  have e : wm m u = wm m (m / 2) * Real.exp δ *
      Real.exp (-((2 * u - m : ℝ) ^ 2 / (2 * m))) := by
    have : (m.choose u : ℝ) = m.choose (m / 2) * (Real.exp δ *
        Real.exp (-((2 * u - m : ℝ) ^ 2 / (2 * m)))) := by
      rw [← Real.exp_add]
      nth_rewrite 1 [← Real.exp_log c1]
      nth_rewrite 1 [← Real.exp_log c2]
      rw [← Real.exp_add]
      congr 1
      simp only [δ, lgc]; ring
    unfold wm
    rw [this]; ring
  rw [e, ← sub_mul, abs_mul, Real.abs_exp]
  have g1 : Real.exp (-((2 * u - m : ℝ) ^ 2 / (2 * m))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (2 * u - m : ℝ) ^ 2 / (2 * m) := by positivity
    linarith
  have g2 : |wm m (m / 2) * Real.exp δ - √(2 / Real.pi)| ≤ ε := by
    have g3 := Real.abs_exp_sub_one_le (hδ.trans (min_le_left _ _))
    have g4 := wm_le_one m (m / 2)
    have g5 := wm_nonneg m (m / 2)
    rw [Real.dist_eq] at h2
    have g6 : wm m (m / 2) * Real.exp δ - √(2 / Real.pi) =
      wm m (m / 2) * (Real.exp δ - 1) + (wm m (m / 2) - √(2 / Real.pi)) := by ring
    rw [g6]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg g5]
    have g7 : wm m (m / 2) * |Real.exp δ - 1| ≤ 1 * |Real.exp δ - 1| :=
      mul_le_mul_of_nonneg_right g4 (abs_nonneg _)
    have g8 := hδ.trans (min_le_right _ _)
    linarith
  calc _ ≤ ε * 1 := mul_le_mul g2 g1 (Real.exp_pos _).le hε.le
    _ = ε := mul_one ε

end GriffithsRestrictedSums
