import Conjectures.RelayInitialSlope.Report

/-!
# A binary block test between the optimal law and an active mixture

On blocks of length `n` the input law is the product of the optimal law with probability `1 - 2 ^ (-t)`
and the product of the active mixture with probability `2 ^ (-t)`. The relay reports whether its
likelihood ratio is at least `2 ^ t'`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {W : X → Y → ℝ} {V : X → Z → ℝ}
  {Ps P : X → ℝ}

/-- The logarithmic likelihood ratio of the output of `P` against the output of `Ps`. -/
noncomputable def llr (W : X → Y → ℝ) (P Ps : X → ℝ) (y : Y) : ℝ :=
  Real.logb 2 (out P W y / out Ps W y)

lemma out_blk {n : ℕ} (W : X → Y → ℝ) (P : X → ℝ) :
    out (piLaw fun _ : Fin n => P) (blk W) = piLaw fun _ => out P W := by
  funext y
  simp only [out, piLaw, blk, ← prod_mul_distrib]
  exact sum_pi_prod fun i x => P x * W x (y i)

lemma out_eq_mul (hP : IsLaw P) (hPs : IsLaw Ps) (hW : IsChannel W) (h1 : ∀ x, Ps x ≠ 0 → P x ≠ 0)
    (h2 : ∀ y, 0 < out P W y → 0 < out Ps W y) (y : Y) :
    out P W y = out Ps W y * 2 ^ llr W P Ps y := by
  have n1 := (out_isLaw hP hW).nonneg y
  have n2 := (out_isLaw hPs hW).nonneg y
  rcases n2.eq_or_lt with h | h
  · rw [← h, zero_mul]
    by_contra hne
    exact (h2 y (n1.lt_of_ne (Ne.symm hne))).ne h
  · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    have h3 : out P W y ≠ 0 := out_ne_zero hP hW (h1 x (left_ne_zero_of_mul hx))
      (right_ne_zero_of_mul hx)
    unfold llr
    rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos (n1.lt_of_ne h3.symm) h)]
    field_simp

lemma out_blk_eq_mul (hP : IsLaw P) (hPs : IsLaw Ps) (hW : IsChannel W)
    (h1 : ∀ x, Ps x ≠ 0 → P x ≠ 0) (h2 : ∀ y, 0 < out P W y → 0 < out Ps W y) {n : ℕ} (y : Fin n → Y) :
    out (piLaw fun _ => P) (blk W) y =
      out (piLaw fun _ => Ps) (blk W) y * 2 ^ ∑ t, llr W P Ps (y t) := by
  rw [out_blk, out_blk, Real.rpow_sum_of_pos (by norm_num)]
  unfold piLaw
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun t _ => out_eq_mul hP hPs hW h1 h2 _

/-- A bound for the entropy of a rare event by its cross entropy. -/
lemma h2_le_cross {a t : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 1 ≤ t) :
    h2 a ≤ a * t + 2 * 2 ^ (-t) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l2' : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  set u : ℝ := 2 ^ (-t) with hu
  have u0 : 0 < u := by positivity
  have u1 : u ≤ 1 / 2 := by
    have : u ≤ 2 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have lu : Real.log u = -t * Real.log 2 := Real.log_rpow (by norm_num) _
  have g1 : Real.negMulLog a ≤ a * (t * Real.log 2) + (u - a) := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]; simp [u0.le]
    have := Real.log_le_sub_one_of_pos (div_pos u0 h)
    rw [Real.log_div u0.ne' h.ne', lu] at this
    have h3 := mul_le_mul_of_nonneg_left this ha
    have h4 : a * (u / a - 1) = u - a := by field_simp
    unfold Real.negMulLog
    linarith
  have g2 : Real.negMulLog (1 - a) ≤ (1 - a) * -Real.log (1 - u) + (a - u) := by
    have h1 : 0 ≤ 1 - a := by linarith
    rcases h1.eq_or_lt with h | h
    · rw [← h]; simp; linarith
    have hu' : 0 < 1 - u := by linarith
    have := Real.log_le_sub_one_of_pos (div_pos hu' h)
    rw [Real.log_div hu'.ne' h.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this h1
    have h4 : (1 - a) * ((1 - u) / (1 - a) - 1) = a - u := by field_simp; ring
    unfold Real.negMulLog
    linarith
  have g3 : -Real.log (1 - u) ≤ 2 * u * Real.log 2 := by
    -- convexity of the exponential on `[0, 1/2]`
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos)
      (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 1 / 2)) (by linarith : 0 ≤ 1 - 2 * u)
      (by linarith : 0 ≤ 2 * u) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hc
    rw [show 1 - 2 * u + 2 * u * (1 / 2) = 1 - u by ring, one_div, Real.log_inv] at hc
    linarith
  have g4 : (1 - a) * -Real.log (1 - u) ≤ 2 * u * Real.log 2 := by
    have h5 : 0 ≤ -Real.log (1 - u) := neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))
    nlinarith
  unfold h2
  rw [div_le_iff₀ l2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

section
variable (hW : IsChannel W) (hV : IsChannel V) (hPs : CapacityAchieving W Ps) (hP : IsLaw P)
  (h1 : ∀ x, Ps x ≠ 0 → P x ≠ 0) (h2W : ∀ y, 0 < out P W y → 0 < out Ps W y)
  (h2V : ∀ z, 0 < out P V z → 0 < out Ps V z) (ha : ∀ x, P x ≠ 0 → gapAt W Ps x = 0)
include hW hV hPs hP h1 h2W h2V ha

/-- **The block test**: loss, noise and cost. -/
theorem block_test {n : ℕ} {t t' κ : ℝ} (ht : 0 < t) (ht' : 1 ≤ t') :
    ∃ R : (Fin n → X) → ℝ, IsLaw R ∧ ∃ J : (Fin n → Z) → Bool,
      n * mutInfo Ps W - mutInfo R (blk W) ≤
        2 ^ (-t) * (1 + ∑ ω, piLaw (fun _ : Fin n => triLaw P W V) ω *
          max (∑ i, llr W P Ps (ω i).2.1 - t) 0) ∧
      reportNoise R (blk W) (blk V) J ≤ 2 ^ (-t) + 2 ^ (-t') * (t' + 2) ∧
      2 ^ (-t) * κ * (∑ ω, if ∑ i, llr W P Ps (ω i).2.1 ≤ t - κ ∧ t' ≤ ∑ i, llr V P Ps (ω i).2.2
          then piLaw (fun _ : Fin n => triLaw P W V) ω else 0) +
        2 ^ (-t) * Real.logb 2 (1 - 2 ^ (-t)) - 2 ^ (-t') / Real.log 2 ≤
        reportCost R (blk W) (blk V) J := by
  have hp := hPs.1
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bW := blk_isChannel (ι := Fin n) hW
  have bV := blk_isChannel (ι := Fin n) hV
  have L0 := piLaw_isLaw fun _ : Fin n => hp
  have L1 := piLaw_isLaw fun _ : Fin n => hP
  have α0 : (0 : ℝ) < 2 ^ (-t) := by positivity
  have α1 : (2 : ℝ) ^ (-t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hR := mix_isLaw α0.le α1.le L0 L1
  let J : (Fin n → Z) → Bool := fun z => decide (t' ≤ ∑ i, llr V P Ps (z i))
  have tri : ∀ x y z, piLaw (fun _ : Fin n => triLaw P W V) (fun i => (x i, y i, z i)) =
      piLaw (fun _ => P) x * (blk W x y * blk V x z) := fun x y z => by
    simp only [piLaw, triLaw, blk, prod_mul_distrib]
  -- the false alarm probability
  have hfa : ∑ x, piLaw (fun _ : Fin n => Ps) x * acc (blk V) J x ≤ 2 ^ (-t') := by
    have e : ∑ x, piLaw (fun _ : Fin n => Ps) x * acc (blk V) J x =
        ∑ z, if J z then out (piLaw fun _ => Ps) (blk V) z else 0 := by
      simp only [acc, mul_sum, out]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    have o1 := out_isLaw L1 bV
    have o0 := out_isLaw L0 bV
    rw [e, ← mul_one (2 ^ (-t') : ℝ), ← o1.sum_one, mul_sum]
    refine sum_le_sum fun z _ => ?_
    split_ifs with hz
    · have hz' : t' ≤ ∑ i, llr V P Ps (z i) := by simpa [J] using hz
      rw [out_blk_eq_mul hP hp hV h1 h2V z]
      have h3 : (1 : ℝ) ≤ 2 ^ (-t') * 2 ^ ∑ i, llr V P Ps (z i) := by
        rw [← Real.rpow_add (by norm_num)]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      have := mul_le_mul_of_nonneg_left h3 (o0.nonneg z)
      linarith
    · exact mul_nonneg (by positivity) (o1.nonneg z)
  have a0 := acc_nonneg bV J
  have a1 := acc_le_one bV J
  refine ⟨_, hR, J, ?_, ?_, ?_⟩
  · rw [block_loss hW hPs hR]
    have e0 : ∑ x, mix (2 ^ (-t)) (piLaw fun _ => Ps) (piLaw fun _ => P) x *
        ∑ i : Fin n, gapAt W Ps (x i) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      by_cases hx : piLaw (fun _ : Fin n => P) x = 0
      · have : piLaw (fun _ : Fin n => Ps) x = 0 := by
          obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 hx
          exact prod_eq_zero (mem_univ i) (by by_contra h; exact h1 _ h hi)
        simp [mix, hx, this]
      · rw [sum_eq_zero fun i _ => ha _ (prod_ne_zero_iff.1 hx i (mem_univ i)), mul_zero]
    rw [e0, add_zero, ← out_blk]
    have e1 : out (mix (2 ^ (-t)) (piLaw fun _ => Ps) (piLaw fun _ => P)) (blk (ι := Fin n) W) =
        fun y => (1 - 2 ^ (-t)) * out (piLaw fun _ => Ps) (blk W) y +
          2 ^ (-t) * out (piLaw fun _ => P) (blk W) y := funext fun y => out_mix _ y
    rw [e1]
    refine (dv_mix_le_alt (out_isLaw L0 bW) (out_isLaw L1 bW) ht
      (S := fun y => ∑ i, llr W P Ps (y i)) fun y _ => out_blk_eq_mul hP hp hW h1 h2W y).trans_eq ?_
    simp only [mul_add, mul_one, sum_add_distrib, (out_isLaw L1 bW).sum_one]
    congr 2
    have e2 := tri_sum fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      piLaw (fun _ => P) x * (blk W x y * blk V x z) * max (∑ i, llr W P Ps (y i) - t) 0
    simp only [← tri] at e2
    refine Eq.trans ?_ e2
    simp only [tri, ← sum_mul, ← mul_sum, (bV _).sum_one, mul_one, out]
    rw [sum_comm]
    simp only [sum_mul]
  · refine (reportNoise_mix_le bV J L0 L1 bW α0.le α1.le).trans ?_
    have h3 : ∑ x, piLaw (fun _ : Fin n => Ps) x * h2 (acc (blk V) J x) ≤
        ∑ x, piLaw (fun _ : Fin n => Ps) x * (acc (blk V) J x * t' + 2 * 2 ^ (-t')) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h2_le_cross (a0 x) (a1 x) ht') (L0.nonneg x)
    have h4 : ∑ x, piLaw (fun _ : Fin n => Ps) x * (acc (blk V) J x * t' + 2 * 2 ^ (-t')) =
        (∑ x, piLaw (fun _ : Fin n => Ps) x * acc (blk V) J x) * t' + 2 * 2 ^ (-t') := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, L0.sum_one, one_mul, ← mul_assoc]
    have h5 := mul_le_mul_of_nonneg_right hfa (by linarith : 0 ≤ t')
    linarith
  · have h3 := reportCost_mix_ge bV J L0 L1 bW α0 α1 (κ := κ)
      (A := fun y => ∑ i, llr W P Ps (y i) ≤ t - κ) fun y hy _ => by
        rw [out_blk_eq_mul hP hp hW h1 h2W y]
        have h4 : (2 : ℝ) ^ (-t) * 2 ^ (∑ i, llr W P Ps (y i)) * 2 ^ κ ≤ 1 := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        have := mul_le_mul_of_nonneg_left h4 ((out_isLaw L0 bW).nonneg y)
        linarith
    have h5 : (∑ y, if ∑ i, llr W P Ps (y i) ≤ t - κ then
        hit (piLaw fun _ : Fin n => P) (blk W) (blk V) J y else 0) =
        ∑ ω, if ∑ i, llr W P Ps (ω i).2.1 ≤ t - κ ∧ t' ≤ ∑ i, llr V P Ps (ω i).2.2
          then piLaw (fun _ : Fin n => triLaw P W V) ω else 0 := by
      have e2 := tri_sum fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
        if ∑ i, llr W P Ps (y i) ≤ t - κ ∧ t' ≤ ∑ i, llr V P Ps (z i) then
          piLaw (fun _ => P) x * (blk W x y * blk V x z) else 0
      simp only [← tri] at e2
      refine Eq.trans ?_ e2
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : ∑ i, llr W P Ps (y i) ≤ t - κ
      · simp only [hy, ite_true, true_and, hit, acc, mul_sum, tri]
        refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
        by_cases hz : t' ≤ ∑ i, llr V P Ps (z i) <;> simp [J, hz]
      · simp [hy]
    rw [h5] at h3
    have := div_le_div_of_nonneg_right hfa l2.le
    linarith

end

end RelayInitialSlope
