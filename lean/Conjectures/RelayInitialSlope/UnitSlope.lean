import Conjectures.RelayInitialSlope.BlockTest
import Conjectures.RelayInitialSlope.Deviation
import Conjectures.RelayInitialSlope.Spanning
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The test gives unit slope
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {W : X → Y → ℝ} {V : X → Z → ℝ}
  {T : Y → Z → ℝ} {Ps P : X → ℝ}

/-- An exponential beats a quadratic polynomial, evaluated at `√n`. -/
lemma eventually_quadratic_le {b : ℝ} (hb : 0 < b) (c₀ c₁ c₂ : ℝ) :
    ∀ᶠ n : ℕ in atTop, c₂ * n + c₁ * √n + c₀ ≤ Real.exp (b * √n) := by
  have h : ∀ k : ℕ, (fun x : ℝ => x ^ k) =o[atTop] fun x => Real.exp (b * x) :=
    fun k => isLittleO_pow_exp_pos_mul_atTop k hb
  have h1 := (((h 2).const_mul_left c₂).add ((h 1).const_mul_left c₁)).add ((h 0).const_mul_left c₀)
  have h2 := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (h1.def one_pos)
  filter_upwards [h2] with n hn
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp, one_mul, pow_one, pow_zero,
    mul_one, Real.sq_sqrt (Nat.cast_nonneg n)] at hn
  exact (le_abs_self _).trans hn

/-- The mean of a function of the direct output. -/
lemma tri_mean_fst (hV : IsChannel V) (P : X → ℝ) (W : X → Y → ℝ) (g : Y → ℝ) :
    ∑ ω, triLaw P W V ω * g ω.2.1 = ∑ y, out P W y * g y := by
  simp only [Fintype.sum_prod_type, triLaw, out, sum_mul]
  rw [sum_comm (γ := Y)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← sum_mul, ← mul_sum, ← mul_sum, (hV x).sum_one, mul_one]

/-- The mean of a function of the relay output. -/
lemma tri_mean_snd (hW : IsChannel W) (P : X → ℝ) (V : X → Z → ℝ) (g : Z → ℝ) :
    ∑ ω, triLaw P W V ω * g ω.2.2 = ∑ z, out P V z * g z := by
  simp only [Fintype.sum_prod_type, triLaw, out, sum_mul]
  rw [sum_comm (γ := Z)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul, ← mul_sum, ← sum_mul, (hW x).sum_one, one_mul]

section
variable (hW : IsChannel W) (hV : IsChannel V) (hT : DegradedBy W V T)
  (hPs : CapacityAchieving W Ps)
include hW hV hT hPs

/-- The logarithmic likelihood ratios of the two outputs have the same mean and the same positive
variance under the law of the mixture, and they are not almost surely equal. -/
lemma exists_statistics (hP : IsLaw P)
    (he : ∀ y z, 0 < out Ps W y → 0 < T y z → out P W y / out Ps W y = out P V z / out Ps V z)
    {x₀ : X} (hx₀ : P x₀ ≠ 0) {z z' : Z} (hz : V x₀ z ≠ 0) (hz' : V x₀ z' ≠ 0)
    (hne : out P V z / out Ps V z ≠ out P V z' / out Ps V z') :
    ∃ D σ : ℝ, 0 ≤ D ∧ 0 < σ ∧
      ∑ ω, triLaw P W V ω * (llr W P Ps ω.2.1 - D) = 0 ∧
      ∑ ω, triLaw P W V ω * (llr V P Ps ω.2.2 - D) = 0 ∧
      ∑ ω, triLaw P W V ω * (llr W P Ps ω.2.1 - D) ^ 2 = σ ^ 2 ∧
      ∑ ω, triLaw P W V ω * (llr V P Ps ω.2.2 - D) ^ 2 = σ ^ 2 ∧
      0 < ∑ ω, triLaw P W V ω * (llr W P Ps ω.2.1 - D - (llr V P Ps ω.2.2 - D)) ^ 2 := by
  have hp := hPs.1
  have h2W : ∀ y, 0 < out P W y → 0 < out Ps W y := fun y h => out_pos_of_out hW hPs h
  have h2V : ∀ z, 0 < out P V z → 0 < out Ps V z := fun z h => outV_pos_of_out hW hV hT hPs h
  have lt := triLaw_isLaw hP hW hV
  have lW := out_isLaw hP hW
  have lV := out_isLaw hP hV
  -- the two likelihood ratios have the same law
  have same : ∀ g : ℝ → ℝ, ∑ z, out P V z * g (llr V P Ps z) = ∑ y, out P W y * g (llr W P Ps y) := by
    intro g
    have e : ∀ z, out P V z * g (llr V P Ps z) = ∑ y, out P W y * T y z * g (llr V P Ps z) := fun z => by
      rw [out_degraded hT, sum_mul]
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have e2 : ∀ z, out P W y * T y z * g (llr V P Ps z) = out P W y * g (llr W P Ps y) * T y z := by
      intro z
      by_cases c1 : out P W y = 0
      · simp [c1]
      by_cases c2 : T y z = 0
      · simp [c2]
      have := he y z (h2W y ((lW.nonneg y).lt_of_ne (Ne.symm c1)))
        (((hT.1 y).nonneg z).lt_of_ne (Ne.symm c2))
      unfold llr
      rw [this]; ring
    rw [sum_congr rfl fun z _ => e2 z, ← mul_sum, (hT.1 y).sum_one, mul_one]
  set D := ∑ y, out P W y * llr W P Ps y with hD
  let f : X × Y × Z → ℝ := fun ω => llr W P Ps ω.2.1 - D
  let g : X × Y × Z → ℝ := fun ω => llr V P Ps ω.2.2 - D
  have f0 : ∑ ω, triLaw P W V ω * f ω = 0 := by
    rw [tri_mean_fst hV P W fun y => llr W P Ps y - D]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, lW.sum_one, ← hD]; ring
  have g0 : ∑ ω, triLaw P W V ω * g ω = 0 := by
    rw [tri_mean_snd hW P V fun z => llr V P Ps z - D, same fun s => s - D]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, lW.sum_one, ← hD]; ring
  set v := ∑ ω, triLaw P W V ω * f ω ^ 2 with hv
  have gv : ∑ ω, triLaw P W V ω * g ω ^ 2 = v := by
    rw [tri_mean_snd hW P V fun z => (llr V P Ps z - D) ^ 2, same fun s => (s - D) ^ 2, hv,
      tri_mean_fst hV P W fun y => (llr W P Ps y - D) ^ 2]
  have hlz : llr V P Ps z ≠ llr V P Ps z' := fun h => hne (by
    have r : ∀ z, V x₀ z ≠ 0 → 0 < out P V z / out Ps V z := fun z hz => by
      have := (lV.nonneg z).lt_of_ne (out_ne_zero hP hV hx₀ hz).symm
      exact div_pos this (h2V z this)
    exact Real.logb_injOn_pos (by norm_num) (Set.mem_Ioi.2 (r z hz)) (Set.mem_Ioi.2 (r z' hz')) h)
  obtain ⟨y₀, -, hy₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := W x₀)
    (by rw [(hW x₀).sum_one]; exact one_ne_zero)
  have posω : ∀ z, V x₀ z ≠ 0 → 0 < triLaw P W V (x₀, y₀, z) := fun z hz =>
    (lt.nonneg _).lt_of_ne (mul_ne_zero hx₀ (mul_ne_zero hy₀ hz)).symm
  have hfg : 0 < ∑ ω, triLaw P W V ω * (f ω - g ω) ^ 2 := by
    obtain ⟨z₁, hz₁, hz₂⟩ : ∃ z₁, V x₀ z₁ ≠ 0 ∧ llr W P Ps y₀ ≠ llr V P Ps z₁ := by
      by_cases h : llr W P Ps y₀ = llr V P Ps z
      · exact ⟨z', hz', h ▸ hlz⟩
      · exact ⟨z, hz, h⟩
    refine sum_pos' (fun ω _ => mul_nonneg (lt.nonneg ω) (sq_nonneg _))
      ⟨(x₀, y₀, z₁), mem_univ _, mul_pos (posω z₁ hz₁) ?_⟩
    have : f (x₀, y₀, z₁) - g (x₀, y₀, z₁) ≠ 0 := by
      simp only [f, g, sub_sub_sub_cancel_right]; exact sub_ne_zero.2 hz₂
    positivity
  have v0 : 0 < v := by
    obtain ⟨z₁, hz₁, hz₂⟩ : ∃ z₁, V x₀ z₁ ≠ 0 ∧ llr V P Ps z₁ ≠ D := by
      by_cases h : llr V P Ps z = D
      · exact ⟨z', hz', h ▸ hlz.symm⟩
      · exact ⟨z, hz, h⟩
    rw [← gv]
    refine sum_pos' (fun ω _ => mul_nonneg (lt.nonneg ω) (sq_nonneg _))
      ⟨(x₀, y₀, z₁), mem_univ _, mul_pos (posω z₁ hz₁) ?_⟩
    have : g (x₀, y₀, z₁) ≠ 0 := sub_ne_zero.2 hz₂
    positivity
  set σ := √v with hσd
  have hσ : 0 < σ := Real.sqrt_pos.2 v0
  have hσ2 : v = σ ^ 2 := (Real.sq_sqrt v0.le).symm
  have D0 : 0 ≤ D := dv_nonneg lW (out_isLaw hp hW) h2W
  exact ⟨D, σ, D0, hσ, f0, g0, hv.symm.trans hσ2, gv.trans hσ2, hfg⟩

/-- **Unit slope from a mixture charging the optimal law.** -/
theorem unit_slope_of_mixture [Nonempty X] (hP : IsLaw P) (h1 : ∀ x, Ps x ≠ 0 → P x ≠ 0)
    (ha : ∀ x, P x ≠ 0 → gapAt W Ps x = 0)
    (he : ∀ y z, 0 < out Ps W y → 0 < T y z → out P W y / out Ps W y = out P V z / out Ps V z)
    {x₀ : X} (hx₀ : P x₀ ≠ 0) {z z' : Z} (hz : V x₀ z ≠ 0) (hz' : V x₀ z' ≠ 0)
    (hne : out P V z / out Ps V z ≠ out P V z' / out Ps V z') :
    HasDerivWithinAt (capacity W V) 1 (Set.Ici 0) 0 := by
  have hp := hPs.1
  have h2W : ∀ y, 0 < out P W y → 0 < out Ps W y := fun y h => out_pos_of_out hW hPs h
  have h2V : ∀ z, 0 < out P V z → 0 < out Ps V z := fun z h => outV_pos_of_out hW hV hT hPs h
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lt := triLaw_isLaw hP hW hV
  obtain ⟨D, σ, D0, hσ, f0, g0, fv, gv, hfg⟩ :=
    exists_statistics hW hV hT hPs hP he hx₀ hz hz' hne
  let f : X × Y × Z → ℝ := fun ω => llr W P Ps ω.2.1 - D
  let g : X × Y × Z → ℝ := fun ω => llr V P Ps ω.2.2 - D
  have c0 := cQ_pos
  obtain ⟨A, A1, hA⟩ := joint_tail lt f0 g0 hσ fv gv hfg
  refine unit_slope_of_tests hW hPs hV fun δ hδ => ?_
  obtain ⟨a, aA, a16⟩ : ∃ a, A ≤ a ∧ 16 / (δ * cQ) ≤ a := ⟨max A _, le_max_left _ _, le_max_right _ _⟩
  have a1 : 1 ≤ a := A1.trans aA
  have a0 : 0 < a := by linarith
  have q0 := Q_pos a
  have big : Tendsto (fun n : ℕ => σ * √n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ
  have E1 := hA a aA
  have E2 := overshoot lt f0 hσ fv a1
  have E3 := eventually_quadratic_le (b := σ / a * Real.log 2) (by positivity) 2 ((a + 1 / a) * σ) D
  have E4 := big.eventually_ge_atTop (max 1 ((3 + 2 * δ) / (δ * cQ * Q a / 4)))
  obtain ⟨n, E1, E2, E3, E4, n0⟩ :=
    (E1.and (E2.and (E3.and (E4.and (eventually_gt_atTop 0))))).exists
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  set r := σ * √n with hr
  have r1 : 1 ≤ r := (le_max_left _ _).trans E4
  have r2 : 3 + 2 * δ ≤ r * (δ * cQ * Q a / 4) := by
    rw [← div_le_iff₀ (by positivity)]; exact (le_max_right _ _).trans E4
  set t := n * D + a * r with ht
  set t' := n * D + (a + 1 / a) * r with ht'
  have t1 : 1 ≤ t := by rw [ht]; nlinarith [mul_nonneg n0'.le D0]
  have tt : t' = t + r / a := by rw [ht, ht']; ring
  have t1' : 1 ≤ t' := by rw [tt]; have : 0 < r / a := by positivity
                          linarith
  have b0 : (0 : ℝ) < 2 ^ (-t) := by positivity
  have bhalf : (2 : ℝ) ^ (-t) ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (-t) ≤ 2 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hsmall : (2 : ℝ) ^ (-t') * (t' + 2) ≤ 2 ^ (-t) := by
    have e1 : (2 : ℝ) ^ (-t') = 2 ^ (-t) * (2 ^ (r / a))⁻¹ := by
      rw [tt, neg_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num) (r / a)]
    have e2 : t' + 2 ≤ 2 ^ (r / a) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine le_trans (le_of_eq ?_) (E3.trans_eq ?_)
      · rw [ht', hr]; ring
      · congr 1; rw [hr]; ring
    rw [e1, mul_assoc]
    refine mul_le_of_le_one_right b0.le ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact e2
  obtain ⟨R, hR, J, hloss, hnoise, hcost⟩ :=
    block_test hW hV hPs hP h1 h2W h2V ha (n := n) (t := t) (t' := t') (κ := r) (by linarith) t1'
  refine ⟨n, n0, R, hR, J, ?_⟩
  have sumf : ∀ ω : Fin n → X × Y × Z, ∑ i, f (ω i) = ∑ i, llr W P Ps (ω i).2.1 - n * D := fun ω => by
    simp only [f, sum_sub_distrib]; simp
  have sumg : ∀ ω : Fin n → X × Y × Z, ∑ i, g (ω i) = ∑ i, llr V P Ps (ω i).2.2 - n * D := fun ω => by
    simp only [g, sum_sub_distrib]; simp
  have L1 : ∑ ω, piLaw (fun _ : Fin n => triLaw P W V) ω * max (∑ i, llr W P Ps (ω i).2.1 - t) 0 ≤
      r * (4 * Q a / a) := by
    refine le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) E2
    rw [sumf, ht, sub_sub]
  have L2 : cQ / 2 * Q a ≤ ∑ ω, if ∑ i, llr W P Ps (ω i).2.1 ≤ t - r ∧ t' ≤ ∑ i, llr V P Ps (ω i).2.2
      then piLaw (fun _ : Fin n => triLaw P W V) ω else 0 := by
    refine E1.trans_eq (sum_congr rfl fun ω _ => ?_)
    have i1 : (∑ i, f (ω i) ≤ (a - 1) * r ∧ (a + 1 / a) * r ≤ ∑ i, g (ω i)) ↔
        (∑ i, llr W P Ps (ω i).2.1 ≤ t - r ∧ t' ≤ ∑ i, llr V P Ps (ω i).2.2) := by
      rw [sumf, sumg, ht, ht']
      constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
    exact if_congr i1 rfl rfl
  have L3 : -1 ≤ Real.logb 2 (1 - 2 ^ (-t)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_neg_one]
    linarith
  have L4 : (2 : ℝ) ^ (-t') / Real.log 2 ≤ 2 ^ (-t) := by
    refine le_trans ?_ hsmall
    rw [div_le_iff₀ l2, mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    nlinarith
  have C1 : 2 ^ (-t) * (r * (cQ / 2 * Q a) - 2) ≤ reportCost R (blk W) (blk V) J := by
    have h3 := mul_le_mul_of_nonneg_left L2 (by positivity : 0 ≤ 2 ^ (-t) * r)
    have h4 := mul_le_mul_of_nonneg_left L3 b0.le
    linarith
  have C2 : n * mutInfo Ps W - mutInfo R (blk W) + reportNoise R (blk W) (blk V) J ≤
      2 ^ (-t) * (3 + r * (4 * Q a / a)) := by
    have h3 := mul_le_mul_of_nonneg_left L1 b0.le
    linarith
  have C3 : 4 * Q a / a ≤ δ * cQ * Q a / 4 := by
    rw [div_le_iff₀ (by positivity)] at a16
    rw [div_le_iff₀ a0]
    have := mul_le_mul_of_nonneg_right a16 (by positivity : 0 ≤ Q a / 4)
    linarith
  have C4 := mul_le_mul_of_nonneg_left C3 (by linarith : 0 ≤ r)
  have C5 : 3 + r * (4 * Q a / a) ≤ δ * (r * (cQ / 2 * Q a) - 2) := by linarith
  have C6 : 0 < r * (cQ / 2 * Q a) - 2 := by
    have : 0 < 3 + r * (4 * Q a / a) := by positivity
    exact pos_of_mul_pos_right (this.trans_le C5) hδ.le
  refine ⟨(mul_pos b0 C6).trans_le C1, C2.trans ?_⟩
  have h5 := mul_le_mul_of_nonneg_left C5 b0.le
  have h6 := mul_le_mul_of_nonneg_left C1 hδ.le
  linarith

/-- **The test gives unit slope.** -/
theorem unit_slope_of_test [Nonempty X] (h : UnitSlopeTest W V Ps) :
    HasDerivWithinAt (capacity W V) 1 (Set.Ici 0) 0 := by
  have hp := hPs.1
  obtain ⟨P₁, hP₁, ha, he, x, z, z', hz, hz', hne⟩ := (unitSlopeTest_iff_edges hW hV hT hPs).1 h
  by_cases hrow : ∃ x₀ z z', Ps x₀ ≠ 0 ∧ V x₀ z ≠ 0 ∧ V x₀ z' ≠ 0 ∧
      out P₁ V z / out Ps V z ≠ out P₁ V z' / out Ps V z'
  · obtain ⟨x₀, z, z', hx₀, hz, hz', hne⟩ := hrow
    have m1 : ∀ x, Ps x ≠ 0 → mix (1 / 2) Ps P₁ x ≠ 0 := fun x hx => by
      have h3 := (hp.nonneg x).lt_of_ne hx.symm
      have h4 := hP₁.nonneg x
      unfold mix; exact ne_of_gt (by linarith)
    have hq : ∀ y, 0 < out Ps W y → out (mix (1 / 2) Ps P₁) W y / out Ps W y =
        (1 + out P₁ W y / out Ps W y) / 2 := fun y hy => by
      rw [out_mix]; field_simp; ring
    have hb : ∀ z, 0 < out Ps V z → out (mix (1 / 2) Ps P₁) V z / out Ps V z =
        (1 + out P₁ V z / out Ps V z) / 2 := fun y hy => by
      rw [out_mix]; field_simp; ring
    refine unit_slope_of_mixture hW hV hT hPs (mix_isLaw (α := 1 / 2) (by norm_num) (by norm_num) hp hP₁)
      m1 (fun x hx => ?_) (fun y z hy hyz => ?_) (m1 x₀ hx₀) hz hz' fun h => hne ?_
    · by_cases h3 : P₁ x = 0
      · exact gapAt_eq_zero hW hPs fun h4 => hx (by simp [mix, h3, h4])
      · exact ha x h3
    · have hz0 : 0 < out Ps V z := by
        rw [out_degraded hT]
        exact sum_pos' (fun y _ => mul_nonneg ((out_isLaw hp hW).nonneg y) ((hT.1 y).nonneg z))
          ⟨y, mem_univ _, mul_pos hy hyz⟩
      rw [hq y hy, hb z hz0, he y z hy hyz]
    · rw [hb z (outV_pos hW hV hT hPs hz), hb z' (outV_pos hW hV hT hPs hz')] at h
      linarith
  · push Not at hrow
    refine unit_slope_of_spanning hW hV hT hPs
      (S := univ.filter fun w => out P₁ V w / out Ps V w = out P₁ V z / out Ps V z)
      (fun x₀ hx₀ => ?_) (x₀ := x) (z := z) (z' := z') (by simp) ?_ hz.ne' hz'.ne'
    · by_cases h3 : ∃ w, V x₀ w ≠ 0 ∧ out P₁ V w / out Ps V w = out P₁ V z / out Ps V z
      · obtain ⟨w, h4, h5⟩ := h3
        right
        intro w' hw'
        by_contra h6
        exact hw' (mem_filter.2 ⟨mem_univ _, (hrow x₀ w' w hx₀ h6 h4).trans h5⟩)
      · left
        intro w hw
        by_contra h6
        exact h3 ⟨w, h6, (mem_filter.1 hw).2⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro h3; rw [h3, sub_self] at hne; exact lt_irrefl _ hne

end

end RelayInitialSlope
