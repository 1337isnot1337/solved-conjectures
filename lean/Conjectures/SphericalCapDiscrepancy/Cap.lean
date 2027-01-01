import Conjectures.SphericalCapDiscrepancy.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The circular mean of the logarithm and the integral forced by a cap

`H τ c t = c - ∑_i (1/2) log max (t (1 - τ_i), τ_i (1 - t))` is, for a tuple whose
points have heights `τ_i` about a pole and `c = log P(X) - n log 2`, the mean over the
latitude circle at area fraction `t` of `log (P(X) / P_X(y))`.  This file proves that
its integral is `c + n/2`, and the lower bounds forced by an excess of points in a cap.
-/

namespace SphericalCapDiscrepancy

open Real Set MeasureTheory intervalIntegral

variable {n : ℕ}

/-- The circular mean of `log (P(X) / P_X)`. -/
noncomputable def Hf (τ : Fin n → ℝ) (c t : ℝ) : ℝ := c - ∑ i, chordMean t (τ i)

lemma chordMax_pos {t τ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < max (t * (1 - τ)) (τ * (1 - t)) := by
  rcases lt_or_eq_of_le hτ.2 with h | h
  · exact lt_max_of_lt_left (mul_pos ht.1 (by linarith))
  · exact lt_max_of_lt_right (by rw [h]; linarith [ht.2])

/-! ### Integrability and the integral -/

lemma intervalIntegrable_log_one_sub (a b : ℝ) :
    IntervalIntegrable (fun t => log (1 - t)) volume a b := by
  have := (intervalIntegrable_log' (a := 1 - a) (b := 1 - b)).comp_sub_left 1
  simpa using this

lemma chordMean_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : chordMean t 0 = log t / 2 := by
  simp [chordMean, ht.1]

lemma chordMean_one (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : chordMean t 1 = log (1 - t) / 2 := by
  have : 0 ≤ 1 - t := by linarith [ht.2]
  simp [chordMean, this]

lemma continuous_chordMean {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Continuous fun t => chordMean t τ := by
  unfold chordMean
  refine Continuous.div_const (Continuous.log (by fun_prop) fun t => ne_of_gt ?_) 2
  rcases le_or_gt t 0 with h | h
  · exact lt_max_of_lt_right (mul_pos hτ.1 (by linarith))
  · exact lt_max_of_lt_left (mul_pos h (by linarith [hτ.2]))

lemma intervalIntegrable_chordMean {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => chordMean t τ) volume 0 1 := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rcases eq_or_lt_of_le hτ.1 with h0 | h0
  · subst h0
    refine (intervalIntegrable_log'.div_const 2).congr fun t ht => ?_
    exact (chordMean_zero t (hI ▸ uIoc_subset_uIcc ht)).symm
  rcases eq_or_lt_of_le hτ.2 with h1 | h1
  · subst h1
    refine ((intervalIntegrable_log_one_sub _ _).div_const 2).congr fun t ht => ?_
    exact (chordMean_one t (hI ▸ uIoc_subset_uIcc ht)).symm
  exact (continuous_chordMean ⟨h0, h1⟩).intervalIntegrable _ _

lemma integral_log_one_sub (a b : ℝ) :
    ∫ t in a..b, log (1 - t) = ∫ t in (1 - b)..(1 - a), log t :=
  integral_comp_sub_left (fun t => log t) 1

lemma integral_chordMean {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, chordMean t τ = -(1 / 2) := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rcases eq_or_lt_of_le hτ.1 with h0 | h0
  · subst h0
    rw [integral_congr (g := fun t => log t / 2) fun t ht => chordMean_zero t (hI ▸ ht),
      intervalIntegral.integral_div, integral_log]
    norm_num
  rcases eq_or_lt_of_le hτ.2 with h1 | h1
  · subst h1
    rw [integral_congr (g := fun t => log (1 - t) / 2) fun t ht => chordMean_one t (hI ▸ ht),
      intervalIntegral.integral_div, integral_log_one_sub, integral_log]
    norm_num
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => chordMean t τ) volume a b :=
    fun a b => (continuous_chordMean ⟨h0, h1⟩).intervalIntegrable _ _
  have h1' : 0 < 1 - τ := by linarith
  have A : ∫ t in (0 : ℝ)..τ, chordMean t τ
      = ∫ t in (0 : ℝ)..τ, (log τ + log (1 - t)) / 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le h0.le] at ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    rw [chordMean, max_eq_right (by nlinarith [ht.2]), log_mul h0.ne' ht1.ne']
  have B : ∫ t in τ..1, chordMean t τ = ∫ t in τ..1, (log t + log (1 - τ)) / 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le h1.le] at ht
    have ht0 : 0 < t := lt_trans h0 ht.1
    rw [chordMean, max_eq_left (by nlinarith [ht.1]), log_mul ht0.ne' h1'.ne']
  rw [← integral_add_adjacent_intervals (hint 0 τ) (hint τ 1), A, B,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_log_one_sub _ _),
    intervalIntegral.integral_add intervalIntegrable_log' intervalIntegrable_const,
    integral_log_one_sub, integral_log, integral_log]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, log_one, mul_zero]
  ring

lemma intervalIntegrable_Hf {τ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) (c : ℝ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (Hf τ c) volume a b := by
  have h : IntervalIntegrable (Hf τ c) volume 0 1 := by
    unfold Hf
    refine intervalIntegrable_const.sub ?_
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) Finset.univ
      (f := fun i t => chordMean t (τ i)) fun i _ => intervalIntegrable_chordMean (hτ i)
    refine this.congr fun t _ => ?_
    simp [Finset.sum_apply]
  refine h.mono_set ?_
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc ha hb

lemma integral_Hf {τ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    ∫ t in (0 : ℝ)..1, Hf τ c t = c + n / 2 := by
  unfold Hf
  have h := fun i => intervalIntegrable_chordMean (hτ i)
  rw [intervalIntegral.integral_sub intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun i _ => h i]
  · simp [integral_chordMean (hτ _)]
    ring
  · refine (IntervalIntegrable.sum (μ := volume) Finset.univ fun i _ => h i).congr fun t _ => ?_
    simp [Finset.sum_apply]

/-! ### Logarithmic radius -/

/-- `s(t) = log (t / (1 - t)) / 2`, so that `t = e^{2s} / (1 + e^{2s})`. -/
noncomputable def sof (t : ℝ) : ℝ := log (t / (1 - t)) / 2

/-- The inverse of `sof`. -/
noncomputable def tof (s : ℝ) : ℝ := exp (2 * s) / (1 + exp (2 * s))

lemma tof_mem (s : ℝ) : tof s ∈ Ioo (0 : ℝ) 1 := by
  have h := exp_pos (2 * s)
  refine ⟨div_pos h (by linarith), ?_⟩
  unfold tof
  rw [div_lt_one (by linarith)]
  linarith

lemma one_sub_tof (s : ℝ) : 1 - tof s = (1 + exp (2 * s))⁻¹ := by
  have h := exp_pos (2 * s)
  unfold tof
  field_simp
  ring

lemma exp_two_sof {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : exp (2 * sof t) = t / (1 - t) := by
  have h : 0 < 1 - t := by linarith [ht.2]
  unfold sof
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), exp_log (div_pos ht.1 h)]

lemma tof_sof {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : tof (sof t) = t := by
  have h : 0 < 1 - t := by linarith [ht.2]
  unfold tof
  rw [exp_two_sof ht]
  field_simp
  ring

lemma hasDerivAt_sof {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt sof (1 / (2 * y * (1 - y))) y := by
  have a1 : 0 < 1 - y := by linarith [hy.2]
  have d0 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have := (((hasDerivAt_id y).div d0 a1.ne').log (div_pos hy.1 a1).ne').div_const 2
  refine this.congr_deriv ?_
  have := hy.1.ne'
  have := a1.ne'
  simp only [id_eq, Pi.div_apply]
  field_simp
  ring

/-- `log max (e^{2s} (1 - τ), τ) / 2`. -/
noncomputable def gg (τ s : ℝ) : ℝ := log (max (exp (2 * s) * (1 - τ)) τ) / 2

lemma chordMean_eq {t τ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    chordMean t τ = log (1 - t) / 2 + gg τ (sof t) := by
  have h : 0 < 1 - t := by linarith [ht.2]
  have e : max (t * (1 - τ)) (τ * (1 - t))
      = (1 - t) * max (exp (2 * sof t) * (1 - τ)) τ := by
    rw [exp_two_sof ht, mul_max_of_nonneg _ _ h.le]
    congr 1
    · field_simp
    · ring
  have hp := chordMax_pos ht hτ
  rw [e] at hp
  rw [chordMean, gg, e, log_mul h.ne' (pos_of_mul_pos_right hp h.le).ne']
  ring

lemma gg_pos {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    0 < max (exp (2 * s) * (1 - τ)) τ := by
  rcases lt_or_eq_of_le hτ.2 with h | h
  · exact lt_max_of_lt_left (mul_pos (exp_pos _) (by linarith))
  · exact lt_max_of_lt_right (by rw [h]; exact one_pos)

lemma gg_mono {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : Monotone (gg τ) := by
  intro a b hab
  unfold gg
  have : 0 ≤ 1 - τ := by linarith [hτ.2]
  gcongr
  exact gg_pos hτ a

lemma gg_of_le {τ s : ℝ} (_hτ : τ ∈ Icc (0 : ℝ) 1) (h : τ ≤ tof s) :
    gg τ s = s + log (1 - τ) / 2 := by
  have h1 : 0 < 1 - τ := by linarith [(tof_mem s).2]
  have h2 : τ ≤ exp (2 * s) * (1 - τ) := by
    have he := exp_pos (2 * s)
    unfold tof at h
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  rw [gg, max_eq_left h2, log_mul (exp_pos _).ne' h1.ne', log_exp]
  ring

lemma convexOn_gg {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : ConvexOn ℝ univ (gg τ) := by
  have lin : ∀ c : ℝ, ConvexOn ℝ univ fun s : ℝ => s + c := fun c =>
    (convexOn_id convex_univ).add_const c
  rcases eq_or_lt_of_le hτ.2 with h1 | h1
  · have : gg τ = fun _ => 0 := by ext s; simp [gg, h1]
    rw [this]; exact convexOn_const 0 convex_univ
  have h1' : 0 < 1 - τ := by linarith
  have e1 : ∀ s : ℝ, log (exp (2 * s) * (1 - τ)) / 2 = s + log (1 - τ) / 2 := by
    intro s
    rw [log_mul (exp_pos _).ne' h1'.ne', log_exp]; ring
  rcases eq_or_lt_of_le hτ.1 with h0 | h0
  · have : gg τ = fun s => s + log (1 - τ) / 2 := by
      ext s
      rw [gg, ← e1, max_eq_left (by rw [← h0]; positivity)]
    rw [this]; exact lin _
  have : gg τ = (fun s => s + log (1 - τ) / 2) ⊔ fun _ => log τ / 2 := by
    ext s
    have hp : 0 < exp (2 * s) * (1 - τ) := mul_pos (exp_pos _) h1'
    have hm : log (max (exp (2 * s) * (1 - τ)) τ)
        = max (log (exp (2 * s) * (1 - τ))) (log τ) := by
      rcases le_total (exp (2 * s) * (1 - τ)) τ with h | h
      · rw [max_eq_right h, max_eq_right (log_le_log hp h)]
      · rw [max_eq_left h, max_eq_left (log_le_log h0 h)]
    rw [Pi.sup_apply, ← e1, gg, hm, max_div_div_right zero_le_two]
  rw [this]
  exact (lin _).sup (convexOn_const _ convex_univ)

/-! ### The variation of `H` -/

/-- As the cap expands, `H` drops at least at the rate given by the points inside. -/
lemma Hf_sub_Hf_ge {τ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) (c : ℝ) {x t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (hxt : x ≤ t) (htt : t ≤ t') :
    ((Finset.univ.filter fun i => τ i ≤ x).card : ℝ) * (sof t' - sof t)
      + n / 2 * (log (1 - t') - log (1 - t)) ≤ Hf τ c t - Hf τ c t' := by
  have hs : sof t ≤ sof t' := by
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 < 1 - t' := by linarith [ht'.2]
    unfold sof
    gcongr ?_ / 2
    refine log_le_log (div_pos ht.1 h1) ?_
    exact div_le_div₀ ht'.1.le htt h2 (by linarith)
  have key : ∀ i, (if τ i ≤ x then sof t' - sof t else 0) + (log (1 - t') - log (1 - t)) / 2
      ≤ chordMean t' (τ i) - chordMean t (τ i) := by
    intro i
    rw [chordMean_eq ht (hτ i), chordMean_eq ht' (hτ i)]
    split_ifs with h
    · have a1 : τ i ≤ tof (sof t) := by rw [tof_sof ht]; linarith
      have a2 : τ i ≤ tof (sof t') := by rw [tof_sof ht']; linarith
      rw [gg_of_le (hτ i) a1, gg_of_le (hτ i) a2]
      linarith
    · have := gg_mono (hτ i) hs
      linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => key i
  rw [Finset.sum_add_distrib, Finset.sum_ite,
    Finset.sum_sub_distrib (f := fun i => chordMean t' (τ i))] at h
  simp only [Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin] at h
  unfold Hf
  linarith

/-- `H(t) ≥ n (x + d - t)² / (2 V)` below an excess of `n d` points in the cap `t ≤ x`,
in the case where the estimate does not reach the far pole. -/
lemma Hf_ge_of_lt {τ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hH : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Hf τ c t) {x e V t : ℝ} (_hx : 0 ≤ x) (he : e < 1)
    (hN : (n : ℝ) * e ≤ ((Finset.univ.filter fun i => τ i ≤ x).card : ℝ))
    (hV : ∀ y ∈ Icc x e, 2 * y * (1 - y) ≤ V) (ht : 0 < t) (hxt : x ≤ t) (hte : t ≤ e) :
    n * (e - t) ^ 2 / (2 * V) ≤ Hf τ c t := by
  have htm : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, lt_of_le_of_lt hte he⟩
  have hem : e ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ht hte, he⟩
  have hVpos : 0 < V := by
    have := hV t ⟨hxt, hte⟩
    have h1 : 0 < 1 - t := by linarith [htm.2]
    nlinarith [mul_pos ht h1]
  have h1 := Hf_sub_Hf_ge hτ c htm hem hxt hte
  have h2 := hH e hem
  have hs : 0 ≤ sof e - sof t := by
    have a1 : 0 < 1 - t := by linarith [htm.2]
    have a2 : 0 < 1 - e := by linarith
    have : sof t ≤ sof e := by
      unfold sof
      gcongr ?_ / 2
      exact log_le_log (div_pos ht a1) (div_le_div₀ hem.1.le hte a2 (by linarith))
    linarith
  -- the elementary function
  set ψ : ℝ → ℝ := fun y => e * (sof e - sof y) + (log (1 - e) - log (1 - y)) / 2
    - (e - y) ^ 2 / (2 * V) with hψ
  have hder : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ
      (-((e - y) / (2 * y * (1 - y))) + (e - y) / V) y := by
    intro y hy
    have a1 : 0 < 1 - y := by linarith [hy.2]
    have d0 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub 1
    have d1 := hasDerivAt_sof hy
    have d2 := d0.log a1.ne'
    have d3 : HasDerivAt (fun y : ℝ => (e - y) ^ 2 / (2 * V)) (-((e - y) / V)) y := by
      have := (((hasDerivAt_id y).const_sub e).pow 2).div_const (2 * V)
      refine this.congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have := (((d1.const_sub (sof e)).const_mul e).add
      ((d2.const_sub (log (1 - e))).div_const 2)).sub d3
    refine this.congr_deriv ?_
    have := hy.1.ne'
    have := a1.ne'
    field_simp
    ring
  have hsub : Icc t e ⊆ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨lt_of_lt_of_le ht hy.1, lt_of_le_of_lt hy.2 he⟩
  have hanti : AntitoneOn ψ (Icc t e) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y hy => (hder y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hder y (hsub (interior_subset hy))).hasDerivWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    have hym := hsub hy'
    have a1 : 0 < 1 - y := by linarith [hym.2]
    have a2 : 0 < 2 * y * (1 - y) := by
      have := hym.1
      positivity
    have a3 : (e - y) / V ≤ (e - y) / (2 * y * (1 - y)) :=
      div_le_div_of_nonneg_left (by linarith [hy'.2]) a2
        (hV y ⟨le_trans hxt hy'.1, hy'.2⟩)
    linarith
  have h3 : ψ e ≤ ψ t :=
    hanti (left_mem_Icc.2 hte) (right_mem_Icc.2 hte) hte
  have h4 : ψ e = 0 := by simp [hψ]
  rw [h4] at h3
  have h5 := mul_le_mul_of_nonneg_right hN hs
  have h6 : (n : ℝ) * ((e - t) ^ 2 / (2 * V))
      ≤ n * (e * (sof e - sof t) + (log (1 - e) - log (1 - t)) / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    simp only [hψ] at h3
    linarith
  calc (n : ℝ) * (e - t) ^ 2 / (2 * V) = n * ((e - t) ^ 2 / (2 * V)) := by ring
    _ ≤ n * (e * (sof e - sof t) + (log (1 - e) - log (1 - t)) / 2) := h6
    _ = n * e * (sof e - sof t) + n / 2 * (log (1 - e) - log (1 - t)) := by ring
    _ ≤ Hf τ c t := by linarith

/-- The same bound when the excess may reach the far pole. -/
lemma Hf_ge {τ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hH : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Hf τ c t) {x d V t : ℝ} (hx : 0 ≤ x) (he : x + d ≤ 1)
    (hN : (n : ℝ) * (x + d) ≤ ((Finset.univ.filter fun i => τ i ≤ x).card : ℝ))
    (hV : ∀ y ∈ Icc x (x + d), 2 * y * (1 - y) ≤ V) (ht : 0 < t) (hxt : x ≤ t)
    (hte : t < x + d) :
    n * (x + d - t) ^ 2 / (2 * V) ≤ Hf τ c t := by
  have key : ∀ e ∈ Ioo t (x + d), n * (e - t) ^ 2 / (2 * V) ≤ Hf τ c t := by
    intro e hee
    refine Hf_ge_of_lt hτ hH hx (lt_of_lt_of_le hee.2 he)
      (le_trans (mul_le_mul_of_nonneg_left hee.2.le (Nat.cast_nonneg n)) hN)
      (fun y hy => hV y ⟨hy.1, le_trans hy.2 hee.2.le⟩) ht hxt hee.1.le
  have hc : Continuous fun e : ℝ => n * (e - t) ^ 2 / (2 * V) := by fun_prop
  have hlim : Filter.Tendsto (fun e : ℝ => n * (e - t) ^ 2 / (2 * V))
      (nhdsWithin (x + d) (Iio (x + d))) (nhds (n * (x + d - t) ^ 2 / (2 * V))) :=
    (hc.tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hte] with e hee using key e hee

lemma integral_sq_sub (a b k : ℝ) :
    ∫ t in a..b, k * (t - a) ^ 2 = k * (b - a) ^ 3 / 3 := by
  rw [intervalIntegral.integral_const_mul,
    integral_comp_sub_right (fun t => t ^ 2) a, integral_pow]
  norm_num; ring

/-- Equation (7): the integral of `H` over the band `[x, x + d]` outside the cap. -/
lemma integral_Hf_ge {τ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hH : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Hf τ c t) {x d V : ℝ} (hx : 0 ≤ x) (hd : 0 < d)
    (he : x + d ≤ 1)
    (hN : (n : ℝ) * (x + d) ≤ ((Finset.univ.filter fun i => τ i ≤ x).card : ℝ))
    (hV : ∀ y ∈ Icc x (x + d), 2 * y * (1 - y) ≤ V) :
    n * d ^ 3 / (6 * V) ≤ ∫ t in x..(x + d), Hf τ c t := by
  have hxe : x ≤ x + d := by linarith
  have e : ∫ t in x..(x + d), n / (2 * V) * (x + d - t) ^ 2 = n * d ^ 3 / (6 * V) := by
    rw [integral_comp_sub_left (fun t => (n : ℝ) / (2 * V) * t ^ 2) (x + d),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  rw [← e]
  refine integral_mono_on_of_le_Ioo hxe (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_Hf hτ c ⟨hx, by linarith⟩ ⟨by linarith, he⟩) fun t ht => ?_
  refine le_of_eq_of_le (by ring) (Hf_ge hτ hH hx he hN hV (lt_of_le_of_lt hx ht.1) ht.1.le ht.2)

set_option maxHeartbeats 800000 in
-- one long calculus argument
/-- Equation (8): for a small excess, a band of width at most `2 d` carries
`(2/3 - 100 d) n d³`. -/
lemma exists_interval_Hf {τ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hH : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Hf τ c t) {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d)
    (hd' : d ≤ 1 / 1000) (he : x + d ≤ 1)
    (hN : (n : ℝ) * (x + d) ≤ ((Finset.univ.filter fun i => τ i ≤ x).card : ℝ)) :
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β ≤ 1 ∧ β - α ≤ 2 * d ∧
      (2 / 3 - 100 * d) * n * d ^ 3 ≤ ∫ t in α..β, Hf τ c t := by
  set v₀ := 2 * x * (1 - x) with hv₀
  have hx1 : x ≤ 1 := by linarith
  have hlip : ∀ y ∈ Icc (0 : ℝ) 1, |2 * y * (1 - y) - v₀| ≤ 2 * |y - x| := by
    intro y hy
    have e : 2 * y * (1 - y) - v₀ = (2 * (1 - x - y)) * (y - x) := by rw [hv₀]; ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have hVd : ∀ y ∈ Icc x (x + d), 2 * y * (1 - y) ≤ v₀ + 2 * d := by
    intro y hy
    have h1 := (abs_le.1 (hlip y ⟨le_trans hx hy.1, le_trans hy.2 he⟩)).2
    rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y - x)] at h1
    linarith [hy.2]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnd : (0 : ℝ) ≤ n * d ^ 3 := by positivity
  have hv0 : 0 ≤ v₀ := by
    rw [hv₀]
    exact mul_nonneg (by linarith) (by linarith)
  have hv12 : v₀ ≤ 1 / 2 := by rw [hv₀]; nlinarith [sq_nonneg (x - 1 / 2)]
  rcases le_or_gt v₀ (1 / 4 - 2 * d) with hsmall | hbig
  · refine ⟨x, x + d, hx, by linarith, he, by linarith, ?_⟩
    refine le_trans ?_ (integral_Hf_ge hτ hH hx hd he hN hVd)
    have h1 : 0 < v₀ + 2 * d := by linarith
    rw [le_div_iff₀ (by linarith)]
    have h2 : (2 / 3 - 100 * d) * (6 * (v₀ + 2 * d)) ≤ 1 := by nlinarith
    calc (2 / 3 - 100 * d) * n * d ^ 3 * (6 * (v₀ + 2 * d))
        = n * d ^ 3 * ((2 / 3 - 100 * d) * (6 * (v₀ + 2 * d))) := by ring
      _ ≤ n * d ^ 3 * 1 := mul_le_mul_of_nonneg_left h2 hnd
      _ = n * d ^ 3 := mul_one _
  have hv8 : 1 / 8 ≤ v₀ := by linarith
  have hx0 : 1 / 16 ≤ x := by
    have : v₀ ≤ 2 * x := by rw [hv₀]; nlinarith
    linarith
  have hx99 : x ≤ 15 / 16 := by
    have : v₀ ≤ 2 * (1 - x) := by rw [hv₀]; nlinarith
    linarith
  have hxm : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set W := v₀ + 8 * d with hW
  set m := v₀ - 8 * d with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hW0 : 0 < W := by rw [hW]; linarith
  have hmW : m ≤ W := by rw [hm, hW]; linarith
  set a := d / W with ha
  have ha0 : 0 < a := div_pos hd hW0
  have hma : m * a ≤ d := by
    rw [ha, mul_div_assoc', div_le_iff₀ hW0, mul_comm d]
    exact mul_le_mul_of_nonneg_right hmW hd.le
  have hy : ∀ y ∈ Icc (x - m * a) x, y ∈ Ioo (0 : ℝ) 1 ∧ m ≤ 2 * y * (1 - y)
      ∧ 2 * y * (1 - y) ≤ W := by
    intro y hy
    have hym : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 := abs_le.1 (hlip y ⟨hym.1.le, hym.2.le⟩)
    have h2 : |y - x| ≤ d := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    refine ⟨hym, ?_, ?_⟩
    · rw [hm]; linarith [h1.1]
    · rw [hW]; linarith [h1.2]
  have hαx : x - m * a ≤ x := by
    have := mul_pos hm0 ha0
    linarith
  -- `s` varies slowly on the left of the cap boundary
  have hsder := fun y (hy : y ∈ Ioo (0 : ℝ) 1) => hasDerivAt_sof hy
  have hmono : MonotoneOn (fun y => y / m - sof y) (Icc (x - m * a) x) ∧
      MonotoneOn sof (Icc (x - m * a) x) := by
    have d1 : ∀ y ∈ Icc (x - m * a) x, HasDerivAt (fun y => y / m - sof y)
        (1 / m - 1 / (2 * y * (1 - y))) y := fun y h =>
      ((hasDerivAt_id y).div_const m).sub (hsder y (hy y h).1)
    constructor
    · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun y h => (d1 y h).continuousAt.continuousWithinAt)
        (fun y h => (d1 y (interior_subset h)).hasDerivWithinAt) fun y h => ?_
      have := one_div_le_one_div_of_le hm0 (hy y (interior_subset h)).2.1
      linarith
    · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun y h => (hsder y (hy y h).1).continuousAt.continuousWithinAt)
        (fun y h => (hsder y (hy y (interior_subset h)).1).hasDerivWithinAt) fun y h => ?_
      exact div_nonneg zero_le_one (le_trans hm0.le (hy y (interior_subset h)).2.1)
  set s₀ := sof x with hs₀
  -- concavity of `H(t(s)) - n W (s - s₀)² / 2`
  set K : ℝ → ℝ := fun s => Hf τ c (tof s) - n * W * (s - s₀) ^ 2 / 2 with hK
  have hKeq : ∀ s, K s = (c + n * log (1 + exp (2 * s)) / 2 - n * W * (s - s₀) ^ 2 / 2)
      - ∑ i, gg (τ i) s := by
    intro s
    have e : ∀ i, chordMean (tof s) (τ i) = -log (1 + exp (2 * s)) / 2 + gg (τ i) s := by
      intro i
      rw [chordMean_eq (tof_mem s) (hτ i), one_sub_tof, log_inv]
      have : sof (tof s) = s := by
        unfold sof
        rw [one_sub_tof]
        unfold tof
        rw [div_inv_eq_mul, div_mul_cancel₀ _ (by positivity : (1 + exp (2 * s)) ≠ 0), log_exp]
        ring
      rw [this]
    simp only [hK, Hf, e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsL : sof (x - m * a) ≤ s₀ :=
    hmono.2 (left_mem_Icc.2 hαx) (right_mem_Icc.2 hαx) hαx
  have hslow : ∀ y ∈ Icc (x - m * a) x, s₀ - sof y ≤ (x - y) / m := by
    intro y h
    have := hmono.1 h (right_mem_Icc.2 hαx) h.2
    simp only at this
    rw [sub_div]
    linarith
  have hsa : s₀ - a ≤ sof (x - m * a) := by
    have := hslow _ (left_mem_Icc.2 hαx)
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hm0.ne'] at this
    linarith
  have hsW : ∀ s ∈ Icc (s₀ - a) s₀, 2 * tof s * (1 - tof s) ≤ W := by
    intro s hs
    have hda : a ≤ 8 * d := by
      rw [ha, div_le_iff₀ hW0]
      have : 1 / 8 ≤ W := by rw [hW]; linarith
      nlinarith
    -- `t(s)` moves at speed at most `1/2`
    have htd : ∀ r : ℝ, HasDerivAt tof (2 * tof r * (1 - tof r)) r := by
      intro r
      have d0 : HasDerivAt (fun r : ℝ => exp (2 * r)) (exp (2 * r) * 2) r := by
        simpa using ((hasDerivAt_id r).const_mul 2).exp
      have := d0.div (d0.const_add 1) (by positivity)
      refine this.congr_deriv ?_
      rw [one_sub_tof]
      unfold tof
      field_simp
      ring
    have hbound : ‖tof s - tof s₀‖ ≤ 1 / 2 * ‖s - s₀‖ := by
      refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ => (htd r).hasDerivWithinAt) (fun r _ => ?_) (mem_univ _) (mem_univ _)
      have h1 := (tof_mem r).1
      have h2 := (tof_mem r).2
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith [sq_nonneg (tof r - 1 / 2)]
    rw [hs₀, tof_sof hxm, ← hs₀] at hbound
    have h3 : |s - s₀| ≤ a := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have h4 := (abs_le.1 (hlip (tof s) ⟨(tof_mem s).1.le, (tof_mem s).2.le⟩)).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
    rw [hW]
    linarith
  have hconc : ConcaveOn ℝ (Icc (s₀ - a) s₀) K := by
    have h1 : ConcaveOn ℝ (Icc (s₀ - a) s₀)
        (fun s => c + n * log (1 + exp (2 * s)) / 2 - n * W * (s - s₀) ^ 2 / 2) := by
      have d1 : ∀ s : ℝ, HasDerivAt
          (fun s => c + n * log (1 + exp (2 * s)) / 2 - n * W * (s - s₀) ^ 2 / 2)
          (n * tof s - n * W * (s - s₀)) s := by
        intro s
        have d0 : HasDerivAt (fun r : ℝ => exp (2 * r)) (exp (2 * s) * 2) s := by
          simpa using ((hasDerivAt_id s).const_mul 2).exp
        have dl :=
          ((((d0.const_add 1).log (by positivity)).const_mul (n : ℝ)).div_const 2).const_add c
        have dq := ((((hasDerivAt_id s).sub_const s₀).pow 2).const_mul (n * W)).div_const 2
        refine (dl.sub dq).congr_deriv ?_
        unfold tof
        simp only [id_eq]
        field_simp
        ring
      have d2 : ∀ s : ℝ, HasDerivAt (fun s => n * tof s - n * W * (s - s₀))
          (n * (2 * tof s * (1 - tof s)) - n * W) s := by
        intro s
        have d0 : HasDerivAt (fun r : ℝ => exp (2 * r)) (exp (2 * s) * 2) s := by
          simpa using ((hasDerivAt_id s).const_mul 2).exp
        have dt : HasDerivAt tof (2 * tof s * (1 - tof s)) s := by
          refine (d0.div (d0.const_add 1) (by positivity)).congr_deriv ?_
          rw [one_sub_tof]
          unfold tof
          field_simp
          ring
        exact ((dt.const_mul (n : ℝ)).sub
          (((hasDerivAt_id s).sub_const s₀).const_mul (n * W))).congr_deriv (by ring)
      refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
        (fun s _ => (d1 s).continuousAt.continuousWithinAt)
        (fun s _ => (d1 s).hasDerivWithinAt) (fun s _ => (d2 s).hasDerivWithinAt) fun s hs => ?_
      have := mul_le_mul_of_nonneg_left (hsW s (interior_subset hs)) hn0
      linarith
    have h2 : ConvexOn ℝ (Icc (s₀ - a) s₀) fun s => ∑ i, gg (τ i) s := by
      have : ∀ t : Finset (Fin n), ConvexOn ℝ univ fun s => ∑ i ∈ t, gg (τ i) s := by
        intro t
        induction t using Finset.induction with
        | empty => simpa using convexOn_const (𝕜 := ℝ) (0 : ℝ) convex_univ
        | insert i t hi ih =>
          simp only [Finset.sum_insert hi]
          exact (convexOn_gg (hτ i)).add ih
      exact (this Finset.univ).subset (subset_univ _) (convex_Icc _ _)
    exact (h1.sub h2).congr fun s _ => (hKeq s).symm
  -- the two end values
  have hA : n * W * a ^ 2 / 2 ≤ K s₀ := by
    have h := Hf_ge hτ hH hx he hN (fun y hy => le_trans (hVd y hy)
      (by rw [hW]; linarith : v₀ + 2 * d ≤ W)) hxm.1 le_rfl (by linarith)
    have e : n * W * a ^ 2 / 2 = n * (x + d - x) ^ 2 / (2 * W) := by
      rw [ha]; field_simp; ring
    have e2 : K s₀ = Hf τ c x := by
      simp [hK, hs₀, tof_sof hxm]
    rw [e, e2]; exact h
  have hB : -(n * W * a ^ 2 / 2) ≤ K (s₀ - a) := by
    have h := hH _ (tof_mem (s₀ - a))
    have e : n * W * (s₀ - a - s₀) ^ 2 / 2 = n * W * a ^ 2 / 2 := by ring
    simp only [hK, e]
    linarith
  have hprof : ∀ y ∈ Icc (x - m * a) x,
      n * W / (2 * m ^ 2) * (y - (x - m * a)) ^ 2 ≤ Hf τ c y := by
    intro y h
    have hym := (hy y h).1
    set k := s₀ - sof y with hk
    have hk0 : 0 ≤ k := by
      have := hmono.2 h (right_mem_Icc.2 hαx) h.2
      rw [hk, hs₀]; linarith
    have hkm : k ≤ (x - y) / m := hslow y h
    have hka : (x - y) / m ≤ a := by
      rw [div_le_iff₀ hm0]; linarith [h.1, mul_comm a m]
    have hka' : k ≤ a := le_trans hkm hka
    set θ := k / a with hθ
    have hθ0 : 0 ≤ θ := div_nonneg hk0 ha0.le
    have hθ1 : θ ≤ 1 := (div_le_one ha0).2 hka'
    have hc := hconc.2 (right_mem_Icc.2 (by linarith : s₀ - a ≤ s₀))
      (left_mem_Icc.2 (by linarith : s₀ - a ≤ s₀)) (sub_nonneg.2 hθ1) hθ0 (by ring)
    have e : (1 - θ) • s₀ + θ • (s₀ - a) = sof y := by
      simp only [smul_eq_mul, hθ]
      field_simp
      rw [hk]; ring
    rw [e] at hc
    simp only [smul_eq_mul] at hc
    have e2 : K (sof y) = Hf τ c y - n * W * k ^ 2 / 2 := by
      simp only [hK, tof_sof hym, hk]; ring
    have h3 := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hθ1)
    have h4 := mul_le_mul_of_nonneg_left hB hθ0
    have h5 : n * W * (a - k) ^ 2 / 2 ≤ Hf τ c y := by
      have e3 : n * W * (a - k) ^ 2 / 2 = (1 - θ) * (n * W * a ^ 2 / 2)
          + θ * -(n * W * a ^ 2 / 2) + n * W * k ^ 2 / 2 := by
        rw [hθ]; field_simp; ring
      rw [e3]; linarith
    refine le_trans ?_ h5
    have h6 : (y - (x - m * a)) / m ≤ a - k := by
      have e4 : (y - (x - m * a)) / m = a - (x - y) / m := by field_simp; ring
      rw [e4]; linarith
    have h7 : 0 ≤ (y - (x - m * a)) / m := div_nonneg (by linarith [h.1]) hm0.le
    have h8 := pow_le_pow_left₀ h7 h6 2
    have h9 : (0 : ℝ) ≤ n * W := mul_nonneg hn0 hW0.le
    have h10 := mul_le_mul_of_nonneg_left h8 h9
    have e5 : n * W / (2 * m ^ 2) * (y - (x - m * a)) ^ 2
        = n * W * ((y - (x - m * a)) / m) ^ 2 / 2 := by
      rw [div_pow]; field_simp
    rw [e5]; linarith
  have hα0 : 0 ≤ x - m * a := by linarith
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hx1⟩
  have hαI : x - m * a ∈ Icc (0 : ℝ) 1 := ⟨hα0, by linarith⟩
  have heI : x + d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, he⟩
  refine ⟨x - m * a, x + d, hα0, by linarith, he, by linarith, ?_⟩
  rw [← integral_add_adjacent_intervals (intervalIntegrable_Hf hτ c hαI hxI)
    (intervalIntegrable_Hf hτ c hxI heI)]
  have hright := integral_Hf_ge hτ hH hx hd he hN (V := W)
    (fun y hy => le_trans (hVd y hy) (by rw [hW]; linarith))
  have hleft : n * m * d ^ 3 / (6 * W ^ 2) ≤ ∫ t in (x - m * a)..x, Hf τ c t := by
    have e : ∫ t in (x - m * a)..x, n * W / (2 * m ^ 2) * (t - (x - m * a)) ^ 2
        = n * m * d ^ 3 / (6 * W ^ 2) := by
      rw [integral_sq_sub, sub_sub_cancel, ha]
      field_simp
      ring
    rw [← e]
    exact integral_mono_on hαx (Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_Hf hτ c hαI hxI) hprof
  refine le_trans ?_ (add_le_add hleft hright)
  have e : n * m * d ^ 3 / (6 * W ^ 2) + n * d ^ 3 / (6 * W)
      = n * d ^ 3 * (v₀ / (3 * W ^ 2)) := by
    have : m + W = 2 * v₀ := by rw [hm, hW]; ring
    field_simp
    linear_combination 3 * this
  rw [e, mul_assoc, mul_comm (2 / 3 - 100 * d)]
  refine mul_le_mul_of_nonneg_left ?_ hnd
  rw [le_div_iff₀ (by positivity), hW]
  have hv0' : 0 < v₀ := by linarith
  have h1 : (2 / 3 - 100 * d) * 3 * (v₀ + 8 * d) ^ 2 ≤ v₀ := by
    have h2 : 2 * v₀ ^ 2 ≤ v₀ := by nlinarith
    have h3 : 32 * d * v₀ ≤ 16 * d := by nlinarith
    have h4 : 128 * d ^ 2 ≤ d := by nlinarith
    have h5 : d * (1 / 64) ≤ d * v₀ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hd.le
    nlinarith [mul_nonneg (mul_nonneg hd.le hd.le) hv0, pow_pos hd 3]
  linarith

end SphericalCapDiscrepancy
