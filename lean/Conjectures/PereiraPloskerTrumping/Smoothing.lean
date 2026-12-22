module

public import Conjectures.PereiraPloskerTrumping.Core
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Smoothed cumulative sums and moment estimates -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

variable {J K : Type*}

/-- The cumulative sum convolved with the exponential density. -/
noncomputable def hh (α κ : K → ℝ) (t : ℝ) : ℝ := ∑' k, α k * max (1 - Real.exp (κ k - t)) 0

lemma hinge_mem (x : ℝ) : 0 ≤ max (1 - Real.exp x) 0 ∧ max (1 - Real.exp x) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [Real.exp_pos x]) zero_le_one⟩

lemma abs_mul_hinge_le (c x : ℝ) : |c * max (1 - Real.exp x) 0| ≤ |c| := by
  rw [abs_mul, abs_of_nonneg (hinge_mem x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hinge_mem x).2

lemma summable_hh {α : K → ℝ} (hα : Summable fun k => |α k|) (κ : K → ℝ) (t : ℝ) :
    Summable fun k => α k * max (1 - Real.exp (κ k - t)) 0 :=
  Summable.of_norm_bounded hα fun _ => abs_mul_hinge_le _ _

lemma integral_exp_indicator (b c : ℝ) :
    ∫ s in Ioi (0 : ℝ), (Iic b).indicator (fun s => Real.exp (-s) * c) s =
      c * max (1 - Real.exp (-b)) 0 := by
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_mul_const, mul_comm]
  congr 1
  rcases le_total 0 b with h | h
  · rw [← intervalIntegral.integral_of_le h, max_eq_left (by simpa using h)]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := b) (fun s => Real.exp s)
    rw [this, integral_exp]; simp
  · rw [Ioc_eq_empty (by simpa using h), setIntegral_empty,
      max_eq_right (by simpa using h)]

lemma hh_eq_integral [Countable K] {α : K → ℝ} (hα : Summable fun k => |α k|) (κ : K → ℝ) (t : ℝ) :
    hh α κ t = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * cum α κ (t - s) := by
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  have hF : ∀ (c : ℝ) k, (fun s => Real.exp (-s) * (if κ k ≤ t - s then c else 0)) =
      (Iic (t - κ k)).indicator fun s => Real.exp (-s) * c := by
    intro c k; funext s
    by_cases h : κ k ≤ t - s
    · rw [indicator_of_mem (by simp only [mem_Iic]; linarith), ite_eq_left h]
    · rw [indicator_of_notMem (by simp only [mem_Iic]; push Not at h ⊢; linarith), ite_eq_right h,
        mul_zero]
  have hi : ∀ k, IntegrableOn (fun s => Real.exp (-s) * (if κ k ≤ t - s then α k else 0))
      (Ioi 0) := by
    intro k; rw [hF]; exact (hint.mul_const _).indicator measurableSet_Iic
  have hnorm : ∀ k, ∫ s in Ioi (0 : ℝ), ‖Real.exp (-s) * (if κ k ≤ t - s then α k else 0)‖ =
      |α k| * max (1 - Real.exp (-(t - κ k))) 0 := by
    intro k
    rw [← integral_exp_indicator, ← hF]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    split_ifs <;> simp
  have h := hasSum_integral_of_summable_integral_norm hi (by
    simp only [hnorm]
    exact Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (hinge_mem _).1)
      (fun k => mul_le_of_le_one_right (abs_nonneg _) (hinge_mem _).2) hα)
  have e1 : ∀ s, ∑' k, Real.exp (-s) * (if κ k ≤ t - s then α k else 0) =
      Real.exp (-s) * cum α κ (t - s) := fun s => tsum_mul_left
  simp only [e1] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [hF, integral_exp_indicator]; congr 4; ring

lemma hh_nonneg [Countable K] {α : K → ℝ} (hα : Summable fun k => |α k|) (κ : K → ℝ)
    (h : ∀ t, 0 ≤ cum α κ t) (t : ℝ) : 0 ≤ hh α κ t := by
  rw [hh_eq_integral hα]
  exact integral_nonneg fun s => mul_nonneg (Real.exp_nonneg _) (h _)

/-! ### Cumulative sums of finite first moment -/

lemma integrable_tsum_of {α E : Type*} [MeasurableSpace α] {μ : Measure α} [Countable J]
    [NormedAddCommGroup E] {F : J → α → E} {S : α → E}
    (hF : ∀ j, Integrable (F j) μ) (hs : Summable fun j => ∫ a, ‖F j a‖ ∂μ)
    (hm : AEStronglyMeasurable S μ) (hS : ∀ᵐ a ∂μ, ‖S a‖ₑ ≤ ∑' j, ‖F j a‖ₑ) : Integrable S μ := by
  refine ⟨hm, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_ae hS) ?_
  rw [lintegral_tsum fun j => (hF j).1.enorm]
  have e : ∀ j, ∫⁻ a, ‖F j a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F j a‖ ∂μ) := fun j => by
    rw [ofReal_integral_norm_eq_lintegral_enorm (hF j)]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun _ => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

lemma cum_moment [Countable J] {a lam : J → ℝ} (ha : Summable fun j => |a j|)
    (hlam : ∀ j, 0 ≤ lam j) (h0 : ∑' j, a j = 0) (hm : Summable fun j => |a j| * lam j) :
    Integrable (cum a lam) ∧ ∫ t, cum a lam t = -∑' j, a j * lam j := by
  have hc : ∀ t < 0, cum a lam t = 0 := fun t ht => cum_eq_zero (fun j _ => hlam j) ht
  have hF : ∀ t, cum a lam t = ∑' j, (Ico 0 (lam j)).indicator (fun _ => -a j) t := by
    intro t
    rcases lt_or_ge t 0 with ht | ht
    · rw [hc t ht]
      refine ((tsum_congr fun j => ?_).trans tsum_zero).symm
      exact indicator_of_notMem (fun h => absurd h.1 (not_le.2 ht)) _
    · have e : ∀ j, (Ico 0 (lam j)).indicator (fun _ => -a j) t =
          (if lam j ≤ t then a j else 0) - a j := by
        intro j
        by_cases h : lam j ≤ t
        · rw [indicator_of_notMem (fun h' => absurd h'.2 (not_lt.2 h)), ite_eq_left h, sub_self]
        · rw [indicator_of_mem (mem_Ico.2 ⟨ht, not_le.1 h⟩), ite_eq_right h, zero_sub]
      simp only [e]
      rw [Summable.tsum_sub (summable_ite ha _) ha.of_abs, h0, sub_zero, cum]
  have hint : ∀ j, Integrable ((Ico 0 (lam j)).indicator fun _ => -a j) := fun j =>
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  have hI : ∀ (j) (c : ℝ), ∫ t, (Ico 0 (lam j)).indicator (fun _ => c) t = c * lam j := by
    intro j c
    rw [integral_indicator measurableSet_Ico, setIntegral_const, Measure.real, Real.volume_Ico,
      sub_zero, ENNReal.toReal_ofReal (hlam j), smul_eq_mul, mul_comm]
  have hnorm : ∀ j, ∫ t, ‖(Ico 0 (lam j)).indicator (fun _ => -a j) t‖ = |a j| * lam j := by
    intro j
    rw [← hI j |a j|]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_indicator_eq_indicator_norm]; simp
  have hs : Summable fun j => ∫ t, ‖(Ico 0 (lam j)).indicator (fun _ => -a j) t‖ := by
    simpa only [hnorm] using hm
  refine ⟨integrable_tsum_of hint hs (measurable_cum ha lam).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_), ?_⟩
  · rw [hF]; exact enorm_tsum_le_tsum_enorm
  · have h := hasSum_integral_of_summable_integral_norm hint hs
    simp only [← hF, hI] at h
    rw [← h.tsum_eq, ← tsum_neg]
    exact tsum_congr fun j => by ring

/-! ### The dominant coefficient -/

lemma tendsto_dominant {a lam : J → ℝ} (ha : Summable fun j => |a j|) (j₀ : J)
    {η : ℝ} (hη : 0 < η) (hl : ∀ j, j ≠ j₀ → lam j₀ + η ≤ lam j) :
    Tendsto (fun u : ℝ => Real.exp (u * lam j₀) * ∑' j, a j * Real.exp (-u * lam j)) atTop
      (𝓝 (a j₀)) := by
  classical
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
    (f := fun u j => Real.exp (u * lam j₀) * (a j * Real.exp (-u * lam j)))
    (g := fun j => if j = j₀ then a j₀ else 0) (bound := fun j => |a j|) ha (fun j => ?_) ?_
  · simp only [tsum_ite_eq, tsum_mul_left] at h; exact h
  · have e : ∀ u : ℝ, Real.exp (u * lam j₀) * (a j * Real.exp (-u * lam j)) =
        a j * Real.exp (u * -(lam j - lam j₀)) := fun u => by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    simp only [e]
    by_cases hj : j = j₀
    · subst hj; simp
    · rw [ite_eq_right hj]
      have : Tendsto (fun u : ℝ => u * -(lam j - lam j₀)) atTop atBot :=
        tendsto_id.atTop_mul_const_of_neg (by linarith [hl j hj])
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul (a j)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu j
    rw [mul_left_comm, ← Real.exp_add, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    by_cases hj : j = j₀
    · subst hj; linarith
    · nlinarith [hl j hj]

lemma dominant_pos {a lam : J → ℝ} (ha : Summable fun j => |a j|) (j₀ : J) (hne : a j₀ ≠ 0)
    {η : ℝ} (hη : 0 < η) (hl : ∀ j, j ≠ j₀ → lam j₀ + η ≤ lam j)
    (hg : ∀ u > 0, 0 < ∑' j, a j * Real.exp (-u * lam j)) : 0 < a j₀ := by
  refine lt_of_le_of_ne (ge_of_tendsto (tendsto_dominant ha j₀ hη hl) ?_) hne.symm
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact mul_nonneg (Real.exp_nonneg _) (hg u hu).le

lemma exists_ne_zero_of_dominant {a lam : J → ℝ} (ha : Summable fun j => |a j|) (j₀ : J)
    (hne : a j₀ ≠ 0) {η : ℝ} (hη : 0 < η) (hl : ∀ j, j ≠ j₀ → lam j₀ + η ≤ lam j) :
    ∃ u > 0, ∑' j, a j * Real.exp (-u * lam j) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hne (tendsto_nhds_unique (tendsto_dominant ha j₀ hη hl) ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [hcon u hu, mul_zero]

end PereiraPloskerTrumping
