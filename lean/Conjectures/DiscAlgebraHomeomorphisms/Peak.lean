import Conjectures.DiscAlgebraHomeomorphisms.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Peak functions for closed null sets on the circle

For a compact subset `E` of the unit circle with one-dimensional Hausdorff measure `0` there is a
function `p` in the disc algebra with `p = 1` on `E` and `|p| < 1` elsewhere on the closed disc
(Fatou).
-/

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace DiscAlgebraHomeomorphisms

/-- A compact set of linear measure zero is covered by finitely many balls centred in the set whose
radii have an arbitrarily small sum. -/
theorem exists_small_cover {E : Set ℂ} (hE : IsCompact E) (h0 : μH[1] E = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (η : ℕ → ℂ) (δ : ℕ → ℝ), (∀ i ∈ s, η i ∈ E) ∧ (∀ i, 0 < δ i) ∧
      E ⊆ ⋃ i ∈ s, ball (η i) (δ i) ∧ ∑ i ∈ s, δ i ≤ ε := by
  classical
  rw [Measure.hausdorffMeasure_apply] at h0
  have h1 := (ENNReal.iSup_eq_zero.1 (ENNReal.iSup_eq_zero.1 h0 1) one_pos)
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by positivity)
  rw [← h1] at hε2
  simp only [iInf_lt_iff] at hε2
  obtain ⟨t, ht, htd, hts⟩ := hε2
  have hfin : ∀ n, ediam (t n) ≠ ⊤ := fun n => ((htd n).trans_lt ENNReal.one_lt_top).ne
  set d : ℕ → ℝ := fun n => (ediam (t n)).toReal with hd
  let η : ℕ → ℂ := fun n => if h : (t n ∩ E).Nonempty then h.some else 0
  let δ : ℕ → ℝ := fun n => d n + ε / 2 * (1 / 2) ^ (n + 1)
  have hδ : ∀ i, 0 < δ i := fun i => by
    have : 0 ≤ d i := ENNReal.toReal_nonneg
    positivity
  have hcov : ∀ x ∈ E, ∃ n, (t n ∩ E).Nonempty ∧ x ∈ ball (η n) (δ n) := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hx)
    have hne : (t n ∩ E).Nonempty := ⟨x, hn, hx⟩
    refine ⟨n, hne, ?_⟩
    have hη : η n ∈ t n ∩ E := by simp only [η, dite_eq_left hne]; exact hne.some_mem
    have : dist x (η n) ≤ d n := by
      rw [dist_edist]
      exact ENNReal.toReal_mono (hfin n) (edist_le_ediam_of_mem hn hη.1)
    rw [mem_ball]
    have : 0 < ε / 2 * (1 / 2) ^ (n + 1) := by positivity
    simp only [δ]; linarith
  obtain ⟨s, hs⟩ := hE.elim_finite_subcover
    (fun n : ℕ => ⋃ (_ : (t n ∩ E).Nonempty), ball (η n) (δ n))
    (fun n => isOpen_iUnion fun _ => isOpen_ball) (fun x hx => by
      obtain ⟨n, hn, hxn⟩ := hcov x hx
      exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hn, hxn⟩⟩)
  refine ⟨s.filter fun n => (t n ∩ E).Nonempty, η, δ, ?_, hδ, ?_, ?_⟩
  · intro i hi
    have hne := (Finset.mem_filter.1 hi).2
    simp only [η, dite_eq_left hne]; exact hne.some_mem.2
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hs hx)
    simp only [mem_iUnion, exists_prop] at hn ⊢
    exact ⟨n, Finset.mem_filter.2 ⟨hn.1, hn.2.1⟩, hn.2.2⟩
  · set s' := s.filter fun n => (t n ∩ E).Nonempty
    have e1 : ∑ i ∈ s', d i ≤ ε / 2 := by
      have : ENNReal.ofReal (∑ i ∈ s', d i) ≤ ENNReal.ofReal (ε / 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
        refine le_trans ?_ hts.le
        refine le_trans (Finset.sum_le_sum fun i hi => ?_) (ENNReal.sum_le_tsum s')
        have hne : (t i).Nonempty := (Finset.mem_filter.1 hi).2.mono inter_subset_left
        rw [ENNReal.ofReal_toReal (hfin i)]
        simp [hne]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    have e2 : ∑ i ∈ s', ε / 2 * (1 / 2 : ℝ) ^ (i + 1) ≤ ε / 2 := by
      have hsum : HasSum (fun i : ℕ => ε / 2 * (1 / 2 : ℝ) ^ (i + 1)) (ε / 2) := by
        have := (hasSum_geometric_two.mul_left (ε / 2 * (1 / 2)))
        convert! this using 1
        · funext i; ring
        · ring
      exact sum_le_hasSum s' (fun i _ => by positivity) hsum
    rw [Finset.sum_add_distrib]; linarith

/-- The building block `δ / (1 + δ - η̄ w)` is large near `η` and small elsewhere. -/
noncomputable def bump (η : ℂ) (δ : ℝ) (w : ℂ) : ℂ := δ / (1 + δ - (starRingEnd ℂ) η * w)

section bump

variable {η w : ℂ} {δ : ℝ}

theorem re_mul_le_one (hη : ‖η‖ = 1) (hw : ‖w‖ ≤ 1) : ((starRingEnd ℂ) η * w).re ≤ 1 :=
  (Complex.re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj, hη, one_mul]; exact hw)

theorem norm_one_sub_conj_mul (hη : ‖η‖ = 1) : ‖1 - (starRingEnd ℂ) η * w‖ = ‖w - η‖ := by
  have : (starRingEnd ℂ) η * η = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]; simp
  rw [← this, ← mul_sub, norm_mul, RCLike.norm_conj, hη, one_mul, norm_sub_rev]

theorem bump_denom_re (hη : ‖η‖ = 1) (hw : ‖w‖ ≤ 1) :
    δ ≤ (1 + δ - (starRingEnd ℂ) η * w : ℂ).re := by
  have := re_mul_le_one hη hw
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith

theorem bump_denom_ne (hη : ‖η‖ = 1) (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) :
    (1 + δ - (starRingEnd ℂ) η * w : ℂ) ≠ 0 := fun h => by
  have := bump_denom_re (δ := δ) hη hw
  rw [h, Complex.zero_re] at this; linarith

theorem bump_inDiscAlgebra (hη : ‖η‖ = 1) (hδ : 0 < δ) : InDiscAlgebra (bump η δ) := by
  refine inDiscAlgebra_iff.2 ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have := bump_denom_ne hη hδ (mem_ball_zero_iff.1 hw).le
    unfold bump
    fun_prop (disch := exact this)
  · have := bump_denom_ne hη hδ (mem_closedBall_zero_iff.1 hw)
    unfold bump
    fun_prop (disch := exact this)

theorem bump_re (hη : ‖η‖ = 1) (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) :
    0 ≤ (bump η δ w).re := by
  have := bump_denom_re (δ := δ) hη hw
  rw [bump, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_nonneg hδ.le (div_nonneg (hδ.le.trans this) (Complex.normSq_nonneg _))

theorem bump_re_large (hη : ‖η‖ = 1) (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) (h : ‖w - η‖ ≤ δ) :
    1 / 4 ≤ (bump η δ w).re := by
  have h1 := bump_denom_re (δ := δ) hη hw
  have h2 : ‖(1 + δ - (starRingEnd ℂ) η * w : ℂ)‖ ≤ 2 * δ := by
    have : (1 + δ - (starRingEnd ℂ) η * w : ℂ) = (1 - (starRingEnd ℂ) η * w) + δ := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one_sub_conj_mul hη, Complex.norm_real, Real.norm_of_nonneg hδ.le]; linarith
  have h3 := norm_pos_iff.2 (bump_denom_ne hη hδ hw)
  rw [bump, div_eq_mul_inv (δ : ℂ), Complex.re_ofReal_mul, Complex.inv_re,
    Complex.normSq_eq_norm_sq, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem bump_norm_le (hη : ‖η‖ = 1) (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) {d : ℝ} (hd : 0 < d)
    (h : d ≤ ‖w - η‖) : ‖bump η δ w‖ ≤ δ / d := by
  have h1 : ‖w - η‖ ≤ ‖(1 + δ - (starRingEnd ℂ) η * w : ℂ)‖ := by
    rw [← norm_one_sub_conj_mul hη]
    have h2 := re_mul_le_one hη hw
    rw [← Real.sqrt_sq (norm_nonneg (1 - _)), ← Real.sqrt_sq (norm_nonneg (1 + _ - _))]
    apply Real.sqrt_le_sqrt
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
      Complex.add_im, Complex.one_im, Complex.ofReal_im]
    nlinarith
  rw [bump, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  exact div_le_div_of_nonneg_left hδ.le hd (h.trans h1)

end bump

/-- For each `ε` a disc algebra function with nonnegative real part, at least `1/4` on `E` and small
away from `E`. -/
theorem exists_layer {E : Set ℂ} (hE : IsCompact E) (hEs : E ⊆ sphere 0 1) (h0 : μH[1] E = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ q : ℂ → ℂ, InDiscAlgebra q ∧ (∀ w, ‖w‖ ≤ 1 → 0 ≤ (q w).re) ∧
      (∀ w ∈ E, 1 / 4 ≤ (q w).re) ∧
      ∀ w, ‖w‖ ≤ 1 → ∀ d, 0 < d → (∀ η ∈ E, d ≤ ‖w - η‖) → ‖q w‖ ≤ ε / d := by
  obtain ⟨s, η, δ, hη, hδ, hcov, hsum⟩ := exists_small_cover hE h0 hε
  have hη1 : ∀ i ∈ s, ‖η i‖ = 1 := fun i hi => mem_sphere_zero_iff_norm.1 (hEs (hη i hi))
  refine ⟨fun w => ∑ i ∈ s, bump (η i) (δ i) w, ?_, fun w hw => ?_, fun w hw => ?_,
    fun w hw d hd h => ?_⟩
  · exact inDiscAlgebra_iff.2 ⟨DifferentiableOn.fun_sum fun i hi =>
      (bump_inDiscAlgebra (hη1 i hi) (hδ i)).differentiableOn, continuousOn_finsetSum _ fun i hi =>
      (bump_inDiscAlgebra (hη1 i hi) (hδ i)).continuousOn⟩
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg fun i hi => bump_re (hη1 i hi) (hδ i) hw
  · have hw1 : ‖w‖ ≤ 1 := (mem_sphere_zero_iff_norm.1 (hEs hw)).le
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hcov hw)
    rw [Complex.re_sum]
    refine (bump_re_large (hη1 i hi) (hδ i) hw1 (mem_ball_iff_norm.1 hwi).le).trans ?_
    exact Finset.single_le_sum (f := fun i => (bump (η i) (δ i) w).re)
      (fun i hi => bump_re (hη1 i hi) (hδ i) hw1) hi
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi =>
      bump_norm_le (hη1 i hi) (hδ i) hw hd (h _ (hη i hi))).trans ?_)
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hsum hd.le

/-- **Fatou's peak function.** A compact subset of the unit circle of linear measure zero is a peak
set of the disc algebra. -/
theorem exists_peak {E : Set ℂ} (hE : IsCompact E) (hEs : E ⊆ sphere 0 1) (h0 : μH[1] E = 0) :
    ∃ p : ℂ → ℂ, InDiscAlgebra p ∧ (∀ w ∈ E, p w = 1) ∧
      ∀ w, ‖w‖ ≤ 1 → w ∉ E → ‖p w‖ < 1 := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, diffContOnCl_const, by simp, by simp⟩
  choose q hqA hq0 hqE hqd using fun n : ℕ =>
    exists_layer hE hEs h0 (ε := (1 / 2 : ℝ) ^ n) (by positivity)
  let Q : ℂ → ℂ := fun w => ∑' n, q n w
  -- a uniform bound near each point off `E`
  have hloc : ∀ w₀, w₀ ∉ E → ∃ d > 0, ∀ w ∈ ball w₀ d, ‖w‖ ≤ 1 → ∀ n,
      ‖q n w‖ ≤ (1 / 2 : ℝ) ^ n / d := by
    intro w₀ hw₀
    obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.1 hE.isClosed.isOpen_compl w₀ hw₀
    refine ⟨r / 2, half_pos hr, fun w hw hw1 n => hqd n w hw1 _ (half_pos hr) fun η hη => ?_⟩
    by_contra hcon
    push Not at hcon
    refine hrE (?_ : η ∈ ball w₀ r) hη
    rw [mem_ball] at hw ⊢
    have := dist_triangle η w w₀
    rw [← dist_eq_norm, dist_comm] at hcon
    linarith
  have hgeo : ∀ d : ℝ, Summable fun n : ℕ => (1 / 2 : ℝ) ^ n / d := fun d =>
    summable_geometric_two.div_const d
  have hsm : ∀ w, ‖w‖ ≤ 1 → w ∉ E → Summable fun n => q n w := by
    intro w hw hwE
    obtain ⟨d, hd, h⟩ := hloc w hwE
    exact (hgeo d).of_norm_bounded fun n => h w (mem_ball_self hd) hw n
  have hre : ∀ w, ‖w‖ ≤ 1 → w ∉ E → ∀ N, (∑ n ∈ Finset.range N, q n w).re ≤ (Q w).re := by
    intro w hw hwE N
    have hs := hsm w hw hwE
    have := (Complex.hasSum_re hs.hasSum)
    rw [Complex.re_sum]
    exact sum_le_hasSum _ (fun n _ => hq0 n w hw) this
  have hre0 : ∀ w, ‖w‖ ≤ 1 → w ∉ E → 0 ≤ (Q w).re := fun w hw hwE => by
    simpa using hre w hw hwE 0
  have hden : ∀ w, ‖w‖ ≤ 1 → w ∉ E → 1 + Q w ≠ 0 := fun w hw hwE h => by
    have := hre0 w hw hwE
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h2; linarith
  let p : ℂ → ℂ := fun w => if w ∈ E then 1 else 1 - (1 + Q w)⁻¹
  have hpo : ∀ w, w ∉ E → p w = 1 - (1 + Q w)⁻¹ := fun w hw => ite_eq_right hw
  have hpE : ∀ w ∈ E, p w = 1 := fun w hw => ite_eq_left hw
  have hballE : ∀ w ∈ ball (0 : ℂ) 1, w ∉ E := fun w hw hwE => by
    rw [mem_ball_zero_iff] at hw
    exact hw.ne (mem_sphere_zero_iff_norm.1 (hEs hwE))
  refine ⟨p, inDiscAlgebra_iff.2 ⟨?_, ?_⟩, hpE, ?_⟩
  · intro w₀ hw₀
    obtain ⟨d, hd, h⟩ := hloc w₀ (hballE w₀ hw₀)
    have hopen : IsOpen (ball w₀ d ∩ ball (0 : ℂ) 1) := isOpen_ball.inter isOpen_ball
    have hQ : DifferentiableOn ℂ Q (ball w₀ d ∩ ball 0 1) :=
      Complex.differentiableOn_tsum_of_summable_norm (hgeo d)
        (fun n => (hqA n).differentiableOn.mono inter_subset_right) hopen
        fun n w hw => h w hw.1 (mem_ball_zero_iff.1 hw.2).le n
    have hQ' := (hQ.differentiableAt (hopen.mem_nhds ⟨mem_ball_self hd, hw₀⟩))
    have : DifferentiableAt ℂ (fun w => 1 - (1 + Q w)⁻¹) w₀ :=
      ((hQ'.const_add 1).inv (hden w₀ (mem_ball_zero_iff.1 hw₀).le (hballE w₀ hw₀))).const_sub 1
    refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw using hpo w (hballE w hw)
  · intro w₀ hw₀
    rw [mem_closedBall_zero_iff] at hw₀
    by_cases hwE : w₀ ∈ E
    · rw [ContinuousWithinAt, hpE w₀ hwE, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε)
      have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
      have hc : ContinuousWithinAt (fun w => (∑ n ∈ Finset.range N, q n w).re) (closedBall 0 1)
          w₀ := by
        have : ContinuousOn (fun w => ∑ n ∈ Finset.range N, q n w) (closedBall 0 1) :=
          continuousOn_finsetSum _ fun n _ => (hqA n).continuousOn
        exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
          (this w₀ (mem_closedBall_zero_iff.2 hw₀))
      have hv : (N : ℝ) / 8 < (∑ n ∈ Finset.range N, q n w₀).re := by
        rw [Complex.re_sum]
        have : ∑ n ∈ Finset.range N, (1 / 4 : ℝ) ≤ ∑ n ∈ Finset.range N, (q n w₀).re :=
          Finset.sum_le_sum fun n _ => hqE n w₀ hwE
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
        linarith
      filter_upwards [hc.eventually_const_lt hv, self_mem_nhdsWithin] with w hw hw1
      rw [mem_closedBall_zero_iff] at hw1
      by_cases hwE' : w ∈ E
      · rw [hpE w hwE', dist_self]; exact hε
      · rw [hpo w hwE', dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_inv]
        have h1 := hre w hw1 hwE' N
        have h2 : (N : ℝ) / 8 < ‖1 + Q w‖ := by
          refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
          simp only [Complex.add_re, Complex.one_re]; linarith
        rw [div_lt_iff₀ hε] at hN
        exact inv_lt_of_inv_lt₀ hε (lt_of_le_of_lt (by
          rw [inv_le_iff_one_le_mul₀ hε]; linarith) h2)
    · obtain ⟨d, hd, h⟩ := hloc w₀ hwE
      have hQ : ContinuousOn Q (ball w₀ d ∩ closedBall 0 1) :=
        continuousOn_tsum (fun n => (hqA n).continuousOn.mono inter_subset_right) (hgeo d)
          fun n w hw => h w hw.1 (mem_closedBall_zero_iff.1 hw.2) n
      have hQ' : ContinuousWithinAt Q (closedBall 0 1) w₀ :=
        (hQ w₀ ⟨mem_ball_self hd, mem_closedBall_zero_iff.2 hw₀⟩).mono_of_mem_nhdsWithin
          (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hd)) self_mem_nhdsWithin)
      have : ContinuousWithinAt (fun w => 1 - (1 + Q w)⁻¹) (closedBall 0 1) w₀ :=
        continuousWithinAt_const.sub ((continuousWithinAt_const.add hQ').inv₀ (hden w₀ hw₀ hwE))
      refine this.congr_of_eventuallyEq ?_ (hpo w₀ hwE)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hE.isClosed.isOpen_compl.mem_nhds hwE)] with w hw
        using hpo w hw
  · intro w hw hwE
    have h1 := hre0 w hw hwE
    have h2 := hden w hw hwE
    have : p w = Q w / (1 + Q w) := by rw [hpo w hwE]; field_simp; ring
    rw [this, norm_div, div_lt_one (norm_pos_iff.2 h2)]
    rw [← Real.sqrt_sq (norm_nonneg (Q w)), ← Real.sqrt_sq (norm_nonneg (1 + Q w))]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    nlinarith

end DiscAlgebraHomeomorphisms
