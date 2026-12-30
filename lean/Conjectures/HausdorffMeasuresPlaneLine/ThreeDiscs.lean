import Conjectures.HausdorffMeasuresPlaneLine.GoodDiscs
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three discs

Three discs of diameter `d` whose centres form an equilateral triangle of side `d / 2` would
correspond to three intervals of the same length with equal overlaps. This is impossible.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

/-- Overlaps of discs of the same radius only depend on the distance of the centres. -/
theorem ar_overlap {x y x' y' : ℂ} (h : dist x y = dist x' y') (hxy : x ≠ y) (r : ℝ) :
    ar (Metric.closedBall x r ∩ Metric.closedBall y r) =
      ar (Metric.closedBall x' r ∩ Metric.closedBall y' r) := by
  have hne : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  set u : ℂ := (y' - x') / (y - x)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, dist_comm y' x', dist_comm y x, h, div_self]
    rw [← h]; exact dist_ne_zero.2 hxy
  have huy : u * (y - x) = y' - x' := div_mul_cancel₀ _ hne
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  have he : ∀ z, e z = u * z := fun z => rfl
  have hmp : MeasurePreserving (fun z => e (z - x) + x') (volume : Measure ℂ) volume :=
    (measurePreserving_add_right volume x').comp
      (e.measurePreserving.comp (measurePreserving_sub_right volume x))
  have h1 : (fun z => e (z - x) + x') ⁻¹' (Metric.closedBall x' r ∩ Metric.closedBall y' r) =
      Metric.closedBall x r ∩ Metric.closedBall y r := by
    ext z
    have e1 : e (z - x) + x' - x' = u * (z - x) := by rw [he]; ring
    have e2 : e (z - x) + x' - y' = u * (z - y) := by
      rw [he]; linear_combination huy
    simp only [mem_preimage, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, e1, e2, norm_mul,
      hu, one_mul]
  rw [ar, ar, Measure.real, Measure.real, ← h1, hmp.measure_preimage
    (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall).measurableSet.nullMeasurableSet]

theorem ar_disc_le {A : Set ℂ} {x : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall x r ⊆ A)
    (hA : volume A ≠ ∞) : Real.pi * r ^ 2 ≤ ar A := by
  have h1 := ar_disc x (by positivity : 0 ≤ 2 * r)
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h1
  refine le_trans (le_of_eq ?_) (ar_mono h hA)
  rw [h1]; ring

/-- Bounds for the overlap of two discs of diameter `d` with centres at distance `d / 2`. -/
theorem overlap_bounds {x y : ℂ} {d : ℝ} (hd : 0 < d) (h : dist x y = d / 2) :
    Real.pi / 16 * d ^ 2 ≤ ar (Metric.closedBall x (d / 2) ∩ Metric.closedBall y (d / 2)) ∧
      ar (Metric.closedBall x (d / 2) ∩ Metric.closedBall y (d / 2)) ≤
        Real.pi / 4 * d ^ 2 - Real.pi / 25 * d ^ 2 := by
  have hf : volume (Metric.closedBall x (d / 2)) ≠ ∞ := measure_closedBall_lt_top.ne
  have hn : ‖x - y‖ = d / 2 := by rw [← dist_eq_norm]; exact h
  constructor
  · have h1 : Metric.closedBall (x - (1 / 2 : ℝ) • (x - y)) (d / 4) ⊆
        Metric.closedBall x (d / 2) ∩ Metric.closedBall y (d / 2) := by
      refine subset_inter (Metric.closedBall_subset_closedBall' ?_)
        (Metric.closedBall_subset_closedBall' ?_)
      · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn, Real.norm_of_nonneg
          (by norm_num)]; linarith
      · rw [dist_eq_norm, show x - (1 / 2 : ℝ) • (x - y) - y = (1 / 2 : ℝ) • (x - y) by module,
          norm_smul, hn, Real.norm_of_nonneg (by norm_num)]; linarith
    refine le_trans (le_of_eq (by ring)) (ar_disc_le (by positivity) h1
      (ne_top_of_le_ne_top hf (measure_mono inter_subset_left)))
  · have h1 : Metric.closedBall (x + (3 / 5 : ℝ) • (x - y)) (d / 5) ⊆
        Metric.closedBall x (d / 2) \ Metric.closedBall y (d / 2) := by
      refine subset_sdiff.2 ⟨Metric.closedBall_subset_closedBall' ?_,
        Metric.closedBall_disjoint_closedBall ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn, Real.norm_of_nonneg
          (by norm_num)]; linarith
      · rw [dist_eq_norm, show x + (3 / 5 : ℝ) • (x - y) - y = (8 / 5 : ℝ) • (x - y) by module,
          norm_smul, hn, Real.norm_of_nonneg (by norm_num)]; linarith
    have h2 := ar_disc_le (by positivity) h1
      (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))
    have h3 : ar (Metric.closedBall x (d / 2) ∩ Metric.closedBall y (d / 2)) +
        ar (Metric.closedBall x (d / 2) \ Metric.closedBall y (d / 2)) =
          ar (Metric.closedBall x (d / 2)) :=
      measureReal_inter_add_sdiff Metric.isClosed_closedBall.measurableSet hf
    rw [ar_disc x hd.le] at h3
    have h4 : Real.pi * (d / 5) ^ 2 = Real.pi / 25 * d ^ 2 := by ring
    linarith

/-- The three intervals are impossible, when they are ordered by their left end points. -/
theorem intervals_ordered {D κ e a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (hD : 0 < D) (hκ : 4 * e < κ)
    (he : 0 < e) (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃)
    (l2 : (1 - e) * D ≤ b₂ - a₂) (l3 : (1 - e) * D ≤ b₃ - a₃)
    (i12 : min b₁ b₂ - max a₁ a₂ ≤ (1 - κ + e) * D) (i23 : min b₂ b₃ - max a₂ a₃ ≤ (1 - κ + e) * D)
    (i13 : min b₁ b₃ - max a₁ a₃ ≤ (1 - κ + e) * D)
    (j13 : (1 - κ - e) * D ≤ min b₁ b₃ - max a₁ a₃) : False := by
  rw [max_eq_right h12] at i12
  rw [max_eq_right h23] at i23
  rw [max_eq_right (h12.trans h23)] at i13 j13
  have h1 : 0 < (κ - 4 * e) * D := mul_pos (sub_pos.2 hκ) hD
  have h2 : 0 < e * D := mul_pos he hD
  rcases le_total b₁ b₂ with h | h
  · rcases le_total b₂ b₃ with h' | h'
    · rw [min_eq_left h] at i12
      rw [min_eq_left h'] at i23
      rw [min_eq_left (h.trans h')] at i13 j13
      nlinarith
    · rw [min_eq_right h'] at i23
      nlinarith
  · rw [min_eq_right h] at i12
    nlinarith

/-- Three intervals of about the same length cannot have three equal overlaps. -/
theorem intervals_impossible {D κ e : ℝ} (hD : 0 < D) (hκ : 4 * e < κ) (he : 0 < e)
    {a b : Fin 3 → ℝ} (l : ∀ j, (1 - e) * D ≤ b j - a j)
    (i : ∀ j k, j ≠ k → min (b j) (b k) - max (a j) (a k) ≤ (1 - κ + e) * D ∧
      (1 - κ - e) * D ≤ min (b j) (b k) - max (a j) (a k)) : False := by
  have key : ∀ j k m : Fin 3, j ≠ k → k ≠ m → j ≠ m → a j ≤ a k → a k ≤ a m → False :=
    fun j k m h1 h2 h3 h4 h5 => intervals_ordered hD hκ he h4 h5 (l k) (l m) (i j k h1).1
      (i k m h2).1 (i j m h3).1 (i j m h3).2
  rcases le_total (a 0) (a 1) with h | h <;> rcases le_total (a 1) (a 2) with h' | h' <;>
    rcases le_total (a 0) (a 2) with h'' | h''
  · exact key 0 1 2 (by decide) (by decide) (by decide) h h'
  · exact key 0 1 2 (by decide) (by decide) (by decide) h h'
  · exact key 0 2 1 (by decide) (by decide) (by decide) h'' h'
  · exact key 2 0 1 (by decide) (by decide) (by decide) h'' h
  · exact key 1 0 2 (by decide) (by decide) (by decide) h h''
  · exact key 1 2 0 (by decide) (by decide) (by decide) h' h''
  · exact key 2 1 0 (by decide) (by decide) (by decide) h' h
  · exact key 2 1 0 (by decide) (by decide) (by decide) h' h

/-- Discs that meet a small set in a large area have few centres. -/
theorem volume_bad_centres {N : Set ℂ} (hN : MeasurableSet N) {d s : ℝ} (hd : 0 < d) (hs : 0 < s) :
    volume {x : ℂ | ENNReal.ofReal (s * d ^ 2) ≤ volume (Metric.closedBall x (d / 2) ∩ N)} ≤
      ENNReal.ofReal (1 / s) * volume N := by
  have hM : MeasurableSet {p : ℂ × ℂ | dist p.1 p.2 ≤ d / 2 ∧ p.2 ∈ N} :=
    (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const).inter
      (measurable_snd hN)
  have h1 : ∀ x, volume (Metric.closedBall x (d / 2) ∩ N) =
      volume (Prod.mk x ⁻¹' {p : ℂ × ℂ | dist p.1 p.2 ≤ d / 2 ∧ p.2 ∈ N}) := fun x => by
    congr 1; ext y
    simp only [mem_inter_iff, Metric.mem_closedBall, mem_preimage, mem_ofPred_eq, dist_comm y x]
  have h2 : ∫⁻ x, volume (Metric.closedBall x (d / 2) ∩ N) =
      ENNReal.ofReal (Real.pi / 4 * d ^ 2) * volume N := by
    simp only [h1]
    rw [← Measure.prod_apply hM, Measure.prod_apply_symm hM]
    have h3 : ∀ y, volume ((fun x => (x, y)) ⁻¹' {p : ℂ × ℂ | dist p.1 p.2 ≤ d / 2 ∧ p.2 ∈ N}) =
        N.indicator (fun _ => ENNReal.ofReal (Real.pi / 4 * d ^ 2)) y := by
      intro y
      by_cases hy : y ∈ N
      · rw [indicator_of_mem hy, ← volume_disc y hd.le]
        congr 1; ext x
        simp [hy]
      · rw [indicator_of_notMem hy]
        simp [hy]
    simp only [h3]
    rw [lintegral_indicator hN, setLIntegral_const]
  have hm : Measurable fun x => volume (Metric.closedBall x (d / 2) ∩ N) := by
    simp only [h1]; exact measurable_measure_prodMk_left hM
  have h4 := mul_meas_ge_le_lintegral hm (ENNReal.ofReal (s * d ^ 2)) (μ := volume)
  rw [h2] at h4
  have h5 : ENNReal.ofReal (Real.pi / 4 * d ^ 2) ≤
      ENNReal.ofReal (s * d ^ 2) * ENNReal.ofReal (1 / s) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show s * d ^ 2 * (1 / s) = d ^ 2 by field_simp]
    nlinarith [Real.pi_lt_four, sq_nonneg d]
  have h6 : ENNReal.ofReal (s * d ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (ENNReal.mul_le_mul_iff_right h6 ENNReal.ofReal_ne_top).1 (h4.trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_left h5 _

end HausdorffMeasuresPlaneLine
