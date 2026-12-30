import Conjectures.HausdorffMeasuresPlaneLine.Blocks
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Packings by discs

A set of centres contains the centres of finitely many disjoint discs that carry a quarter of its
area, and most small discs lie in one dyadic square.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

theorem volume_disc (x : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    volume (Metric.closedBall x (d / 2)) = ENNReal.ofReal (Real.pi / 4 * d ^ 2) := by
  rw [Complex.volume_closedBall, ← NNReal.coe_real_pi, show ((NNReal.pi : NNReal) : ℝ) / 4 * d ^ 2 =
    (d / 2) ^ 2 * NNReal.pi by ring, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]

theorem ar_disc (x : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    ar (Metric.closedBall x (d / 2)) = Real.pi / 4 * d ^ 2 := by
  rw [ar, Measure.real, volume_disc x hd, ENNReal.toReal_ofReal (by positivity)]

/-- A maximal packing by discs with centres in a given set. -/
theorem exists_packing {C : Set ℂ} {d : ℝ} (hd : 0 < d)
    (hC : ∀ x ∈ C, Metric.closedBall x (d / 2) ⊆ unitSq) :
    ∃ J : Finset ℂ, (∀ x ∈ J, x ∈ C) ∧
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (Metric.closedBall x (d / 2))
        (Metric.closedBall y (d / 2))) ∧
      volume C ≤ ENNReal.ofReal (4 * (J.card * (Real.pi / 4 * d ^ 2))) := by
  classical
  have hpi := Real.pi_pos
  set a : ℝ := Real.pi / 4 * d ^ 2
  have ha : 0 < a := by positivity
  let P : ℕ → Prop := fun k => ∃ J : Finset ℂ, (∀ x ∈ J, x ∈ C) ∧
    (∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (Metric.closedBall x (d / 2))
        (Metric.closedBall y (d / 2))) ∧ J.card = k
  have hb : ∀ k, P k → k ≤ ⌊1 / a⌋₊ := by
    rintro k ⟨J, h1, h2, rfl⟩
    refine Nat.le_floor ?_
    rw [le_div_iff₀ ha, ← ar_biUnion h2 (fun x _ => Metric.isClosed_closedBall.measurableSet)
      (fun x _ => measure_closedBall_lt_top.ne) fun x _ => ar_disc x hd.le, ← ar_unitSq]
    exact ar_mono (iUnion₂_subset fun x hx => hC x (h1 x hx)) volume_unitSq_ne_top
  have h0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨J, h1, h2, h3⟩ : P (Nat.findGreatest P ⌊1 / a⌋₊) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨J, h1, h2, ?_⟩
  have hcov : C ⊆ ⋃ x ∈ J, Metric.closedBall x (2 * d / 2) := by
    intro x hx
    by_contra hc
    simp only [mem_iUnion, not_exists, exists_prop, not_and, Metric.mem_closedBall, not_le] at hc
    have hxd : ∀ y ∈ J, Disjoint (Metric.closedBall x (d / 2)) (Metric.closedBall y (d / 2)) :=
      fun y hy => Metric.closedBall_disjoint_closedBall (by have := hc y hy; linarith)
    have hxJ : x ∉ J := fun h => by
      have := hc x h
      rw [dist_self] at this
      linarith
    have h4 : P (J.card + 1) := by
      refine ⟨insert x J, fun y hy => ?_, fun y hy z hz hyz => ?_, Finset.card_insert_of_notMem hxJ⟩
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hx
        · exact h1 y hy
      · rcases Finset.mem_insert.1 hy with rfl | hy' <;> rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact absurd rfl hyz
        · exact hxd z hz'
        · exact (hxd y hy').symm
        · exact h2 y hy' z hz' hyz
    have := Nat.le_findGreatest (hb _ h4) h4
    omega
  calc volume C ≤ ∑ x ∈ J, volume (Metric.closedBall x (2 * d / 2)) :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ = J.card * ENNReal.ofReal (Real.pi / 4 * (2 * d) ^ 2) := by
        rw [Finset.sum_congr rfl fun x _ => volume_disc x (by positivity : (0 : ℝ) ≤ 2 * d),
          Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (4 * (J.card * a)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [a]; ring

theorem convex_cell (n : ℕ) (c : ℕ × ℕ) : Convex ℝ (cell n c) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hy
  have hb' : b = 1 - a := by linarith
  subst hb'
  have e1 : 2 ^ n * (a • x + (1 - a) • y).re = a * (2 ^ n * x.re) + (1 - a) * (2 ^ n * y.re) := by
    simp; ring
  have e2 : 2 ^ n * (a • x + (1 - a) • y).im = a * (2 ^ n * x.im) + (1 - a) * (2 ^ n * y.im) := by
    simp; ring
  have key : ∀ {p q u : ℝ}, u ≤ p → p < u + 1 → u ≤ q → q < u + 1 →
      u ≤ a * p + (1 - a) * q ∧ a * p + (1 - a) * q < u + 1 := by
    intro p q u hp hp' hq hq'
    refine ⟨by nlinarith, ?_⟩
    rcases ha.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith
  refine ⟨?_, ?_⟩
  · rw [e1]; exact key h1 h2 k1 k2
  · rw [e2]; exact key h3 h4 k3 k4

/-- For small `d` most discs of radius `d` lie in one dyadic square of order `n`. -/
theorem eventually_margin (n : ℕ) {η : ℝ≥0∞} (hη : 0 < η) : ∀ᶠ d in 𝓝[>] (0 : ℝ),
    volume {x ∈ unitSq | ¬ ∃ c ∈ cells n, Metric.closedBall x d ⊆ cell n c} < η := by
  let K : ℕ × ℕ → Set ℂ := fun c => (interior (cell n c))ᶜ
  have h1 : ∀ c, Tendsto (fun d => volume.restrict (cell n c) (Metric.cthickening d (K c)))
      (𝓝 0) (𝓝 0) := by
    intro c
    have hf : IsFiniteMeasure (volume.restrict (cell n c)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_cell_ne_top n c).lt_top⟩
    have h2 := tendsto_measure_cthickening_of_isClosed (μ := volume.restrict (cell n c))
      (s := K c) ⟨1, one_pos, measure_ne_top _ _⟩ isOpen_interior.isClosed_compl
    have h3 : volume.restrict (cell n c) (K c) = 0 := by
      rw [Measure.restrict_apply isOpen_interior.isClosed_compl.measurableSet]
      refine measure_mono_null (fun x hx => ?_) ((convex_cell n c).addHaar_frontier volume)
      exact ⟨subset_closure hx.2, hx.1⟩
    rwa [h3] at h2
  have h2 : Tendsto (fun d => ∑ c ∈ cells n, volume.restrict (cell n c)
      (Metric.cthickening d (K c))) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (cells n) fun c _ => h1 c
  filter_upwards [(h2.eventually (gt_mem_nhds hη)).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with d hd hd0
  refine lt_of_le_of_lt ?_ hd
  refine (measure_mono (t := ⋃ c ∈ cells n, Metric.cthickening d (K c) ∩ cell n c) ?_).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun c _ => ?_))
  · intro x hx
    refine mem_iUnion₂.2 ⟨cidx n x, cidx_mem_cells hx.1 n, ?_, mem_cell_cidx hx.1 n⟩
    by_contra hc
    refine hx.2 ⟨cidx n x, cidx_mem_cells hx.1 n, fun y hy => ?_⟩
    by_contra hyc
    refine hc (Metric.mem_cthickening_of_dist_le x y d _ (fun h => hyc (interior_subset h)) ?_)
    rwa [dist_comm]
  · rw [Measure.restrict_apply Metric.isClosed_cthickening.measurableSet]

end HausdorffMeasuresPlaneLine
