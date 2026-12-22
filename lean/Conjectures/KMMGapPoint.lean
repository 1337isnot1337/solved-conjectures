import Conjectures.KMMUnboundedDefs
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A point in the spectral gap

Two nonempty closed sets of real numbers at distance `d` have a point at
distance at least `d/2` from both.
-/

namespace KMM

open Set

variable {S₀ S₁ : Set ℝ} {d : ℝ}

theorem gap_point_of_lt (h₀ : IsClosed S₀) (h₁ : IsClosed S₁)
    (gap : ∀ s ∈ S₀, ∀ t ∈ S₁, d ≤ |s-t|) {a b : ℝ} (ha : a ∈ S₀) (hb : b ∈ S₁) (hab : a ≤ b) :
    ∃ m, (∀ s ∈ S₀, d/2 ≤ |s-m|) ∧ ∀ s ∈ S₁, d/2 ≤ |s-m| := by
  -- the last point of the first set, then the next point of the second
  obtain ⟨u, ⟨hu, hu'⟩, hmax⟩ := (isCompact_Icc.inter_left h₀).exists_isGreatest
    ⟨a, ha, left_mem_Icc.mpr hab⟩
  obtain ⟨v, ⟨hv, hv'⟩, hmin⟩ := (isCompact_Icc.inter_left h₁).exists_isLeast
    ⟨b, hb, right_mem_Icc.mpr hu'.2⟩
  have huv := gap u hu v hv
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv'.1)] at huv
  refine ⟨(u+v)/2, fun s hs => ?_, fun s hs => ?_⟩
  · by_cases h1 : s ≤ u
    · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · have h2 : b < s := by
        by_contra h3
        exact h1 (hmax ⟨hs, by linarith [hu'.1], not_lt.mp h3⟩)
      exact le_trans (by linarith [hv'.2]) (le_abs_self _)
  · by_cases h1 : v ≤ s
    · exact le_trans (by linarith) (le_abs_self _)
    · have h2 : s < u := by
        by_contra h3
        exact h1 (hmin ⟨hs, not_lt.mp h3, by linarith [hv'.2]⟩)
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

theorem gap_point (h₀ : IsClosed S₀) (h₁ : IsClosed S₁) (gap : ∀ s ∈ S₀, ∀ t ∈ S₁, d ≤ |s-t|)
    (n₀ : S₀.Nonempty) (n₁ : S₁.Nonempty) : ∃ m, ∀ s ∈ S₀ ∪ S₁, d/2 ≤ |s-m| := by
  obtain ⟨a, ha⟩ := n₀
  obtain ⟨b, hb⟩ := n₁
  rcases le_total a b with h | h
  · obtain ⟨m, h1, h2⟩ := gap_point_of_lt h₀ h₁ gap ha hb h
    exact ⟨m, fun s hs => hs.elim (h1 s) (h2 s)⟩
  · obtain ⟨m, h1, h2⟩ := gap_point_of_lt h₁ h₀
      (fun s hs t ht => by rw [abs_sub_comm]; exact gap t ht s hs) hb ha h
    exact ⟨m, fun s hs => hs.elim (h2 s) (h1 s)⟩

/-- The closed neighborhood of radius `r`. -/
def nbhd (S : Set ℝ) (r : ℝ) : Set ℝ := {z | ∃ s ∈ S, |s-z| ≤ r}

theorem nbhd_closed {S : Set ℝ} (hS : IsClosed S) {r : ℝ} (hr : 0 ≤ r) : IsClosed (nbhd S r) := by
  have : nbhd S r = Metric.cthickening r S := by
    rw [hS.cthickening_eq_biUnion_closedBall hr]
    ext z
    simp only [nbhd, mem_ofPred_eq, mem_iUnion, Metric.mem_closedBall, Real.dist_eq, exists_prop,
      abs_sub_comm z]
  rw [this]
  exact Metric.isClosed_cthickening

theorem nbhd_disjoint {l : ℝ} (gap : ∀ s ∈ S₀, ∀ t ∈ S₁, d ≤ |s-t|) (hl : l < d) :
    Disjoint (nbhd S₀ (l/2)) (nbhd S₁ (l/2)) := by
  rw [disjoint_left]
  rintro z ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
  have h3 := gap s hs t ht
  have h4 : |s-t| ≤ |s-z|+|t-z| := by
    rw [abs_sub_comm t]; exact abs_sub_le _ _ _
  linarith

/-- A point outside a closed set has a uniform distance from it. -/
theorem far_of_not_mem {U : Set ℝ} (hU : IsClosed U) {z : ℝ} (hz : z ∉ U) :
    ∃ c > 0, ∀ s ∈ U, c ≤ |s-z| := by
  obtain ⟨c, hc, h⟩ := Metric.isOpen_iff.mp hU.isOpen_compl z hz
  exact ⟨c, hc, fun s hs => not_lt.mp fun k => h (by rwa [Metric.mem_ball, Real.dist_eq]) hs⟩

end KMM
