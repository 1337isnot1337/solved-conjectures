import Conjectures.NonpowerWordMatchedStep

/-! Féray’s two cycle limits for arbitrary fixed positive non-power words.
The stationary comparison and phase argument discharge every auxiliary
hypothesis of the two convergence statements. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def matchedValue (k : ℕ) (t : ℝ) (X Y : RankSpace) (v : ℝ) :=
  ∃ m x y : Parts, Matched m x y ∧ X = orderedParts (m+x) ∧
    Y = orderedParts (m+y) ∧ v = countCost k t x y

theorem split_comparison : SplitComparison := by
  intro δ hδ
  let t := min (δ / 4) 1
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  have ht' : t ≤ 1 := min_le_right _ _
  have hd : 4*t ≤ δ := by linarith [show t ≤ δ/4 from min_le_left _ _]
  refine ⟨t^4,by positivity,fun k => ⟨matchedValue k t,1 + 2 / cutoffSize k,?_,?_,?_⟩⟩
  · rintro _ _ _ ⟨m,x,y,hm,rfl,rfl,rfl⟩
    exact ⟨hm.left_mass,hm.symm.left_mass,(hm.cost_range ht ht' k).1⟩
  · intro F G h
    apply finite_bound
    intro x y hx hy h1 h2
    have hm : Matched 0 x y := ⟨by simp [NonnegativeParts],hx,hy,by simp [h1],h1.trans h2.symm⟩
    exact (h _ _ _ ⟨0,x,y,hm,by rw [zero_add],by rw [zero_add],rfl⟩).trans
      (hm.cost_range ht ht' k).2
  intro F G h
  have hh : Controls k t F G := fun m x y hm => h _ _ _ ⟨m,x,y,hm,rfl,rfl,rfl⟩
  rintro _ _ _ ⟨m,x,y,hm,rfl,rfl,rfl⟩
  exact hh.lazy_bound hm ht ht' hd

theorem stationary_unique : StationaryUnique :=
  stationary_unique_of_comparison split_comparison

theorem all_periods_unique {r : ℕ} (hr : 0 < r) : UniquePowerLaw r :=
  uniform_power_unique (uniqueness_of_stationary stationary_unique) hr

variable {n : ℕ} [NeZero n] {w : Fin n → Bool}

/-- Both general conclusions. The only word hypothesis excludes a proper
power. There is no restriction on the two letter counts. -/
theorem nonpower_cycle_limits (hw : NonPower w) :
    RankedLimit w ∧ ∀ t : ℝ, Tendsto (wordMark w (atMost t)) atTop (𝓝 (min 1 (max 0 t))) :=
  cycle_limits_of_stationary_unique hw stationary_unique

theorem nonpower_ranked_limit (hw : NonPower w) : RankedLimit w :=
  (nonpower_cycle_limits hw).1

theorem nonpower_marked_limit (hw : NonPower w) (t : ℝ) :
    Tendsto (wordMark w (atMost t)) atTop (𝓝 (min 1 (max 0 t))) :=
  (nonpower_cycle_limits hw).2 t


end
end FerayNonpower
