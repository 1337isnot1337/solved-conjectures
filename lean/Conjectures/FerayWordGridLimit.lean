import Conjectures.FerayWordRankedSticks
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded continuous tests of the rounded stick process converge to the
exact integral appearing in the ranked-cycle statement. -/

namespace FerayConjugatePowerWord.Mixture

open Filter MeasureTheory
open scoped Classical Topology
noncomputable section

/-- Measurability of the integer draw, also for an empty remainder. -/
theorem measurable_cutSize {α : Type*} [MeasurableSpace α] {r : α → ℕ} {x : α → ℝ}
    (hr : Measurable r) (hx : Measurable x) : Measurable (fun a => cutSize (r a) (x a)) := by
  have hr' := (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp hr
  have hf : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.floor_mono.measurable
  exact (measurable_of_countable (fun p : ℕ × ℕ => min p.1 (p.2 + 1))).comp
    (hr.prodMk (hf.comp (hx.mul hr')))

theorem measurable_cyclePart (N k : ℕ) : Measurable (fun u => cyclePart N u k) := by
  have hr (i : ℕ) : Measurable (fun u => remainingLetters N u i) := by
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      exact (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
        (ih.prodMk (measurable_cutSize ih (measurable_pi_apply i)))
  exact measurable_cutSize (hr k) (measurable_pi_apply k)

/-- No pieces survive past the initial population, even outside the unit cube. -/
theorem cyclePart_zero {N k : ℕ} (h : N ≤ k) (u : ℕ → ℝ) : cyclePart N u k = 0 := by
  have hr := remainingLetters_le N u k
  have hz : remainingLetters N u k = 0 := by omega
  simp [cyclePart, hz, cutSize]

/-- All dependence on the infinite sequence factors through a finite vector of
integer lengths. This avoids measurability assumptions on an abstract sorting map. -/
theorem measurable_grid_test (n : ℕ) (f : (ℕ → ℝ) → ℝ) :
    Measurable (fun u => f (rankAt (gridWeights n u))) := by
  let data (u : ℕ → ℝ) : Fin (n+1) → ℕ := fun j => cyclePart (n+1) u j.val
  let pad (v : Fin (n+1) → ℕ) (i : ℕ) : ℝ :=
    if h : i < n+1 then (v ⟨i, h⟩ : ℝ) / (n+1) else 0
  have he (u : ℕ → ℝ) : gridWeights n u = pad (data u) := by
    funext i
    by_cases hi : i < n+1
    · unfold pad
      rw [dite_eq_left hi]
      rfl
    · unfold pad gridWeights
      rw [dite_eq_right hi, cyclePart_zero (le_of_not_gt hi), Nat.cast_zero, zero_div]
  have hd : Measurable data := Measurable.of_eval fun j => measurable_cyclePart _ _
  simp_rw [he]
  exact (measurable_of_countable fun v => f (rankAt (pad v))).comp hd

/-- The actual infinite product law is supported on sequences in the unit cube. -/
theorem unitUniform_support :
    ∀ᵐ u ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)), ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
  rw [Measure.infinitePi_map_eval]
  exact ae_restrict_mem measurableSet_Icc

def gridRankedTest (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) (n : ℕ) : ℝ :=
  ∫ u, f (rankAt (gridWeights n u)) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform))

/-- Passage from discrete cycles in the coupling to the ranked stick law of
the mission uses bounded convergence on the posted product probability space. -/
theorem tendsto_gridRankedTest (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (gridRankedTest f) atTop
      (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) := by
  apply tendsto_integral_of_dominated_convergence
    (F := fun n u => f (rankAt (gridWeights n u))) (fun _ => ‖f‖)
  · exact fun n => (measurable_grid_test n f).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
  · filter_upwards [unitUniform_support] with u hu
    exact (f.continuous.tendsto _).comp (tendsto_grid_ranks hu)

/-- For the second conjecture it suffices to match the finite uniform
permutation expectations to this particular discrete sampling rule. -/
theorem ranked_cycles_of_finite_coupling (h : Tendsto wordTV atTop (𝓝 0))
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ)
    (hgrid : ∀ n, uniformRankedTest f n = gridRankedTest f n) :
    Tendsto (fun n : ℕ => ∑ π : Equiv.Perm (Fin (n+1)), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) := by
  apply ranked_cycles_of_uniform_limit h f
  rw [funext hgrid]
  exact tendsto_gridRankedTest f

end
end FerayConjugatePowerWord.Mixture
