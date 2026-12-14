import Conjectures.FerayWordSupportSixth

/-! Unconditional forms of the four posted conclusions for the Féray
conjugate-power word. The dimension and character estimates used below
are internal theorems. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem middle_sixth_eventually : ∀ᶠ n : ℕ in atTop, middleSixth n := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_middle_polynomial 4 (by norm_num) 1,
    eventually_middle_polynomial (4 * 8^6) (by positivity) 25] with n hn h₁ h₂
  intro i hi c hc
  have he : (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n := by
    simpa [typical, exceptional] using hc
  have hs : (cycleCount (c^2) : ℝ) ≤ 2 * cycleCount c := by
    exact_mod_cast cycleCount_square_le c
  have hr : 0 < supportSize i := by
    have h := middle_supportSize_ge hn hi
    omega
  have h₀ : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hn' : 4 * supportSize i ≤ n := by
    have h := h₁ i hi
    rw [pow_one] at h
    exact_mod_cast (show 4 * (supportSize i : ℝ) ≤ n by linarith)
  have h (g : S n) (hg : (cycleCount g : ℝ) ≤ 8 * Real.logb 2 n) :
      ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) := by
    apply support_character_sixth i g hn' hr
    have ht : (supportSize i : ℝ) + cycleCount g + 1 ≤
        (supportSize i : ℝ) + 8 * Real.logb 2 n + 1 := by linarith
    have hp := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 25)
      (show (0:ℝ) ≤ 4 * 8^6 by positivity)).trans (h₂ i hi)
    exact_mod_cast hp
  exact ⟨h _ (by linarith), h _ (by linarith)⟩

open MeasureTheory
open scoped Topology

theorem sharp_rate :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 :=
  sharp_rate_of_middle_estimates middle_sixth_eventually middle_dimension_estimate

theorem total_variation_mixing : Tendsto wordTV atTop (𝓝 0) :=
  wordTV_of_middle_estimates middle_sixth_eventually middle_dimension_estimate

theorem marked_cycle_uniform (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) :=
  marked_cycle_of_middle_estimates middle_sixth_eventually middle_dimension_estimate x

theorem ranked_cycles_poisson_dirichlet (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_middle_estimates middle_sixth_eventually middle_dimension_estimate f


end
end FerayConjugatePowerWord.Mixture
