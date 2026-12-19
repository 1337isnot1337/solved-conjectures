import Conjectures.FerayWordResidualBound

/-! Two representation-theoretic hypotheses for all four posted
conclusions on Féray's word. Neither estimate is postulated as an axiom. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

open MeasureTheory
open scoped Topology

/-- Ordinary character growth restricted to the remaining modes. -/
def HigherCharacterGrowth (A : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ i : IrredChar (S n), higherMode i → ∀ g : S n,
    ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^
      ((Real.log (cycleCount g) + A) / Real.log n)

/-- The restricted Witten sum at exponent two thirds, counting both
members of every transposed pair when they are distinct. -/
def HigherDimensionEstimate (B : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, higherWeight n ≤ B / (n : ℝ)^2

variable {A B : ℝ}

theorem residual_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) :
    ∀ᶠ n : ℕ in atTop, residualNorm n ≤ (12 + 16 * 20^4 + max 0 B) / (n : ℝ)^2 := by
  filter_upwards [eventually_sixthBound A hg, hz, eventually_ge_atTop 6] with n h₁ h₂ hn
  exact residualNorm_bound_of_weight hn h₁ _
    (h₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- The quadratic-remainder conclusion of the posted sharp-rate statement. -/
theorem sharp_rate_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 :=
  sharp_rate_of_residual _ (by positivity) (residual_of_higher_estimates hg hz)

theorem wordTV_of_sharp_estimate
    (hs : ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2) : Tendsto wordTV atTop (𝓝 0) := by
  obtain ⟨C, N, _, _, h⟩ := hs
  have ht : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b+1)]
      with n hn using le_sub_iff_add_le.mpr hn
  have hq : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n hn h₁
    exact hn.trans (by nlinarith)
  have hu := ((tendsto_const_nhds (x := Real.exp (-1))).div_atTop ht).add
    ((tendsto_const_nhds (x := C)).div_atTop hq)
  rw [zero_add] at hu
  refine squeeze_zero' (Eventually.of_forall (fun n => by unfold wordTV; positivity)) ?_ hu
  filter_upwards [eventually_ge_atTop N] with n hn
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h n hn))

theorem wordTV_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) : Tendsto wordTV atTop (𝓝 0) :=
  wordTV_of_sharp_estimate (sharp_rate_of_higher_estimates hg hz)

theorem marked_cycle_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) :=
  marked_cycle_uniform_of_wordTV (wordTV_of_higher_estimates hg hz) x

theorem ranked_cycles_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_wordTV (wordTV_of_higher_estimates hg hz) f

end
end FerayConjugatePowerWord.Mixture
