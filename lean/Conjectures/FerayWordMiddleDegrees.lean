import Conjectures.FerayWordLargeDegrees

/-! Only the intermediate dimensions without a pair-fixed vector need
external estimates. Both signs and the original ordered word are retained. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- Neither orientation contains a vector fixed by the pointwise
stabilizer of two distinct letters. -/
def noPairVectors (i : IrredChar (S n)) : Prop :=
  ∀ x y : Fin n, x ≠ y → ∀ b : Bool,
    Representation.invariants (pairRestriction (twistRep b i.rep) false x y).ρ = ⊥

theorem noPairVectors_iff (hn : 6 ≤ n) (i : IrredChar (S n)) :
    noPairVectors i ↔ higherMode i := by
  constructor
  · let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    have h : x ≠ y := by simp [x,y]
    intro hi
    exact (higherMode_iff_pair_invariants hn i h).mpr (hi x y h)
  · exact fun hi _ _ h => (higherMode_iff_pair_invariants hn i h).mp hi

def middleModes (n : ℕ) : Finset (IrredChar (S n)) :=
  Finset.univ.filter (fun i => noPairVectors i ∧ (Module.finrank ℂ i.rep : ℝ) < largeCutoff n)

def middleWeight (n : ℕ) : ℝ :=
  ∑ i ∈ middleModes n, (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ)

def middleSixth (n : ℕ) : Prop :=
  ∀ i ∈ middleModes n, ∀ c ∈ typical n,
    ‖i.val (c^2)‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) ∧
    ‖i.val c‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ)

/-- No growth or dimension-sum assumption above the cutoff. -/
theorem residualNorm_by_middle_moments (hn : 6 ≤ n) :
    residualNorm n ≤ (13 + 16 * 20^4) / (n : ℝ)^2 +
      ∑ i ∈ middleModes n, ‖characterMoment typicalResidual i‖ := by
  let s := Finset.univ.filter (fun i : IrredChar (S n) => higherMode i)
  let p := fun i : IrredChar (S n) => (Module.finrank ℂ i.rep : ℝ) < largeCutoff n
  have hm : s.filter p = middleModes n := by
    ext i
    simp only [s, p, middleModes, Finset.mem_filter, Finset.mem_univ, true_and,
      noPairVectors_iff hn]
  have hl : (∑ i ∈ s.filter (fun i => ¬ p i), ‖characterMoment typicalResidual i‖) ≤
      1 / (n : ℝ)^2 := by
    apply large_moment_sum (by omega)
    · exact fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    · exact fun _ h => le_of_not_gt (Finset.mem_filter.mp h).2
  have he : 4 / (n : ℝ)^3 ≤ 4 / (n : ℝ)^2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hn' (by decide))
  have ht := typical_norm_by_higher_sum hn
  rw [← Finset.sum_filter_add_sum_filter_not s p, hm] at ht
  exact (residualNorm_split (by omega)).trans
    ((add_le_add (ht.trans (add_le_add le_rfl (add_le_add le_rfl hl))) he).trans_eq (by ring))

theorem residualNorm_by_middle_weight (hn : 6 ≤ n) (h : middleSixth n) :
    residualNorm n ≤ (13 + 16 * 20^4) / (n : ℝ)^2 + middleWeight n := by
  apply (residualNorm_by_middle_moments hn).trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i hi
  have hh := (noPairVectors_iff hn i).mp (Finset.mem_filter.mp hi).2.1
  exact higher_moment_le_of_sixth (by omega) hh (h i hi)


open MeasureTheory
open scoped Topology

def MiddleDimensionEstimate (B : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, middleWeight n ≤ B / (n : ℝ)^2

variable {B : ℝ}

theorem sharp_rate_of_middle_estimates (hg : ∀ᶠ n : ℕ in atTop, middleSixth n)
    (hz : MiddleDimensionEstimate B) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 := by
  apply sharp_rate_of_residual (13 + 16 * 20^4 + max 0 B) (by positivity)
  filter_upwards [hg, hz, eventually_ge_atTop 6] with n h₁ h₂ hn
  rw [add_div]
  exact (residualNorm_by_middle_weight hn h₁).trans (add_le_add le_rfl
    (h₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))))

theorem wordTV_of_middle_estimates (hg : ∀ᶠ n : ℕ in atTop, middleSixth n)
    (hz : MiddleDimensionEstimate B) : Tendsto wordTV atTop (𝓝 0) :=
  wordTV_of_sharp_estimate (sharp_rate_of_middle_estimates hg hz)

theorem marked_cycle_of_middle_estimates (hg : ∀ᶠ n : ℕ in atTop, middleSixth n)
    (hz : MiddleDimensionEstimate B) (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) :=
  marked_cycle_uniform_of_wordTV (wordTV_of_middle_estimates hg hz) x

theorem ranked_cycles_of_middle_estimates (hg : ∀ᶠ n : ℕ in atTop, middleSixth n)
    (hz : MiddleDimensionEstimate B) (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_wordTV (wordTV_of_middle_estimates hg hz) f


end
end FerayConjugatePowerWord.Mixture
