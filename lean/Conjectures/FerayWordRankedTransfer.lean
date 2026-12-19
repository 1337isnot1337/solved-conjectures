import Conjectures.FerayWordMarkedLimit
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Ranked cycle lengths of Féray's word. The indexing, zero padding and
threshold definition of ranked stick lengths follow the posted statement. -/

namespace FerayConjugatePowerWord.Mixture

open Filter MeasureTheory
open scoped Classical Topology
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

def rankedCycles (n : ℕ) (π : S (n+1)) (k : ℕ) : ℝ := by
  classical
  let reps : Finset (Fin (n+1)) := Finset.univ.filter
    (fun i => ∀ j, π.SameCycle i j → i ≤ j)
  let lengths := (reps.toList.map (cycleLength π)).mergeSort (· ≥ ·)
  exact (lengths[k]?.getD 0 : ℝ) / (n+1)

def unitUniform : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc 0 1)

instance : MeasureTheory.IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform, Real.volume_Icc]⟩

def stickWeights (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  u k * ∏ i ∈ Finset.range k, (1 - u i)

def rankedSticks (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ ∃ I : Finset ℕ, I.card = k+1 ∧ ∀ i ∈ I, a ≤ stickWeights u i}

/-- A bounded observable of a permutation changes in expectation by at most
twice its bound times the total-variation distance of the word from uniform. -/
theorem word_test_le_tv {n : ℕ} (g : S n → ℝ) (C : ℝ) (hg : ∀ π, |g π| ≤ C) :
    |(∑ π, wordMass n π * g π) -
      ∑ π, 1 / (Fintype.card (S n) : ℝ) * g π| ≤ 2 * wordTV n * C := by
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold wordTV
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_mul]
  exact Finset.sum_le_sum fun π _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg π) (abs_nonneg _)

/-- The uniform permutation input to the ranked-cycle part of the word proof. -/
def uniformRankedTest (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) (n : ℕ) : ℝ :=
  ∑ π : S (n+1), 1 / (Fintype.card (S (n+1)) : ℝ) * f (rankedCycles n π)

/-- For the actual ranked cycles, the expectation error tends to zero with
total variation, independently of any claim about the limiting distribution. -/
theorem ranked_test_error_tendsto_zero (h : Tendsto wordTV atTop (𝓝 0))
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n => (∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π)) -
      uniformRankedTest f n) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n =>
    word_test_le_tv (n := n+1) (fun π => f (rankedCycles n π)) ‖f‖
      (fun π => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (rankedCycles n π))) ?_
  simpa [Function.comp_def] using ((h.comp (tendsto_add_atTop_nat 1)).const_mul 2).mul_const ‖f‖

/-- Transfer to the exact integral from the posted second conjecture.
The convergence under uniform permutations is explicit here. -/
theorem ranked_cycles_of_uniform_limit (h : Tendsto wordTV atTop (𝓝 0))
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ)
    (hu : Tendsto (uniformRankedTest f) atTop
      (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform))))) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) := by
  simpa only [sub_add_cancel, zero_add] using (ranked_test_error_tendsto_zero h f).add hu

end
end FerayConjugatePowerWord.Mixture
