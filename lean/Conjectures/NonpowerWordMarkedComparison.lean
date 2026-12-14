import Conjectures.NonpowerWordCutoff

/-! Comparison with a uniform permutation. The ranked-limit hypothesis
is exactly the uniform stick integral of the published Féray package.
No total-variation bound on the full permutation is assumed. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

def wordRanks (w : Fin n → Bool) (F : (ℕ → ℝ) → ℝ) (N : ℕ) : ℝ :=
  uniformMean fun g : Bool → Perm (Fin (N+1)) => F (rankedCycles N (prefixPerm w g n))

def uniformRanks (F : (ℕ → ℝ) → ℝ) (N : ℕ) : ℝ :=
  uniformMean fun W : Perm (Fin (N+1)) => F (rankedCycles N W)

def RankedLimit (w : Fin n → Bool) : Prop :=
  ∀ F : BoundedContinuousFunction (ℕ → ℝ) ℝ, Tendsto (wordRanks w F) atTop
    (𝓝 (∫ u, F (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform))))

theorem uniform_ranks_grid (F : BoundedContinuousFunction (ℕ → ℝ) ℝ) (N : ℕ) :
    uniformRanks F N = gridRankedTest F N := by
  rw [← uniformRankedTest_eq_grid]
  unfold uniformRanks uniformMean uniformRankedTest
  rw [Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem ranked_comparison {w : Fin n → Bool} (hw : RankedLimit w) {F : (ℕ → ℝ) → ℝ}
    (hF : Continuous F) :
    Tendsto (fun N => wordRanks w F N - uniformRanks F N) atTop (𝓝 0) := by
  obtain ⟨G,hG⟩ := cube_extension hF
  have hg (N : ℕ) (W : Perm (Fin (N+1))) : G (rankedCycles N W) = F (rankedCycles N W) :=
    hG _ (by rw [← blockRanks_eq_rankedCycles]; exact blockRanks_bounds _)
  have ht := (hw G).sub (tendsto_gridRankedTest G)
  rw [sub_self] at ht
  refine ht.congr (fun N => ?_)
  rw [← uniform_ranks_grid]
  simp only [wordRanks,uniformRanks,hg]

def wordMark (w : Fin n → Bool) (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  uniformMean fun g : Bool → Perm (Fin (N+1)) => f (localMass (prefixPerm w g n) 0)

def uniformMark (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  uniformMean fun W : Perm (Fin (N+1)) => f (localMass W 0)

/-- Continuous marked tests constant near the origin only require a finite
number of coordinates of the ranked list. -/
theorem marked_comparison {w : Fin n → Bool} (hw : RankedLimit w) {f : ℝ → ℝ}
    (hc : Continuous f) {a : ℝ} (ha : 0 < a) (hf : ∀ x ≤ a, f x = f 0) :
    Tendsto (fun N => wordMark w f N - uniformMark f N) atTop (𝓝 0) := by
  let h (x : ℝ) := f x - f 0
  obtain ⟨m,hm⟩ := cutoff_mark (f := h) ha fun x hx => sub_eq_zero.mpr (hf x hx)
  have ht := ranked_comparison hw (continuous_headMass m (f := h) (hc.sub continuous_const))
  refine ht.congr (fun N => ?_)
  simp only [wordRanks,uniformRanks,← hm N,mean_mark_word,mean_mark_uniform]
  simp only [wordMark,uniformMark,h,mean_sub,mean_const,sub_sub_sub_cancel_right]

end
end FerayNonpower
