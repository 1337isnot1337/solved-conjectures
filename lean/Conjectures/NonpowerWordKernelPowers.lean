import Conjectures.NonpowerWordKernelApproximation

/-! Pass from independent switches to powers of the limiting operator.
The error threshold may depend on the test and the fixed number of
switches. It is independent of the permutation and of the input word. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

theorem uniform_stack (r : ℕ) (F : RankTest) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ W : Perm (Fin (N+1)),
      |(oneCut^[r] (fun P => F (rankedCycles N P))) W -
        (splitMerge^[r] F) (rankedCycles N W)| ≤ ε := by
  induction r generalizing ε with
  | zero =>
    exact Eventually.of_forall fun _ _ => by
      rw [Function.iterate_zero_apply,Function.iterate_zero_apply,sub_self,abs_zero]
      exact he.le
  | succ r ih =>
    filter_upwards [ih (half_pos he),uniform_oneCut (splitMerge^[r] F) (half_pos he)]
      with N hN hK
    intro W
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have h1 := iterated_diff hN 1 W
    rw [Function.iterate_one] at h1
    exact (abs_sub_le _ _ _).trans ((add_le_add h1 (hK W)).trans_eq (add_halves ε))

variable {n : ℕ} [NeZero n] {w : Fin n → Bool} {φ : ℕ → ℕ} {μ : Measure (ℕ → ℝ)}

def InvariantPower (μ : Measure (ℕ → ℝ)) (r : ℕ) : Prop :=
  ∀ F : RankTest, (∫ x, (splitMerge^[r] F) x ∂μ) = ∫ x, F x ∂μ

theorem switches_error (w : Fin n → Bool) (b : Bool) (F : RankTest) :
    Tendsto (fun N => switchedRanks w b F N -
      wordRanks w (splitMerge^[occurrences w b n] F) N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [uniform_stack (occurrences w b n) F (half_pos he)] with N hN
  rw [Real.dist_eq,sub_zero]
  exact (mean_diff (fun g => hN (prefixPerm w g n))).trans_lt (half_lt_self he)

theorem power_of_switched (hφ : Tendsto φ atTop atTop) (hl : RankLaw w φ μ)
    {b : Bool} (hs : SwitchedRankLaw w b φ μ) : InvariantPower μ (occurrences w b n) := by
  intro F
  have ht := ((switches_error w b F).comp hφ).add (hl (splitMerge^[occurrences w b n] F))
  rw [zero_add] at ht
  apply tendsto_nhds_unique _ (hs F)
  simpa only [Function.comp_def,sub_add_cancel] using ht

theorem rankLaw_power (hw : NonPower w) (hφ : Tendsto φ atTop atTop) (hl : RankLaw w φ μ)
    (b : Bool) : InvariantPower μ (occurrences w b n) :=
  power_of_switched hφ hl (rankLaw_switched hw hφ hl b)

theorem invariant_subsequence (hw : NonPower w) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : ProbabilityMeasure (ℕ → ℝ),
      (∀ᵐ x ∂(μ : Measure (ℕ → ℝ)), massPartition x) ∧ RankLaw w (d ∘ ψ) μ ∧
        ∀ b, InvariantPower μ (occurrences w b n) := by
  obtain ⟨ψ,hψ,μ,hm,hl,hs⟩ := unit_law_subsequence hw hd
  exact ⟨ψ,hψ,μ,hm,hl,fun b => power_of_switched (hd.comp hψ.tendsto_atTop) hl (hs b)⟩

end
end FerayNonpower
