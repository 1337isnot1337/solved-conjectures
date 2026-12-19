import Conjectures.NonpowerWordCompactness

/-! A limit law can be chosen simultaneously for the original ranked
partition and both independent switch stacks. The remaining identification
is separated from the extraction and the two target conclusions. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] {w : Fin n → Bool} {φ : ℕ → ℕ}

def switchedRanks (w : Fin n → Bool) (b : Bool) (F : (ℕ → ℝ) → ℝ) (N : ℕ) : ℝ :=
  uniformMean fun g : Bool → Perm (Fin (N+1)) =>
    (oneCut^[occurrences w b n] (fun W => F (rankedCycles N W))) (prefixPerm w g n)

def SwitchedRankLaw (w : Fin n → Bool) (b : Bool) (φ : ℕ → ℕ)
    (μ : Measure (ℕ → ℝ)) : Prop :=
  ∀ F : BoundedContinuousFunction (ℕ → ℝ) ℝ,
    Tendsto (fun j => switchedRanks w b F (φ j)) atTop (𝓝 (∫ x, F x ∂μ))

theorem rankLaw_switched (hw : NonPower w) (hφ : Tendsto φ atTop atTop)
    {μ : Measure (ℕ → ℝ)} (hl : RankLaw w φ μ) (b : Bool) : SwitchedRankLaw w b φ μ := by
  intro F
  have ht := ((original_ranked_stationarity hw b F.continuous).comp hφ).add (hl F)
  rw [zero_add] at ht
  simpa only [Function.comp_def, mean_sub, wordRanks, switchedRanks, sub_add_cancel] using ht

/-- One subsequence works for all bounded continuous tests and both letters.
The limit is already supported on the face of mass one. -/
theorem unit_law_subsequence (hw : NonPower w) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : ProbabilityMeasure (ℕ → ℝ),
      (∀ᵐ x ∂(μ : Measure (ℕ → ℝ)), massPartition x) ∧ RankLaw w (d ∘ ψ) μ ∧
        ∀ b, SwitchedRankLaw w b (d ∘ ψ) μ := by
  obtain ⟨ψ,hψ,μ,hμ⟩ := rankLaw_subsequence w d
  have ht := hd.comp hψ.tendsto_atTop
  exact ⟨ψ,hψ,μ,rankLaw_no_dust hw ht hμ,hμ,rankLaw_switched hw ht hμ⟩

def UniformStickLaw (μ : Measure (ℕ → ℝ)) : Prop :=
  ∀ F : BoundedContinuousFunction (ℕ → ℝ) ℝ, (∫ x, F x ∂μ) =
    ∫ u, F (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform))

/-- Explicit remaining hypothesis. It includes the passage from the finite
switches to an invariant limit and the identification of that limit. -/
def IdentifiesRankLaw (w : Fin n → Bool) : Prop :=
  ∀ (d : ℕ → ℕ), Tendsto d atTop atTop → ∀ μ : ProbabilityMeasure (ℕ → ℝ),
    (∀ᵐ x ∂(μ : Measure (ℕ → ℝ)), massPartition x) → RankLaw w d μ →
    (∀ b, SwitchedRankLaw w b d μ) → UniformStickLaw μ

theorem ranked_of_identification (hw : NonPower w) (hi : IdentifiesRankLaw w) :
    RankedLimit w := by
  intro F
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose d hd hbad using hn
  have ht : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  obtain ⟨ψ,hψ,μ,hm,hl,hs⟩ := unit_law_subsequence hw ht
  have he := hl F
  rw [hi _ (ht.comp hψ.tendsto_atTop) μ hm hl hs F] at he
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  exact (hbad (ψ j)).not_gt hj

theorem both_limits_of_identification (hw : NonPower w) (hi : IdentifiesRankLaw w) :
    RankedLimit w ∧ ∀ t : ℝ,
      Tendsto (wordMark w (atMost t)) atTop (𝓝 (min 1 (max 0 t))) :=
  let h := ranked_of_identification hw hi
  ⟨h,marked_of_ranked h⟩

end
end FerayNonpower
