import Conjectures.NonpowerWordTightness

/-! Support of a ranked weak limit. Bounded continuous tests alone force
nonnegative decreasing coordinates with every partial sum at most one.
The stronger equality of the infinite sum uses the small-cycle estimate. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

theorem blockRanks_antitone {V : Type*} [Fintype V] (R : V → V → Prop) :
    Antitone (blockRanks R) := by
  apply antitone_nat_of_succ_le
  intro k
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro t (rfl | ⟨ht,a,ha,hx⟩)
  · exact (blockRanks_bounds _ _).1
  · refine le_csSup ⟨1,blockLevels_bdd R k⟩ (Or.inr ⟨ht,a ∘ Fin.castSucc,?_,?_⟩)
    · exact fun i j h => Fin.castSucc_injective _ (ha _ _ h)
    · exact fun i => hx _

def subPartition (x : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ Antitone x ∧ ∀ m, headSum m x ≤ 1

def massPartition (x : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ Antitone x ∧ HasSum x 1

theorem ranked_subPartition {N : ℕ} (W : Perm (Fin (N+1))) : subPartition (rankedCycles N W) := by
  refine ⟨?_,?_,head_le_one W⟩
  · rw [← blockRanks_eq_rankedCycles]
    exact fun i => (blockRanks_bounds _ _).1
  · rw [← blockRanks_eq_rankedCycles]
    exact blockRanks_antitone _

theorem subPartition_sum {x : ℕ → ℝ} (h : subPartition x) :
    Summable x ∧ (∑' i, x i) ≤ 1 ∧ ∀ m, headSum m x ≤ ∑' i, x i := by
  have hs := summable_of_sum_range_le h.1 h.2.2
  exact ⟨hs,Real.tsum_le_of_sum_range_le h.1 h.2.2,fun m =>
    hs.sum_le_tsum (range m) fun i _ => h.1 i⟩

theorem subPartition_cube {x : ℕ → ℝ} (h : subPartition x) : x ∈ rankCube := by
  have he : x 0 ≤ 1 := by simpa [headSum] using h.2.2 1
  exact fun i => ⟨h.1 i,(h.2.1 (Nat.zero_le i)).trans he⟩

variable {n : ℕ} [NeZero n] {w : Fin n → Bool} {φ : ℕ → ℕ} {μ : Measure (ℕ → ℝ)}

def RankLaw (w : Fin n → Bool) (φ : ℕ → ℕ) (μ : Measure (ℕ → ℝ)) : Prop :=
  ∀ F : BoundedContinuousFunction (ℕ → ℝ) ℝ,
    Tendsto (fun j => wordRanks w F (φ j)) atTop (𝓝 (∫ x, F x ∂μ))

variable [IsProbabilityMeasure μ]

theorem closed_rank_ineq (hl : RankLaw w φ μ) {F : (ℕ → ℝ) → ℝ}
    (hc : Continuous F) (h : ∀ x, subPartition x → F x ≤ 0) :
    ∀ᵐ x ∂μ, F x ≤ 0 := by
  let G (x : ℕ → ℝ) := min 1 (max 0 (F x))
  have hp (x) : 0 ≤ G x := le_min zero_le_one (le_max_left _ _)
  have hb (x) : ‖G x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp x)]
    exact min_le_left _ _
  have hg : Continuous G := continuous_const.min (continuous_const.max hc)
  have hz (N : ℕ) : wordRanks w G N = 0 := by
    have he (W : Perm (Fin (N+1))) : G (rankedCycles N W) = 0 := by
      unfold G
      rw [max_eq_left (h _ (ranked_subPartition W)),min_eq_right zero_le_one]
    simp only [wordRanks,he,mean_const]
  have hm : Tendsto (fun j => wordRanks w G (φ j)) atTop (𝓝 (∫ x, G x ∂μ)) :=
    hl (BoundedContinuousFunction.ofNormedAddCommGroup G hg 1 hb)
  simp only [hz] at hm
  have hi : Integrable G μ := Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have heq := (integral_eq_zero_iff_of_nonneg (f := G) hp hi).mp
    (tendsto_nhds_unique hm tendsto_const_nhds)
  filter_upwards [heq] with x hx
  by_contra! ht
  have hpos : 0 < G x := lt_min zero_lt_one (lt_max_of_lt_right ht)
  exact hpos.ne' hx

theorem rankLaw_support (hl : RankLaw w φ μ) : ∀ᵐ x ∂μ, subPartition x := by
  have hp : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i := by
    refine ae_all_iff.mpr fun i => ?_
    simpa only [Pi.neg_apply,neg_nonpos] using closed_rank_ineq hl (continuous_apply i).neg
      (fun _ h => neg_nonpos.mpr (h.1 i))
  have ha : ∀ᵐ x ∂μ, ∀ i, x (i+1) ≤ x i := by
    refine ae_all_iff.mpr fun i => ?_
    simpa only [Pi.sub_apply,sub_nonpos] using closed_rank_ineq hl
      ((continuous_apply (i+1)).sub (continuous_apply i)) fun _ h =>
        sub_nonpos.mpr (h.2.1 (Nat.le_succ i))
  have hs : ∀ᵐ x ∂μ, ∀ m, headSum m x ≤ 1 := by
    refine ae_all_iff.mpr fun m => ?_
    simpa only [Pi.sub_apply,sub_nonpos] using closed_rank_ineq hl
      ((continuous_headSum m).sub (continuous_const (y := (1 : ℝ)))) fun _ h =>
        sub_nonpos.mpr (h.2.2 m)
  filter_upwards [hp,ha,hs] with x h1 h2 h3
  exact ⟨h1,antitone_nat_of_succ_le h2,h3⟩

end
end FerayNonpower
