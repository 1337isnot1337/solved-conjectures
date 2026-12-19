import Conjectures.NonpowerWordMoveContinuity

/-! A limiting move conditional on two ranked hits. For a repeated
hit the new piece has a uniform fraction of the selected mass. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

abbrev RankTest := BoundedContinuousFunction (ℕ → ℝ) ℝ

def limitMove (F : RankTest) (x : ℕ → ℝ) (i j : ℕ) :=
  if i = j then ∫ u, F (rankSplit i x u) ∂unitUniform else F (rankMerge i j x)

theorem unit_interval : ∀ᵐ u ∂unitUniform, u ∈ Set.Ico (0 : ℝ) 1 := by
  rw [unitUniform,← restrict_Ico_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ico

theorem integral_diff_bound {f g : ℝ → ℝ} {ε : ℝ} (hf : Integrable f unitUniform)
    (hg : Integrable g unitUniform)
    (he : ∀ u ∈ Set.Ico (0 : ℝ) 1, |f u - g u| ≤ ε) :
    |(∫ u, f u ∂unitUniform) - ∫ u, g u ∂unitUniform| ≤ ε := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq
    (by rw [probReal_univ,mul_one])
  filter_upwards [unit_interval] with u hu
  rw [Real.norm_eq_abs]
  exact he u hu

theorem integrable_split (F : RankTest) (x : ℕ → ℝ) (i : ℕ) :
    Integrable (fun u => F (rankSplit i x u)) unitUniform :=
  Integrable.of_bound (F.continuous.comp (continuous_split continuous_const continuous_id i)
    ).aestronglyMeasurable ‖F‖ (Eventually.of_forall fun _ => F.norm_coe_le_norm _)

theorem continuous_limitMove (F : RankTest) (i j : ℕ) :
    Continuous (fun x => limitMove F x i j) := by
  unfold limitMove
  by_cases h : i = j
  · simp only [ite_eq_left h]
    apply continuous_iff_seqContinuous.mpr
    intro x a hx
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    · exact fun n => (integrable_split _ _ _).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun _ => F.norm_coe_le_norm _
    exact Eventually.of_forall fun u =>
      (F.continuous.comp (continuous_split continuous_id (continuous_const (y := u)) i)
        ).continuousAt.tendsto.comp hx
  simp only [ite_eq_right h]
  exact F.continuous.comp (continuous_merge i j)

theorem part_le_inv {x : ℕ → ℝ} (h : subPartition x) (k : ℕ) :
    x k ≤ 1 / (k + 1) := by
  have hle : ∑ _i ∈ range (k+1), x k ≤ headSum (k+1) x :=
    sum_le_sum fun i hi => h.2.1 (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_comm] at hle
  exact (le_div_iff₀ (by positivity)).mpr (hle.trans (h.2.2 _))

theorem limitMove_tail (F : RankTest) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ x, subPartition x → ∀ i j, m ≤ max i j →
      |limitMove F x i j - F x| ≤ ε := by
  obtain ⟨δ,hδ,hm⟩ := rank_modulus F.continuous he
  obtain ⟨m,hmm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m,?_⟩
  intro x hx i j hij
  have hb := ((hx.2.1 hij).trans (part_le_inv hx m)).trans hmm.le
  have hc := subPartition_cube hx
  unfold limitMove
  split
  · rename_i heq
    subst j
    rw [max_self] at hb
    have h := integral_diff_bound (integrable_split F x i) (integrable_const (F x))
      (ε := ε) (fun u hu => hm _ (split_cube hx i (Set.Ico_subset_Icc_self hu)) x hc
        fun k => (split_small hx i (Set.Ico_subset_Icc_self hu) k).trans hb)
    simpa only [integral_const,probReal_univ,one_smul] using h
  · rename_i hne
    exact hm _ (merge_cube hx hne) x hc (fun k => (merge_small hx i j k).trans hb)

end
end FerayNonpower
