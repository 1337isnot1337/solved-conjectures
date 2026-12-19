import Conjectures.NonpowerWordOffsetCoupling

/-! On a finite partition the limiting transition is already a finite
weighted sum. The offset coupling gives a single accuracy threshold for
every permutation of sufficiently large degree. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ} {x : ℕ → ℝ} {m : ℕ}

theorem rankPairMean_stable (hz : ∀ i, m ≤ i → x i = 0) (f : ℕ → ℕ → ℝ)
    {a : ℕ} (ha : m ≤ a) : rankPairMean a x f = rankPairMean m x f := by
  rw [← rankPairMean_keep ha]
  unfold rankPairMean
  apply sum_congr rfl
  intro i _
  by_cases hi : m ≤ i
  · rw [hz i hi,zero_mul,zero_mul]
  apply congrArg (x i * ·)
  apply sum_congr rfl
  intro j _
  by_cases hj : m ≤ j
  · rw [hz j hj,zero_mul,zero_mul]
  rw [keepPairs,ite_eq_left (max_lt (lt_of_not_ge hi) (lt_of_not_ge hj))]

theorem splitMerge_finite (F : RankTest) (W : Perm (Fin (N+1))) :
    splitMerge F (rankedCycles N W) =
      rankPairMean (firstLetters W).card (rankedCycles N W) (limitMove F (rankedCycles N W)) := by
  have hs := ranked_subPartition W
  have hh : headSum (firstLetters W).card (rankedCycles N W) = 1 := by
    simpa only [headSum,mean_const,mul_one] using (mean_by_ranks W (fun _ => 1)).symm
  rw [splitMerge_eq F hs]
  apply tendsto_nhds_unique (tendsto_partialStep F hs)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (firstLetters W).card] with a ha
  rw [partialStep,rankPairMean_stable (fun _ h => ranked_zero W h) _ ha,
    rankPairMean_sub _ _ (limitMove F (rankedCycles N W)) (fun _ _ => F (rankedCycles N W)),
    rankPairMean_const hh,add_sub_cancel]

theorem rankPairMean_zero_rows (x : ℕ → ℝ) (m : ℕ) (f g : ℕ → ℕ → ℝ) :
    rankPairMean m x f =
      rankPairMean m x (fun i j => if x i = 0 then g i j else f i j) := by
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0
  · rw [h,zero_mul,zero_mul]
  simp only [ite_eq_right h]

theorem uniform_oneCut (F : RankTest) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ W : Perm (Fin (N+1)),
      |oneCut (fun P => F (rankedCycles N P)) W - splitMerge F (rankedCycles N W)| ≤ ε := by
  obtain ⟨δ,hδ,hm⟩ := rank_modulus F.continuous he
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hδ)] with N hN
  intro W
  rw [oneCut_by_ranks,splitMerge_finite,
    rankPairMean_zero_rows _ _ _ (limitMove F (rankedCycles N W))]
  have hx := ranked_subPartition W
  apply rankPairMean_diff hx he.le
  intro i _ j _
  split
  · rw [sub_self,abs_zero]
    exact he.le
  rename_i hi
  unfold discreteMove limitMove
  by_cases hij : i = j
  · rw [ite_eq_left hij,ite_eq_left hij]
    have hl : 0 < gridParts N (rankedCycles N W i) := by
      by_contra! hn
      have ht := rank_grid W i
      rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_div] at ht
      exact hi ht
    exact coupled_split F hm hN.le hl hx (rank_grid W i)
  rw [ite_eq_right hij,ite_eq_right hij,sub_self,abs_zero]
  exact he.le

end
end FerayNonpower
