import Conjectures.NonpowerWordRankPositions

/-! Joining adjacent entries before sorting is a single merger after
sorting. Compare the level counts by separating off the common tail. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x y : RankSpace} {k : ℕ}

def JoinsAdjacent (x y : RankSpace) (k : ℕ) : Prop :=
  (∀ i < k, y i = x i) ∧ y k = x k + x (k+1) ∧ ∀ i > k, y i = x (i+1)

theorem adjacent_profile (h : JoinsAdjacent x y k) (hx : Summable x)
    (hy : Summable y) (t : ℝ) (ht : 0 < t) :
    levelProfile y t = mergeProfile reaches (x k) (x (k+1)) (levelProfile x) t := by
  obtain ⟨s,hs⟩ := finite_level hx ht
  obtain ⟨r,hr⟩ := finite_level hy ht
  rw [mergeProfile,levelProfile,levelProfile,← (level_sum hr).summable.sum_add_tsum_nat_add (k+1),
    ← (level_sum hs).summable.sum_add_tsum_nat_add (k+2)]
  have he : (∑ i ∈ range k, reaches t (y i)) = ∑ i ∈ range k, reaches t (x i) :=
    sum_congr rfl fun i hi => congrArg _ (h.1 i (mem_range.mp hi))
  have hf (i : ℕ) : y (i+(k+1)) = x (i+(k+2)) := h.2.2 _ (by omega)
  rw [sum_range_succ, sum_range_succ (n := k+1),sum_range_succ,he,h.2.1]
  simp only [hf]
  ring

theorem readRanks_congr {p q : ℝ → ℝ} (h : ∀ t, 0 < t → p t = q t) :
    readRanks p = readRanks q := by
  funext i
  unfold readRanks
  apply congrArg sSup
  ext t
  exact or_congr Iff.rfl (and_congr_right fun ht => by rw [h t ht])

theorem sorted_adjacent (h : JoinsAdjacent x y k) (hx : Summable x) (hy : Summable y)
    (hxn : ∀ i, 0 ≤ x i) (hyn : ∀ i, 0 ≤ y i) (ha : 0 < x k) (hb : 0 < x (k+1)) :
    ∃ i j, i ≠ j ∧ 0 < rankAt x i ∧ 0 < rankAt x j ∧
      rankAt y = rankMerge i j (rankAt x) := by
  obtain ⟨i,j,hij,hi,hj⟩ := rank_pair_exists hx hxn ha hb (Nat.ne_of_lt (Nat.lt_succ_self _))
  refine ⟨i,j,hij,ha.trans_eq hi.symm,hb.trans_eq hj.symm,?_⟩
  rw [← merge_read (rankAt_view hx hxn) (rankAt_nonneg hx hxn) hij,hi,hj,
    ← (rankAt_view hy hyn).read (rankAt_nonneg hy hyn)]
  exact readRanks_congr (adjacent_profile h hx hy)

end
end FerayNonpower
