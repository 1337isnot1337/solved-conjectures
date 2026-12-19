import Conjectures.JointWordSortMoves

/-! At degree N+1 the mass determines the mark. Check conservation
in the original integer lengths before sorting the slots. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m N i j n : ℕ} {x : RankSpace}

def gridTags (m N : ℕ) (x : RankSpace) : SlotState ℕ (ZMod m) := (x,fun i => gridParts N (x i))

def OnGrid (N : ℕ) (x : RankSpace) :=
  ∀ i, x i = gridParts N (x i) / ((N : ℝ)+1)

theorem tag_length (k N : ℕ) :
    gridParts N ((k : ℝ) / ((N : ℝ)+1)) = k := by
  rw [gridParts,div_mul_cancel₀ _ (by positivity),Nat.floor_natCast]

theorem merged_tags (hg : OnGrid N x) (hij : i ≠ j) (u : ℝ) (a : ZMod m) :
    play insertFront (i,j) (gridTags m N x) u a = gridTags m N (pool i j x) := by
  rw [play,ite_eq_right hij]
  refine Prod.ext rfl ?_
  funext k
  change pool i j (fun h => (gridParts N (x h) : ZMod m)) k = gridParts N (pool i j x k)
  by_cases hi : k = i
  · have he : x i + x j = ((gridParts N (x i) + gridParts N (x j) : ℕ) : ℝ) / (N+1) := by
      rw [Nat.cast_add,add_div,← hg i,← hg j]
    simp only [pool,ite_eq_left hi,he,tag_length]
    rw [Nat.cast_add]
  by_cases hj : k = j
  · simp [pool,hj,hij.symm,gridParts]
  simp only [pool,ite_eq_right hi,ite_eq_right hj]

theorem split_tags (hg : OnGrid N x) {d : ℕ} (hd : d < gridParts N (x i)) :
    play insertFront (i,i) (gridTags m N x) (d / (gridParts N (x i) : ℝ)) (d : ZMod m) =
      gridTags m N (rawSplit i x (d / (gridParts N (x i) : ℝ))) := by
  let l := gridParts N (x i)
  have hl : 0 < (l : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hd
  have he : d / (l : ℝ) * x i = d / ((N : ℝ)+1) := by
    calc
      _ = d / (l : ℝ) * (l / ((N : ℝ)+1)) := congrArg _ (hg i)
      _ = _ := div_mul_div_cancel₀ hl.ne'
  have he' : x i - d / (l : ℝ) * x i = ((l-d : ℕ) : ℝ) / (N+1) := by
    rw [he,Nat.cast_sub (show d ≤ l from hd.le),sub_div]
    exact congrArg (· - (d : ℝ) / (N+1)) (hg i)
  rw [play,ite_eq_left (show (i,i).1 = (i,i).2 from rfl)]
  refine Prod.ext rfl ?_
  funext k
  change (branch i (d : ZMod m) (fun t => gridParts N (x t))) (insertFront.symm k) =
    (gridParts N (rawSplit i x (d / (l : ℝ)) k) : ZMod m)
  cases k with
  | zero =>
    rw [rawSplit_zero,he,tag_length]
    rfl
  | succ k =>
    rw [rawSplit_succ,show insertFront.symm (k+1) = some k from rfl,branch]
    by_cases hk : k = i
    · subst k
      simp only [spike,ite_true,he',tag_length]
      rw [Nat.cast_sub (show d ≤ l from hd.le)]
    simp [spike,hk]

theorem SymmetricSlots.sort {H : SlotTest ℕ (ZMod m)} (h : SymmetricSlots H)
    (hn : ∀ k, 0 ≤ x k) (ht : ∀ k ≥ n, x k = 0) (N : ℕ) :
    H (gridTags m N x) = H (gridTags m N (orderedParts (prefixParts x n))) := by
  obtain ⟨σ,hσ⟩ := sort_slots hn ht
  have he : gridTags m N x = rearrange σ (gridTags m N (orderedParts (prefixParts x n))) := by
    exact congrArg (gridTags m N) hσ.symm
  rw [he,h]

end
end FerayNonpower.Joint
