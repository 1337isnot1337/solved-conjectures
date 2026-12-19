import Conjectures.JointWordSort

/-! Sorting a raw merger or split gives the original ranked operation.
The vacated slot in a merger is invisible to all positive thresholds. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {n i j : ℕ} {x : RankSpace}

def insertFront : Option ℕ ≃ ℕ where
  toFun
    | none => 0
    | some k => k+1
  invFun
    | 0 => none
    | k+1 => some k
  left_inv t := by cases t <;> rfl
  right_inv k := by cases k <;> rfl

def rawSplit (i : ℕ) (x : RankSpace) (u : ℝ) :=
  branch i (u * x i) x ∘ insertFront.symm

theorem rawSplit_zero (u : ℝ) : rawSplit i x u 0 = u * x i := rfl
theorem rawSplit_succ (u : ℝ) (k : ℕ) :
    rawSplit i x u (k+1) = x k - spike i (u * x i) k := rfl

theorem one_edit (g f : ℕ → ℝ) (hi : i < n) (he : ∀ k ≠ i, g k = f k) :
    ∑ k ∈ range n, g k = (∑ k ∈ range n, f k) - f i + g i := by
  have hh := mem_range.mpr hi
  rw [← Finset.sum_erase_add _ g hh,← Finset.sum_erase_add _ f hh,add_sub_cancel_right]
  exact congrArg (· + g i) (sum_congr rfl (fun k hk => he k (mem_erase.mp hk).1))

theorem ordered_pool (hn : ∀ k, 0 ≤ x k) (hs : Antitone x) (hz : ∀ k ≥ n, x k = 0)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    orderedParts (prefixParts (pool i j x) n) = rankMerge i j x := by
  have hv := (finite_ranks hn hs hz rfl).1
  rw [← merge_read hv hn hij,orderedParts]
  funext l
  unfold readRanks
  apply congrArg sSup
  ext t
  refine or_congr Iff.rfl (and_congr_right fun ht => ?_)
  let f := fun k => reaches t (x k)
  let g := fun k => if k = i then reaches t (x i + x j) else f k
  have h₁ := one_edit g f hi (fun k hk => ite_eq_right hk)
  have h₂ := one_edit (fun k => reaches t (pool i j x k)) g hj (by
    intro k hk
    by_cases h : k = i <;> simp [pool,g,f,h,hk])
  have he : partsProfile (prefixParts (pool i j x) n) t =
      mergeProfile reaches (x i) (x j) (partsProfile (prefixParts x n)) t := by
    simp only [partsProfile,prefixParts_map,mergeProfile]
    rw [h₂,h₁]
    simp only [g,f,ite_true,ite_eq_right hij.symm,pool]
    rw [show reaches t 0 = 0 by simp [reaches,ht.not_ge]]
    ring
  rw [he]

theorem ordered_rawSplit (hn : ∀ k, 0 ≤ x k) (hs : Antitone x) (hz : ∀ k ≥ n, x k = 0)
    (hi : i < n) (u : ℝ) :
    orderedParts (prefixParts (rawSplit i x u) (n+1)) = rankSplit i x u := by
  have hv := (finite_ranks hn hs hz rfl).1
  have he := (((hv.delete i).insert (x i - u * x i)).insert
    (u * x i)).read (insert_nonneg (insert_nonneg (fun _ => hn _) _) _)
  refine Eq.trans (congrArg readRanks ?_) he
  funext t
  simp only [partsProfile,prefixParts_map,Finset.sum_range_succ',rawSplit_zero,rawSplit_succ]
  rw [one_edit _ (fun k => reaches t (x k)) hi (fun k hk => by simp [spike,hk])]
  simp only [spike,ite_true]

end
end FerayNonpower.Joint
