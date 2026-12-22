import Conjectures.ABSSLineLoad

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem gram_load {i j : V} (hj : j ∈ S.part true (G.g i))
    {z : Cell V} (vz : S.allowed z) :
    (((A.gram i j).load z).card:ℝ) ≤ A.d+A.d+1 := by
  have one : (({z.1} : Finset V).card:ℝ) ≤ 1 := by simp
  have ei : S.line true i = S.line true j := by
    unfold State.line
    rw [(G.mem_pool.mp hj).2]
  have join : (((S.cross z true i ∪ S.cross z true j).card:ℝ)) ≤ A.d+A.d :=
    union_size (S.cross_size A.sh vz true i) (S.cross_size A.sh vz true j)
      fun _ h => mem_union.mp h
  apply union_size join one
  intro x h
  obtain ⟨hx,f⟩ := mem_filter.mp h
  change x ∈ S.line true i at hx
  rcases f with (k|k)|k
  · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨hx,G.symm k⟩))
  · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨ei ▸ hx,G.symm k⟩))
  · exact Or.inr (mem_singleton.mpr (show z.1 = x from k).symm)

theorem gram_sparse {τ : ℝ} (pb : 0 < A.B) (small : A.d+A.d+1 ≤ τ*A.B)
    {i j : V} (hi : i ∈ S.I) (hj : j ∈ S.part true (G.g i)) :
    (A.gram i j).Sparse A τ := by
  refine ⟨pb,S.line_size A.sh true i,?_,?_,fun _ h => (A.gram_load hj h).trans small⟩
  · intro x h
    have v := S.cols hi hj (x:=x) h
    exact A.clip_product v.1 v.2
  · intro x h
    have v := S.cols hi hj (x:=x) h
    exact (A.same_test v.1 v.2).2.trans (by linarith [A.hz_le v.1,A.hz_le v.2,A.h1])

end Round

end
end ABSS
