import Conjectures.ABSSLoadFirst

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem pairs_load {b : Bool} {x : V} (hx : x ∈ S.live b) {z : Cell V} (vz : S.allowed z) :
    (((A.pairsTest b x).load z).card:ℝ) ≤
    (A.d+A.Q+1)*(A.d*A.Q) + (A.d*A.Q)*(A.d+A.Q) + 2*A.B*(A.d+A.Q) := by
  let U := S.cross z b x ∪ {side (!b) z}
  have hu : (U.card:ℝ) ≤ A.d+A.Q+1 := union_size (S.touch_bound A.sh vz b x)
    (show (({side (!b) z} : Finset V).card:ℝ) ≤ 1 by simp) fun _ h => mem_union.mp h
  let W := (S.arcs b x).filter fun a => a.2 ∈ S.clash z
  have hw : (W.card:ℝ) ≤ A.d*A.Q*(A.d+A.Q) :=
    State.size_end (b:=b) (x:=x) A.sh (fun _ h => mem_filter.mp h)
      (S.clash_size A.sh vz) fun _ h => (S.mem_clash.mp h).1
  have j := State.arc_first A.sh hx hu
  have u : ((((S.arcs b x).filter fun a => a.1 ∈ U) ∪ W).card:ℝ) ≤
      (A.d+A.Q+1)*(A.d*A.Q) + (A.d*A.Q)*(A.d+A.Q) :=
    union_size j hw (fun _ h => mem_union.mp h)
  apply union_size u (State.arc_last A.sh hx z)
  intro a h
  obtain ⟨ha,e⟩ := mem_filter.mp h
  change a ∈ S.arcs b x at ha
  have m := S.arc.mp ha
  rcases e with (((k|k)|k)|k)|k
  · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨ha,mem_union_left _
      (mem_filter.mpr ⟨m.1,G.symm k⟩)⟩))
  · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨ha,S.mem_clash.mpr ⟨m.2.1,G.symm k⟩⟩))
  · change side (!b) z = side (!b) (cell b x a.1) at k
    rw [side_other] at k
    exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨ha,mem_union_right _
      (mem_singleton.mpr k.symm)⟩))
  · exact Or.inr (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨S.mem_cells.mpr m.2.1,Or.inl
      (show z.1 = a.2.1 from k).symm⟩⟩)
  · exact Or.inr (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨S.mem_cells.mpr m.2.1,Or.inr
      (show z.2 = a.2.2 from k).symm⟩⟩)

end Round

end
end ABSS
