import Conjectures.ABSSFibres

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace State

variable (S : State G)

theorem touch_bound {B d Q : ℝ} (sh : Shape G B d Q) {a : Cell V} (ha : S.allowed a)
    (b : Bool) (x : V) : ((S.cross a b x).card:ℝ) ≤ d+Q := by
  apply (S.cross_size sh ha b x).trans
  cases b
  · exact le_add_of_nonneg_left sh.d0
  · exact le_add_of_nonneg_right sh.q0

end State

namespace Round
variable {S : State G} (A : Round S)

theorem strength_load (b : Bool) (x : V) {z : Cell V} (vz : S.allowed z) :
    (((A.strength b x).load z).card:ℝ) ≤ A.d + A.Q + 1 := by
  have one : (({side (!b) z} : Finset V).card:ℝ) ≤ 1 := by simp
  apply union_size (S.touch_bound A.sh vz b x) one
  intro i hi
  obtain ⟨t,e⟩ := mem_filter.mp hi
  rcases e with k|h
  · exact Or.inl (mem_filter.mpr ⟨t,G.symm k⟩)
  · right
    change side (!b) z = side (!b) (cell b x i) at h
    rw [side_other] at h
    exact mem_singleton.mpr h.symm

theorem strength_sparse {τ : ℝ} (pb : 0 < A.B) (small : A.d+A.Q+1 ≤ τ*A.B)
    (b : Bool) {x : V} (hx : x ∈ S.live b) : (A.strength b x).Sparse A τ := by
  refine ⟨pb,S.line_size A.sh b x,fun i hi => A.pot_bounds_clip
    ((S.valid (b:=b) (x:=x) (i:=i)).mpr ⟨hx,hi⟩),?_,fun _ h => (A.strength_load b x h).trans small⟩
  intro i hi
  have v := (S.valid (b:=b) (x:=x) (i:=i)).mpr ⟨hx,hi⟩
  exact (A.line_test v b).trans (by linarith [A.hz_le v,A.h1])

end Round

end
end ABSS
