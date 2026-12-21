import Conjectures.EightCycleTurns

namespace EightCycle.Shifts.System
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (S : System C F M D R) {i j h : C} {x y z : M × M} {a b' : M}

def route (i j h : C) (x y : M × M) :=
  ∃ u v, x-u ∈ S.line i ∧ u-v ∈ S.line j ∧ v-y ∈ S.line h

variable {S} {T : Finset (C × C)}

theorem route.split (ha : S.route i j h x y) :
    ∃ a ∈ S.U j, ∃ b ∈ S.U h, S.proj i x - S.proj i y = a+b := by
  obtain ⟨u,v,hu,hv,hy⟩ := ha
  refine ⟨_,projected hv i,_,projected hy i,?_⟩
  rw [across hu,sub_add_sub_cancel]

theorem common_projection (hm : many T R)
    (ha : ∀ j h, (j,h) ∈ T → i ≠ j →
      ∃ z, S.route i j h x z ∧ S.route i j h y z) :
    S.proj i x = S.proj i y := by
  by_contra hne
  obtain ⟨H,hH,_,he⟩ := S.escape _ (sub_ne_zero.mpr hne)
  obtain ⟨j,h,ht,hij,hj,hh,hjh⟩ := hm.other H hH i
  obtain ⟨z,hx,hy⟩ := ha j h ht hij
  obtain ⟨a,ha,b,hb,hab⟩ := hx.split
  obtain ⟨c,hc,d,hd,hcd⟩ := hy.split
  apply he j hj h hh hjh _ ((S.U j).sub_mem ha hc) _ ((S.U h).sub_mem hb hd)
  rw [← sub_sub_sub_cancel_right _ _ (S.proj i z),hab,hcd]
  abel

theorem common_center (hm : many T R) (f : C → M)
    (ha : ∀ i, arm T i → ∃ y, ∀ j, arm T j → f j - S.proj j y ∈ S.U i) :
    ∃ z, ∀ j, arm T j → S.proj j z = f j := by
  obtain ⟨u,v,hu,hv,hne⟩ := hm.two
  obtain ⟨z,zu,zv⟩ := S.solve_two hne (f u) (f v)
  refine ⟨z,fun j hj => ?_⟩
  by_contra h
  obtain ⟨H,hH,he,_⟩ := S.escape _ (sub_ne_zero.mpr h)
  obtain ⟨⟨i,k⟩,hi,hn,_⟩ := hm H (hH.trans (Nat.le_succ _))
  obtain ⟨y,hy⟩ := ha i ⟨k,hi⟩
  have hu' : S.proj u (z-y) ∈ S.U i := by rw [map_sub,zu];exact hy _ hu
  have hv' : S.proj v (z-y) ∈ S.U i := by rw [map_sub,zv];exact hy _ hv
  have ht := extrapolate hne hu' hv' j
  rw [map_sub] at ht
  apply he i hn
  simpa only [sub_sub_sub_cancel_right] using (S.U i).sub_mem ht (hy j hj)

end
end EightCycle.Shifts.System
