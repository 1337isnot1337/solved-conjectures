import Conjectures.ErdosFaudreeOrdmanSixBox
import Conjectures.ErdosFaudreeOrdmanSixEnd

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
open Finset Lift Packing
noncomputable section

theorem certificate : Uniform (masks 6) v H L G B θ (fun _ _ _ => 1) := by
  classical
  refine ⟨nn,clique,pos,diag,fun _ _ => by unfold L; positivity,prob,total,
    ?_,fun i j _ _ => symm i j,fun _ _ ne hm => (bounds ne hm).low,
    fun i j _ _ => (gram_eq i j).ge,fun i j _ _ => den_symm i j,
    fun _ _ ne hm => (bounds ne hm).denom, fun _ _ ne hm => (bounds ne hm).sq,
    fun _ _ _ _ => by unfold T; norm_num,fun _ _ _ _ => one_mul _,
    fun _ _ ne hm => (bounds ne hm).cost,fun _ _ ne hm => (bounds ne hm).zero,
    fun _ _ ne hm => (bounds ne hm).middle,fun _ _ ne hm => (bounds ne hm).order,
    fun _ _ ne hm => (bounds ne hm).one,fun _ _ _ => ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩,
    fun _ _ _ _ => zero_le_one,?_,fun _ _ _ _ _ _ _ _ => by norm_num,?_⟩
  · intro i j _ _
    refine (cover i j).trans_eq (sum_congr rfl fun a _ => ?_)
    by_cases hc : j ∈ masks 6 a <;> simp [hc]
  · intro i c _ j _
    simp [mass]
  intro i c _ j hj k hk ne s t hs hu ht hv
  simp only [neighbors,mem_filter] at hj hk
  obtain ⟨cj,nj,mj,_⟩ := hj
  obtain ⟨ck,nk,mk,_⟩ := hk
  exact boxes (bounds nj mj) (bounds nk mk) ne ⟨c,cj,ck⟩ (by linarith) (by linarith) hu hv

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
