import Conjectures.FourierCircuitBasic

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

namespace Circuits
variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]


theorem representatives (D : Submodule (ZMod 2) G) (H : Finset G) :
    ∃ f : (G ⧸ D) ↪ G, (∀ y, D.mkQ (f y) = y) ∧
      ∀ y ∈ (H.image D.mkQ).erase 0, f y ∈ H := by
  have choosePreimage (y : G ⧸ D) :
      ∃ x, D.mkQ x = y ∧ (y ∈ (H.image D.mkQ).erase 0 → x ∈ H) := by
    by_cases m : y ∈ H.image D.mkQ
    · obtain ⟨x,h,r⟩ := mem_image.mp m
      exact ⟨x,r,fun _ => h⟩
    obtain ⟨x,h⟩ := D.mkQ_surjective y
    exact ⟨x,h,fun n => False.elim (m (mem_of_mem_erase n))⟩
  choose f hf hm using choosePreimage
  have back : Function.LeftInverse D.mkQ f := hf
  exact ⟨⟨f,back.injective⟩,hf,hm⟩

theorem lift_family [DecidableEq G] (D : Submodule (ZMod 2) G) (H : Finset G) (b : G ⧸ D)
    (F : Finset (Finset (G ⧸ D))) (short : ∀ T ∈ F, Short ((H.image D.mkQ).erase 0) b T)
    (dis : Apart F) :
    ∃ W : Finset (Finset G), W.card = F.card ∧ Apart W ∧
      ∀ U ∈ W, U ⊆ H ∧ U.card ≤ 7 ∧ D.mkQ (∑ x ∈ U, x) = b := by
  obtain ⟨f,hf,hm⟩ := representatives D H
  refine ⟨F.image (Finset.map f),card_image_of_injective F (map_injective f),?_,?_⟩
  · intro U u W w ne
    obtain ⟨X,a,rfl⟩ := mem_image.mp u
    obtain ⟨Y,c,rfl⟩ := mem_image.mp w
    exact (disjoint_map f).mpr (dis a c (fun h => ne (congrArg (Finset.map f) h)))
  intro U u
  obtain ⟨T,m,rfl⟩ := mem_image.mp u
  obtain ⟨sub,len,sum⟩ := short T m
  refine ⟨?_,by rwa [card_map],?_⟩
  · intro x h
    obtain ⟨y,n,rfl⟩ := mem_map.mp h
    exact hm y (sub n)
  rw [map_sum,sum_map]
  simp only [hf]
  exact sum


end Circuits
end
end FourierDim
