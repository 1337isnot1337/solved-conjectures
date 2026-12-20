import Conjectures.FourierEnergyBasic

/-! At each x other than the center a, the ordered star is counted
by r(a+x) with exactly the two choices a and x excluded. -/

namespace FourierDim.Energy
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {S : Finset G} {a x : G}

theorem star (hx : x ∈ S.erase a) :
    ((R S a).filter fun e => e.1 = x) =
    ((((S.filter fun y => y+(a+x) ∈ S).erase a).erase x).image (Prod.mk x)) := by
  ext ⟨u,y⟩
  constructor
  · intro h
    obtain ⟨edge,rfl⟩ := mem_filter.mp h
    obtain ⟨_,hy,ne,h⟩ := mem_R.mp edge
    exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨(mem_erase.mp hy).1,
      mem_filter.mpr ⟨mem_of_mem_erase hy,by rwa [add_comm y]⟩⟩⟩,rfl⟩
  intro h
  obtain ⟨v,hv,eq⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  obtain ⟨va,hv⟩ := mem_erase.mp hv
  obtain ⟨m,sum⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_R.mpr ⟨hx,mem_erase.mpr ⟨va,m⟩,ne.symm,by rwa [add_comm v] at sum⟩,rfl⟩

theorem star_card [Module (ZMod 2) G] (ha : a ∈ S) (hx : x ∈ S.erase a) :
    ((R S a).filter fun e => e.1 = x).card + 2 = r S (a+x) := by
  let T := S.filter fun y => y+(a+x) ∈ S
  have h : a ∈ T := mem_filter.mpr ⟨ha,by rw [Pairs.drop_two]; exact mem_of_mem_erase hx⟩
  have k : x ∈ T.erase a := mem_erase.mpr ⟨(mem_erase.mp hx).1,
    mem_filter.mpr ⟨mem_of_mem_erase hx,by rw [add_comm x,Pairs.flip]; exact ha⟩⟩
  rw [star hx,card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj eq).2)]
  change ((T.erase a).erase x).card + 2 = T.card
  have u := card_erase_add_one h
  have v := card_erase_add_one k
  omega

end
end FourierDim.Energy
