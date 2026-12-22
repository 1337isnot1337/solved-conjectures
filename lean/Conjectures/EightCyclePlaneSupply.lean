import Conjectures.EightCyclePlanePathCount

/-! Use the field of order 3^k and retain only k−j height
coordinates. Each side has 3^(4k−j) vertices of degree 3^k. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

theorem degree {F T : Type} [Field F] [AddCommGroup T] [Fintype F] [Fintype T]
    (π : F →+ T) (p : Site F T) :
    (univ.filter fun a => hit π p a).card = Fintype.card F := by
  have inj : Function.Injective (line π p) := by
    intro u v h
    exact congrArg Site.x h
  have all : (univ.filter fun a => hit π p a) = univ.image (line π p) := by
    ext a
    constructor
    · intro h
      exact mem_image.mpr ⟨a.x,mem_univ _,through (hit_line π p a.x) (mem_filter.mp h).2 rfl⟩
    · intro h
      obtain ⟨s,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,hit_line π p s⟩
  rw [all,card_image_of_injective _ inj,card_univ]

theorem supply (k j : ℕ) (hk : 0 < k) (hj : j ≤ k) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (R : A → B → Prop),
      Fintype.card A * 3^j = (3^k)^4 ∧ Fintype.card B * 3^j = (3^k)^4 ∧
      (∀ a, (univ.filter fun b => R a b).card = 3^k) ∧ GraphBounds R (2*3^j) := by
  obtain ⟨F,T,f,t,ff,ft,π,odd,size,h,cap⟩ := field k j hk hj
  have count : Fintype.card (Site F T)*3^j = (3^k)^4 := by
    rw [site_size,mul_assoc,h,size]
    ring
  exact ⟨Site F T,Site F T,inferInstance,inferInstance,hit π,count,count,
    fun p => (degree π p).trans size,bounds odd cap⟩

end
end EightCycle.Plane
