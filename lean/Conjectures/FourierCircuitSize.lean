import Conjectures.FourierCircuitFour

namespace FourierDim.Circuits
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G]
variable {L : Finset G} {a : ℝ}

/-- To specify a bad four-set it suffices to name a label, one of its
short-circuit partners and an arbitrary pair of further labels. -/
theorem Rare.bad_bound (rare : Rare L a) (nz : 0 ∉ L) (ha : 1 ≤ a) :
    (((L.powersetCard 4).filter (BadFour L)).card:ℝ) ≤ (L.card:ℝ)^3 * ((7*a)^6 * 7) := by
  let pair := fun x y : G => (L.powersetCard 2).image fun U => insert x (insert y U)
  let choices := fun x => (partners L x).biUnion (pair x)
  have bound (x y : G) : ((pair x y).card:ℝ) ≤ (L.card:ℝ)^2 := by
    have h : (pair x y).card ≤ L.card^2 := by
      refine card_image_le.trans ?_
      rw [card_powersetCard]
      exact Nat.choose_le_pow _ _
    exact_mod_cast h
  have choice (x : G) (_ : x ∈ L) :
      ((choices x).card:ℝ) ≤ ((7*a)^6 * 7) * (L.card:ℝ)^2 := by
    refine (family_bound (partners L x) (pair x) (C:=(L.card:ℝ)^2)
      (Y:=choices x) (Subset.refl _) (fun y _ => bound x y)).trans ?_
    exact mul_le_mul_of_nonneg_right (rare.partners_bound ha x) (by positivity)
  refine (family_bound L choices ?_ choice).trans (le_of_eq ?_)
  · intro Q q
    obtain ⟨m,h⟩ := mem_filter.mp q
    obtain ⟨x,xm,y,ym,diff,pm⟩ := bad_pair nz m h
    obtain ⟨l,n⟩ := mem_powersetCard.mp m
    have u := mem_erase.mpr ⟨diff,ym⟩
    refine mem_biUnion.mpr ⟨x,l xm,mem_biUnion.mpr ⟨y,pm,
      mem_image.mpr ⟨(Q.erase x).erase y,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩⟩⟩
    · exact (erase_subset _ _).trans ((erase_subset _ _).trans l)
    · rw [card_erase_of_mem u,card_erase_of_mem xm,n]
    · rw [insert_erase u,insert_erase xm]
  ring

end FourierDim.Circuits
