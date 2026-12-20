import Conjectures.EightCycleBoundaryLayers

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

theorem weighted_bound (d : Degrees S t D) (d' : Degrees (flip S) t D) (s : Sparse S t)
    (size : (active (flip S)).card ≤ t^68) :
    ∑ p ∈ arcs S, (links S p.1).card * (links (flip S) p.2).card ≤
      128*(arcs S).card*(D*t^64) := by
  rw [weighted d d']
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    s (level S i) (level (flip S) j)
      ((card_le_card (filter_subset _ _)).trans size)))).trans ?_
  have h : ∑ i ∈ range (D*t^64), (level (flip S) i).card = (arcs S).card := by
    rw [sum_levels d',arcs_dual]
  simp only [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_range,h,sum_levels d]
  exact le_of_eq (by ring)

theorem opposite_count (g : Closed S) :
    (active S).card * (active (flip S)).card ≤ (arcs S).card +
      ∑ p ∈ arcs S, (links S p.1).card * (links (flip S) p.2).card := by
  let family (p : A × B) := links (flip S) p.2 ×ˢ links S p.1
  have sub : active S ×ˢ active (flip S) ⊆ arcs S ∪ (arcs S).biUnion family := by
    rintro ⟨x,c⟩ h
    obtain ⟨hx,hc⟩ := mem_product.mp h
    obtain ⟨b,e⟩ := active_iff.mp hx
    obtain ⟨z,p⟩ := active_iff.mp hc
    by_cases m : S x c
    · exact mem_union_left _ (arc_iff.mpr m)
    obtain ⟨u,w,l,j,r⟩ := g.step e p m
    exact mem_union_right _ (mem_biUnion.mpr ⟨(w,u),arc_iff.mpr j,
      mem_product.mpr ⟨link_iff.mpr l,link_iff.mpr r⟩⟩)
  rw [← card_product]
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (card_biUnion_le.trans ?_)))
  exact sum_le_sum fun p _ => by rw [show (family p).card = _ from card_product _ _,Nat.mul_comm]

end
end EightCycle.Boundary
