import Conjectures.EightCycleBoundaryLight

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

def high (S : A → B → Prop) (t : ℕ) (x : A) := near S t x ∩ heavy S t

def low (S : A → B → Prop) (t : ℕ) (x : A) :=
  (near S t x \ heavy S t).biUnion (near S t)

theorem high_count (hx : x ∈ light S t) : (high S t x).card ≤ 128*128 := by
  let F (b : B) := links (flip S) b ∩ heavy S t
  have sub : high S t x ⊆ (links S x \ marked S t).biUnion F := by
    intro y hy
    obtain ⟨hm,hh⟩ := mem_inter.mp hy
    obtain ⟨b,hb,hn⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨hn,hh⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (light_deg hx))))
  intro b hb
  obtain ⟨e,un⟩ := mem_sdiff.mp hb
  exact le_of_not_gt fun h => un (mem_union_right _ (mem_filter.mpr
    ⟨right_live (link_iff.mp e),h⟩))

theorem near_light (hx : x ∈ light S t) : (near S t x).card ≤ 128*t^12 :=
  (near_size _ _ _).trans (Nat.mul_le_mul_right _ (light_deg hx))

theorem low_count (hx : x ∈ light S t) : (low S t x).card ≤ 128*t^52 := by
  have bound (z : A) (hz : z ∈ near S t x \ heavy S t) :
      (near S t z).card ≤ t^28*t^12 := by
    refine (near_size _ _ _).trans (Nat.mul_le_mul_right _ ?_)
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨near_live hm,h⟩)
  have le := card_biUnion_le_card_mul _ _ _ bound
  exact le.trans ((Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans
    (near_light hx))).trans_eq (by ring))

end
end EightCycle.Boundary
