import Conjectures.FourierEdgesDegree

/-! Deleting a vertex loses at most twice its outgoing degree, including
all multiplicities of the labels. -/

namespace FourierDim.Edges
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {S X : Finset G} {s : ℝ} {e : Quad G}

def cut (S : Finset G) (s : ℝ) (X : Finset G) :=
  (edges S s).filter fun e => e.1 ∈ X ∧ e.2.1 ∈ X

theorem mem_cut : e ∈ cut S s X ↔ e ∈ edges S s ∧ e.1 ∈ X ∧ e.2.1 ∈ X := mem_filter

theorem cut_sub : cut S s X ⊆ edges S s := filter_subset _ _

theorem cut_full (S : Finset G) (s : ℝ) : cut S s S = edges S s := by
  refine Subset.antisymm cut_sub ?_
  rintro ⟨a,b,x,y⟩ h
  exact mem_cut.mpr ⟨h,(mem_edges.mp h).1,(mem_edges.mp h).2.1⟩

variable [Module (ZMod 2) G]

theorem cut_turn (h : e ∈ cut S s X) : turn e ∈ cut S s X := by
  obtain ⟨he,h₁,h₂⟩ := mem_cut.mp h
  exact mem_cut.mpr ⟨reverse he,h₂,h₁⟩

theorem cut_delete (S X : Finset G) (s : ℝ) (u : G) :
    (cut S s X).card ≤ (cut S s (X.erase u)).card + 2*(row (cut S s X) u).card := by
  let T := row (cut S s X) u
  have sub : cut S s X ⊆ cut S s (X.erase u) ∪ (T ∪ T.image turn) := by
    intro e he
    by_cases h₁ : e.1 = u
    · exact mem_union_right _ (mem_union_left _ (mem_row.mpr ⟨he,h₁⟩))
    by_cases h₂ : e.2.1 = u
    · exact mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨turn e,mem_row.mpr ⟨cut_turn he,h₂⟩,rfl⟩))
    obtain ⟨h,hu,hv⟩ := mem_cut.mp he
    exact mem_union_left _ (mem_cut.mpr ⟨h,mem_erase.mpr ⟨h₁,hu⟩,mem_erase.mpr ⟨h₂,hv⟩⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) _))

end
end FourierDim.Edges
