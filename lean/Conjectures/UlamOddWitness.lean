import Conjectures.UlamOddDefs

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

/-- Every collection through an h-set is supported on at most s vertices. -/
def Confined (A : System (Fin n)) (h s : ℕ) : Prop :=
  ∀ P : Finset (Fin n), P.card = h → ∃ J : Finset (Fin n), J.card ≤ s ∧
    ∀ e ∈ A, P ⊆ e → e ⊆ J

def Witness (d n m u : ℕ) : Prop :=
  ∃ H : Fin 2 → System (Fin n), Inputs d H m ∧ ∀ F, Piece H F → F.card ≤ u

theorem thin (ta : Uniform (arity d) A) (tb : Uniform (arity d) B)
    (ha : m ≤ A.card) (hb : m ≤ B.card)
    (bound : ∀ F : System (Fin n), ∀ p q : Equiv.Perm (Fin n),
      (∀ e ∈ F, e.map p.toEmbedding ∈ A) →
      (∀ e ∈ F, e.map q.toEmbedding ∈ B) → F.card ≤ u) :
    Witness d n m u := by
  obtain ⟨A',a,c⟩ := exists_subset_card_eq ha
  obtain ⟨B',b,f⟩ := exists_subset_card_eq hb
  let H : Fin 2 → System (Fin n) := ![A',B']
  refine ⟨H,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨fun _ he => ta _ (a he),c⟩
    exact ⟨fun _ he => tb _ (b he),f⟩
  · intro F h
    obtain ⟨p,hp⟩ := h 0
    obtain ⟨q,hq⟩ := h 1
    exact bound F p q (fun _ he => a (hp _ he)) (fun _ he => b (hq _ he))

theorem trivial_witness (d : ℕ) (hm : m ≤ n.choose (arity d)) : Witness d n m m := by
  obtain ⟨A,a,c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)).powersetCard (arity d))
    (n := m) (by simpa only [card_powersetCard,card_univ,Fintype.card_fin] using hm)
  have ta : Uniform (arity d) A := fun _ g => (mem_powersetCard.mp (a g)).2
  refine thin ta ta c.ge c.ge ?_
  intro F p q hp _
  have g : F.image (fun e => e.map p.toEmbedding) ⊆ A := image_subset_iff.mpr hp
  simpa only [card_image_of_injective _ (Finset.map_injective p.toEmbedding),c]
    using card_le_card g

end
end Ulam.Odd.Construction
