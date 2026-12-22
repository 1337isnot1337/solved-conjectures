import Conjectures.UlamClique

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

def Witness (n m u : ℕ) : Prop :=
  ∃ H : Fin 2 → System (Fin n), Inputs H m ∧ ∀ F, Piece H F → F.card ≤ u

theorem thin {A B : System (Fin n)} (ta : Triple A) (tb : Triple B)
    (ha : m ≤ A.card) (hb : m ≤ B.card)
    (bound : ∀ F : System (Fin n), ∀ p q : Equiv.Perm (Fin n),
      (∀ e ∈ F, e.map p.toEmbedding ∈ A) →
      (∀ e ∈ F, e.map q.toEmbedding ∈ B) → F.card ≤ u) :
    Witness n m u := by
  obtain ⟨A',a,c⟩ := exists_subset_card_eq ha
  obtain ⟨B',b,f⟩ := exists_subset_card_eq hb
  let H : Fin 2 → System (Fin n) := ![A',B']
  refine ⟨H,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨fun _ h => ta _ (a h),c⟩
    exact ⟨fun _ h => tb _ (b h),f⟩
  · intro F h
    obtain ⟨p,hp⟩ := h 0
    obtain ⟨q,hq⟩ := h 1
    exact bound F p q (fun _ he => a (hp _ he)) (fun _ he => b (hq _ he))

theorem thin_block {b : ℕ} (room : 3*b*a ≤ n) (enough : m ≤ b*a^3) :
    ∃ f : Fin 3 × (Fin b × Fin a) ↪ Fin n, Triple (family f block) ∧ m ≤ (family f block).card := by
  have size : Fintype.card (Fin 3 × (Fin b × Fin a)) ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_assoc] using room
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le size
  obtain ⟨t,c⟩ := family_ok (f := f) block_inj
  refine ⟨f,t,?_⟩
  rw [c,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using enough

end Examples
end
end Ulam
