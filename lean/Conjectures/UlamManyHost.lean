import Conjectures.UlamClique
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

variable [DecidableEq V] [Fintype V]

theorem small_host (h : 3*a ≤ n) :
    ∃ (S : Finset (Fin n)) (B : System (Fin n)), S.card = 3*a ∧
      Triple B ∧ B.card = a^3 ∧ ∀ e ∈ B, e ⊆ S := by
  have t : Fintype.card (Fin 3 × (Fin 1 × Fin a)) ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_prod,Fintype.card_fin,one_mul]
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le t
  have b := family_ok (f := f) block_inj
  refine ⟨univ.image f,family f block,?_,b.1,?_,?_⟩
  · rw [card_image_of_injective _ f.injective,card_univ]
    simp only [Fintype.card_prod,Fintype.card_fin,one_mul]
  · rw [b.2]
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring
  · intro e he v hv
    obtain ⟨_,_,rfl⟩ := mem_image.mp he
    obtain ⟨_,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (mem_univ _)

abbrev Maps (k : ℕ) (S : Finset V) := Fin k → (↥S ↪ V)

theorem maps_count (S : Finset V) :
    Fintype.card (Maps k S) ≤ (Fintype.card V)^(S.card*k) := by
  have h : Fintype.card (↥S ↪ V) ≤ Fintype.card (↥S → V) :=
    Fintype.card_le_of_injective (fun e : ↥S ↪ V => (e : ↥S → V))
      (fun _ _ r => Embedding.ext fun i => congrFun r i)
  rw [Fintype.card_fun,Fintype.card_coe] at h
  change Fintype.card (Fin k → (↥S ↪ V)) ≤ _
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left h _

omit [Fintype V] [DecidableEq V] in
theorem extend_map (S : Finset V) :
    ∃ lift : (↥S ↪ V) → Equiv.Perm V, ∀ f v, lift f (v : ↥S).val = f v := by
  have h (f : ↥S ↪ V) := Equiv.Perm.exists_extending_pair (Subtype.val : ↥S → V)
    f Subtype.val_injective f.injective
  choose lift hp using h
  exact ⟨lift,hp⟩

end Examples
end
end Ulam
