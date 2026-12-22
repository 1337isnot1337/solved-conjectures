import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}

abbrev System (V : Type) := Finset (Finset V)

def Triple (S : System V) := ∀ e ∈ S, e.card = 3

def Inputs (H : Fin k → System V) (m : ℕ) :=
  ∀ i, Triple (H i) ∧ (H i).card = m

def Piece (H : Fin k → System V) (F : System V) :=
  ∀ i, ∃ p : Equiv.Perm V, ∀ e ∈ F, e.map p.toEmbedding ∈ H i

variable {H : Fin k → System V} {F : System V}

theorem Piece.card_le (p : Piece H F) (i : Fin k) : F.card ≤ (H i).card := by
  obtain ⟨q,hq⟩ := p i
  exact card_le_card_of_injOn (fun e => e.map q.toEmbedding) hq
    (Finset.map_injective q.toEmbedding).injOn

theorem Piece.triple (p : Piece H F) (hk : 0 < k) (h : Inputs H m) : Triple F := by
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨q,hq⟩ := p i
  exact fun e he => by simpa only [card_map] using (h i).1 _ (hq e he)

theorem Inputs.bound [Fintype V] (h : Inputs H m) (hk : 0 < k) :
    m ≤ (Fintype.card V).choose 3 := by
  let i : Fin k := ⟨0,hk⟩
  have l : H i ⊆ powersetCard 3 univ :=
    fun e he => mem_powersetCard.mpr ⟨subset_univ _,(h i).1 e he⟩
  simpa only [(h i).2,card_powersetCard,card_univ] using card_le_card l

end
end Ulam
