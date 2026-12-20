import Conjectures.UlamClique
import Conjectures.UlamStarExample

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples

theorem three_finite (ha : 0 < a) (hn : 3*a^2 ≤ n) :
    ∃ H : Fin 3 → System (Fin n), Inputs H (a^4) ∧
      ∀ F, Piece H F → F.card ≤ 3*a := by
  let _ : NeZero a := ⟨ha.ne'⟩
  have room : Fintype.card (Fin 3 × (Fin a × Fin a)) ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using hn
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le room
  let z : Fin a × Fin a := 0
  let H : Fin 3 → System (Fin n) :=
    ![family f (fixed z), family f block, family f cyclic]
  have ok : Inputs H (a^4) := by
    have r : Fintype.card ((Fin a × Fin a) × (Fin a × Fin a)) = a^4 := by
      simp only [Fintype.card_prod,Fintype.card_fin]
      ring
    have s : Fintype.card (Fin a × Fin a × Fin a × Fin a) = a^4 := by
      simp only [Fintype.card_prod,Fintype.card_fin]
      ring
    intro i
    fin_cases i
    · rw [← r]
      exact family_ok (fixed_inj z)
    · rw [← s]
      exact family_ok block_inj
    · rw [← r]
      exact family_ok cyclic_inj
  refine ⟨H,ok,?_⟩
  intro F h
  obtain ⟨p,hp⟩ := h 0
  obtain ⟨q,hq⟩ := h 1
  obtain ⟨t,ht⟩ := h 2
  obtain ⟨v,hv⟩ := common_point (f := f) (x := z) p hp
  obtain ⟨S,hs,r⟩ := confined (f := f) q hv hq
  rw [Fintype.card_fin] at hs
  exact (linear_count (f := f) (h.triple (by omega) ok) hv r t ht).trans hs

end Examples
end
end Ulam
