import Conjectures.UlamLinkExample
import Conjectures.UlamClique

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem two_finite {b : ℕ} (hn : 0 < n) (hs : 3*a ≤ n) (room : 3*b*a ≤ n)
    (hu : 0 < u) (ht : 0 < (n-1).choose 2) (hm : 2*(b*a^3) ≤ (n-1).choose 2)
    (space : (n:ℝ)^(3*a) < exp u)
    (mean : 9*(3*(a:ℝ))^2*(2*(b*a^3)/((n-1).choose 2:ℝ)) ≤ u) :
    ∃ H : Fin 2 → System (Fin n), Inputs H (b*a^3) ∧
      ∀ F, Piece H F → F.card ≤ u := by
  let v : Fin n := ⟨0,hn⟩
  obtain ⟨A,ta,sa,hA,h⟩ := random_link v hs hu ht hm space
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using mean)
  have size : Fintype.card (Fin 3 × (Fin b × Fin a)) ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_assoc] using room
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le size
  let H : Fin 2 → System (Fin n) := ![A,family f block]
  have ok : Inputs H (b*a^3) := by
    intro i
    fin_cases i
    · exact ⟨ta,sa⟩
    · have r : Fintype.card (Fin b × Fin a × Fin a × Fin a) = b*a^3 := by
        simp only [Fintype.card_prod,Fintype.card_fin]
        ring
      rw [← r]
      exact family_ok block_inj
  refine ⟨H,ok,?_⟩
  intro F hF
  obtain ⟨p,hp⟩ := hF 0
  obtain ⟨z,hz⟩ := hF 1
  have key (e) (he : e ∈ F) : p.symm v ∈ e := by
    obtain ⟨x,hx,hx'⟩ := mem_map.mp (hA _ (hp _ he))
    rw [← hx']
    simpa using hx
  obtain ⟨S,t,s⟩ := confined (f := f) z key hz
  have M : (S.map p.toEmbedding).card ≤ 3*a := by simpa only [card_map,Fintype.card_fin] using t
  let l (e : Finset (Fin n)) := e.map p.toEmbedding
  have sub : F.image l ⊆ A := image_subset_iff.mpr hp
  have r : (F.image l).card ≤ u := by
    refine h _ M _ sub ?_
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact Finset.map_subset_map.mpr (s x hx)
  rw [card_image_of_injective _ (Finset.map_injective p.toEmbedding)] at r
  exact r

end Examples
end
end Ulam
