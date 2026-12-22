import Conjectures.UlamThinExample
import Conjectures.UlamLinkTail

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem small {b : ℕ} {d : ℝ} (hn : 0 < n) (hs : 3*a ≤ n) (room : 3*b*a ≤ n)
    (enough : m ≤ b*a^3) (hu : 0 < u) (ht : 0 < (n-1).choose 2)
    (hm : 2*m ≤ (n-1).choose 2) (space : (n:ℝ)^(3*a) < exp (u*d))
    (mean : 3*(3*(a:ℝ))^2*(2*m/((n-1).choose 2:ℝ))*exp d ≤ u) :
    Witness n m u := by
  let v : Fin n := ⟨0,hn⟩
  obtain ⟨A,ta,sa,hA,h⟩ := link_tail v hs hu ht hm space
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using mean)
  obtain ⟨f,tb,mb⟩ := thin_block room enough
  refine thin ta tb sa.ge mb ?_
  intro F p q hp hq
  have key (e) (he : e ∈ F) : p.symm v ∈ e := by
    obtain ⟨x,hx,hx'⟩ := mem_map.mp (hA _ (hp _ he))
    rw [← hx']
    simpa using hx
  obtain ⟨S,t,s⟩ := confined q key hq
  have z : (S.map p.toEmbedding).card ≤ 3*a := by simpa only [card_map,Fintype.card_fin] using t
  let l (e : Finset (Fin n)) := e.map p.toEmbedding
  have sub : F.image l ⊆ A := image_subset_iff.mpr hp
  have r : (F.image l).card ≤ u := by
    refine h _ z _ sub ?_
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact Finset.map_subset_map.mpr (s x hx)
  rw [card_image_of_injective _ (Finset.map_injective p.toEmbedding)] at r
  exact r

end Examples
end
end Ulam
