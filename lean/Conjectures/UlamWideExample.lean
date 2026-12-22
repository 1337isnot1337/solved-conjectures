import Conjectures.UlamCenterCover

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem wide {b h g : ℕ} (fit : 3*b ≤ n) (hb : h ≤ b) (hm : m ≤ h*b^2)
    (room : 3*g*a ≤ n) (enough : m ≤ g*a^3) : Witness n m (h*(3*a)^2) := by
  obtain ⟨A,ta,c,S,hs,hit⟩ := center_cover fit hb
  obtain ⟨f,tb,mb⟩ := thin_block room enough
  refine thin ta tb (hm.trans_eq c.symm) mb ?_
  intro F p q hp hq
  let E (v : Fin n) := F.filter fun e => p.symm v ∈ e
  have sub : F ⊆ S.biUnion E := by
    intro e he
    obtain ⟨v,hv,u⟩ := hit _ (hp e he)
    obtain ⟨x,hx,rfl⟩ := mem_map.mp u
    exact mem_biUnion.mpr ⟨_,hv,mem_filter.mpr ⟨he,by simpa using hx⟩⟩
  have cost (v) : (E v).card ≤ (3*a)^2 :=
    star_in_block (p.symm v) q (fun e he => hq e (mem_filter.mp he).1)
      (fun _ he => (mem_filter.mp he).2)
  refine (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum fun v _ => cost v).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

end Examples
end
end Ulam
