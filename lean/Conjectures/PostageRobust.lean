import Conjectures.PostageSeating
import Conjectures.PostageExceptions

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


theorem good (hh : 0 < h) (hn : 0 < n) (ω : G.Ω) {F : G.Edge → Fin (s^h)} (hf : G.Assigned ω s F)
    (k : ℕ) (hk : k ≤ n*G.b^h) (he : k ∉ exceptions h n (G.b^h) (G.missing s ω)) :
    Good (G.board ω F) s k := by
  have hu := G.lower_U
  have ha : k/n < G.U := by
    have hm := remainder_large hn hk he
    have hl := Nat.div_add_mod k n
    have hx : n*(k/n) < k := by omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hn) (lt_of_lt_of_le hx (hk.trans hu))
  let a : Fin G.U := ⟨k/n,ha⟩
  refine ⟨a,?_⟩
  intro z h₁ h₂ l hl
  obtain ⟨i,hi,hz,hb⟩ := corridor hn hk hu he z h₁ h₂
  obtain ⟨e,⟨hc,hp⟩,hv⟩ := hf i hi ⟨l,hl⟩
  have hval : G.value ω e = i.val := congrArg Fin.val hp
  have hbucket : G.bucket ω e = a.val := by rw [bucket,hval,hb]
  refine ⟨G.vertex e,G.fits ω F a hc hbucket,?_,?_⟩
  · intro j
    simp only [board,G.found ω a hc hbucket,hv]
  change (∑ j, G.mark ω (G.vertex e j)) = z
  rw [G.sum_mark,hval,hz]

end
end Postage.Place.Stage
