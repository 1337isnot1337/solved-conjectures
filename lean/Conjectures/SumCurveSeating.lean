import Conjectures.SumCurveLiftWitness
import Conjectures.PostagePlaces

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Postage.Place.Stage

variable {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage true h n m S T X)

theorem good_on (hh : 0 < h) (hn : 0 < n) (ω : G.Ω) {F : G.Edge → Fin (s^h)} (hf : G.Assigned ω s F)
    (k : ℕ) (hk : k ≤ n*G.b^h) (he : k ∉ exceptions h n (G.b^h) (G.missing s ω)) :
    Lifting.GoodOn (G.board ω F) s (fun v => ∃ p, ∀ i, (v i).1.1 = G.P.team p i) k := by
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
  refine ⟨G.vertex e,G.fits ω F a hc hbucket,?_,?_,⟨e.1,fun _ => rfl⟩⟩
  · intro j
    simp only [board,G.found ω a hc hbucket,hv]
  change (∑ j, G.mark ω (G.vertex e j)) = z
  rw [G.sum_mark,hval,hz]

def errors (Q : ℕ) := 16 + 80 * (Q+1)^2

theorem omitted (hb : 0 < b) (P : ℕ) (hp : P ≤ 2*u^2)
    {U : ℕ} {B : Finset (Fin U)} (hd : B.card ≤ 10*(Q+1)^2*b^2) :
    (exceptions 2 n (b^2) B).card * P ≤ errors Q * (b*u)^2 := by
  have ht : (exceptions 2 n (b^2) B).card ≤ (8 + 40*(Q+1)^2)*b^2 := by
    apply (exceptions_count _ _ _ _).trans
    have hz := pow_pos hb 2
    rw [mul_assoc 10] at hd
    rw [add_mul 8,mul_assoc 40]
    omega
  exact (Nat.mul_le_mul ht hp).trans_eq (by unfold errors;ring)

end
end SumCurve
