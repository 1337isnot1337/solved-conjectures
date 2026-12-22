import Conjectures.EightCycleQuadMax
import Conjectures.EightCycleQuadRealize
import Conjectures.EightCycleExact

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n : ℕ}

def AtMost (n m h : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X),
    Fintype.card X = n ∧ Bipartite G ∧ G.edgeFinset.card = m ∧
      ∀ H ≤ G, Ordinary H → H.edgeFinset.card ≤ h

theorem tune {j m : ℕ} {T : A → B → Prop}
    (ha : Fintype.card A * 3^j = (3^k)^4) (hb : Fintype.card B * 3^j = (3^k)^4)
    (hv : 4*(3^k)^4 ≤ n*3^j) (hm : 8*m ≤ n*3^k) (hh : 1 ≤ h)
    (dens : Fintype.card A * 3^k ≤ 2*(arcs T).card)
    (bound : ∀ S : A → B → Prop, (∀ ⦃a b⦄, S a b → T a b) → Closed S →
      (arcs S).card ≤ h) : AtMost n m h := by
  obtain ⟨G,bip,num,cap⟩ := realize hh bound
  have sz : Fintype.card (A ⊕ B) = 2*Fintype.card A := by
    have e := Nat.eq_of_mul_eq_mul_right (show 0 < 3^j by positivity) (ha.trans hb.symm)
    rw [Fintype.card_sum,e,two_mul]
  have big : 2*Fintype.card (A ⊕ B) ≤ n := by
    apply le_of_mul_le_mul_right _ (show 0 < 3^j by positivity)
    rw [sz,← mul_assoc, mul_assoc (2*2),ha]
    exact hv
  have nonzero : 0 < Fintype.card A * 3^j := ha.symm ▸ (by positivity : 0 < (3^k)^4)
  have hn : 0 < Fintype.card (A ⊕ B) := by
    rw [sz]
    exact Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_right nonzero)
  have ex : Example (Fintype.card (A ⊕ B)) (3^k) 4 h := by
    refine ⟨A ⊕ B,inferInstance,Fintype.card_pos_iff.mp hn,G,bip,le_rfl,?_,cap⟩
    rw [sz,num,mul_assoc]
    omega
  exact ex.exact big (by decide) hm

theorem size_cap {j : ℕ} (hk : 0 < k)
    (ha : Fintype.card A * 3^j = (3^k)^4) (hb : Fintype.card B * 3^j = (3^k)^4) :
    Fintype.card A + Fintype.card B ≤ 2^((80*k)/8) := by
  have le (n : ℕ) (e : n*3^j = (3^k)^4) : n ≤ (3^k)^4 :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans_eq e
  have lt : 2 ≤ (2:ℕ)^k := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) hk
  rw [show 80*k/8 = 10*k by omega,mul_comm 10, pow_mul]
  calc
    _ ≤ 2*(3^k)^4 := by rw [two_mul]; exact Nat.add_le_add (le _ ha) (le _ hb)
    _ ≤ (2^k)^2 * ((2^k)^2)^4 := by
      apply Nat.mul_le_mul
      · exact lt.trans (Nat.le_self_pow (by decide) _)
      apply Nat.pow_le_pow_left
      rw [← pow_mul,mul_comm k,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    _ = _ := by ring

end
end EightCycle.Quad
