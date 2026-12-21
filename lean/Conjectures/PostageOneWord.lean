import Conjectures.PostageHighShift
import Conjectures.PostagePulses
import Conjectures.PostageAverage

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable [Fintype T]
  {G : Stage pos h n m S T X} {e : G.Edge} {c : Scenario h n (T × Fin m)}

theorem word_bound (hv : G.Valid e c) (x : Joint.Words c.1 X) :
    num (G.Happened e c x) * G.A.q^(c.1.card-1) ≤ Fintype.card G.Ω := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < c.1.card from lt_of_lt_of_le (by decide) hv.1.many)
  obtain ⟨τ,hτ⟩ := pulses hv.1 ha G.HighDigit
  have hc : Fintype.card (↥(c.1.erase a) → G.HighDigit) = G.A.q^(c.1.card-1) := by
    simp only [Fintype.card_fun,Fintype.card_coe,card_erase_of_mem ha,HighDigit,ZMod.card]
  conv_lhs => rhs; rw [← hc]
  apply shift_bound (fun z => ((0,τ z) : G.Ω))
  intro ω i j hi hj
  have he := force_word hv ω _ _ (hτ i).1 (hτ j).1 hi hj ha (hτ i).2.1 (hτ j).2.1
  funext b
  rw [← (hτ i).2.2 b,← (hτ j).2.2 b]
  exact he _ (mem_erase.mp b.property).2

omit [Fintype T] in
theorem word_space (hv : G.Valid e c) :
    Fintype.card (Joint.Words c.1 X) ≤ G.A.q^(c.1.card-1) := by
  unfold Joint.Words
  rw [Fintype.card_fun,hv.1.card,pow_mul]
  exact Nat.pow_le_pow_left G.A.size _

theorem scenario_bound (hv : G.Valid e c) (hs : Joint.Shrink c.1 G.A k) :
    k * num (fun ω => G.Possible e ω c) ≤ Fintype.card G.Ω := by
  obtain ⟨L,hr,hc⟩ := hs
  have hw (ω : G.Ω) (he : G.Possible e ω c) :
      ∃ y ∈ L, G.Happened e c y ω := by
    obtain ⟨x,hx⟩ := he.2
    obtain ⟨y,hy,z,hz⟩ := hr x
    exact ⟨y,hy,G.replace_word hx hz⟩
  have hu := union_cost L (fun ω y => G.Happened e c y ω) hw
    (fun y _ => by rw [mul_comm];exact word_bound hv y)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos G.A.positive (c.1.card-1))
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left k hu).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (hc.trans (word_space hv))

end
end Postage.Place.Stage
