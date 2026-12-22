import Conjectures.EightCyclePathCount

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

theorem through_total (G : SimpleGraph X) (A B : Finset X) :
    ∑ p ∈ A ×ˢ A, (through G A B p).card = ∑ x ∈ A, (ends G A B x).card := by
  calc
    _ = ∑ p ∈ A ×ˢ A, ∑ x ∈ A, if p ∈ ends G A B x then (1:ℕ) else 0 := by
      simp only [through,← sum_filter,sum_const,smul_eq_mul,mul_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have eq : (A ×ˢ A).filter (· ∈ ends G A B x) = ends G A B x := by
        ext p
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨endpoints h,h⟩⟩
      rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one]

theorem pick_endpoints [Fintype X] (s : Sides G A B δ) (hd : 4 ≤ δ)
    (few : ∀ x ∈ A, ∀ y ∈ nbr G B x, ((repeats G A B x y).card:ℝ) < δ/4) :
    ∃ p, δ^4 ≤ 8 * Fintype.card X * ((through G A B p).card:ℝ) := by
  let f := through G A B
  obtain ⟨p,_,best⟩ := exists_max_image (A ×ˢ A) (fun p => (f p).card)
    (s.live.product s.live)
  have high := sum_le_sum (fun x hx => fork_count s hd hx (few x hx))
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,← through_total] at high
  have bound : (∑ q ∈ A ×ˢ A, (f q).card) ≤ (A.card*A.card)*(f p).card := by
    refine (sum_le_sum best).trans ?_
    rw [sum_const,smul_eq_mul,card_product]
  have le := high.trans (Nat.cast_le.mpr bound)
  rw [Nat.cast_mul,Nat.cast_mul] at le
  have ha : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr s.live)
  refine ⟨p,?_⟩
  apply le_of_mul_le_mul_left _ ha
  have big := mul_le_mul_of_nonneg_right (size_bound A)
    (show 0 ≤ (A.card:ℝ)*(f p).card by positivity)
  change (A.card:ℝ)*δ^4 ≤ (A.card:ℝ)*(8*Fintype.card X*(f p).card)
  linarith only [le,big]

end Path
end
end EightCycle
