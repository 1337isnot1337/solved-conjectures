import Conjectures.UlamOddViewCross
import Conjectures.UlamPairTier

namespace Ulam.Odd.Low
open Finset Function Real
open scoped Classical
noncomputable section

variable {d b n z : ℕ} {A R : System (Fin n)} {W : Finset (Fin n)}

/-- The cost of cutting the vertices and extracting a common extension threshold. -/
def price (d : ℕ) : ℕ := 2^(arity d)*216

theorem view_tier (a : Uniform (arity d) A) (pos : 0 < A.card)
    (cap : ∀ s : Finset (Fin n), s.card = d+1 → codegree A s ≤ b) :
    ∃ (z : ℕ) (W : Finset (Fin n)) (R : System (Fin n)),
      0 < z ∧ z ≤ b ∧ Uniform (d+1) R ∧ A.card ≤ price d*z^2*R.card ∧
        ∀ e ∈ R, e ⊆ W ∧ z ≤ (outside A W e).card := by
  obtain ⟨W,B,_,c,f⟩ := view_cross a
  let J := W.powersetCard (d+1)
  let T e := (outside A W e).image (e ∪ ·)
  let H (i) := J.filter fun e => i+1 ≤ (outside A W e).card
  have u : B ⊆ J.biUnion T := by
    intro e he
    obtain ⟨a,ha,v,hv,k⟩ := f e he
    exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨v,hv,k.symm⟩⟩
  have bound (e) (he : e ∈ J) : (outside A W e).card ≤ b := by
    have sub : outside A W e ⊆ around A e := fun _ h => (out_mem.mp h).1 |> mem_around.mpr
    refine (card_le_card sub).trans ?_
    rw [around_card]
    exact cap _ (mem_powersetCard.mp he).2
  have m : B.card ≤ ∑ i ∈ range b, (H i).card := by
    have eq : (∑ i ∈ range b, (H i).card) = ∑ e ∈ J, (outside A W e).card := by
      simp only [H,card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [← card_filter]
      have g : (range b).filter (fun i => i+1 ≤ (outside A W e).card) =
          range (outside A W e).card := by
        ext i
        simp only [mem_filter,mem_range]
        have := bound _ he
        omega
      rw [g,card_range]
    rw [eq]
    exact ((card_le_card u).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)
  have v : 0 < B.card := Nat.pos_of_mul_pos_left (pos.trans_le c)
  obtain ⟨i,h,g⟩ := Pairs.tier (fun i => (H i).card) v
    (m.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 54)))
  refine ⟨i+1,W,H i,by omega,mem_range.mp h,?_,?_,?_⟩
  · exact fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  · refine c.trans ((Nat.mul_le_mul_left _ g).trans_eq ?_)
    unfold price
    ring
  intro e he
  exact ⟨(mem_powersetCard.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩

end
end Ulam.Odd.Low
