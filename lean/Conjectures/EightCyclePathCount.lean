import Conjectures.EightCyclePathBranch

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

theorem ends_card (G : SimpleGraph X) (A B : Finset X) (x : X) :
    (ends G A B x).card = ∑ q ∈ (nbr G B x).offDiag,
      (singles G A B x q.1).card * (singles G A B x q.2).card := by
  let sets (q : X × X) := singles G A B x q.1 ×ˢ singles G A B x q.2
  have d : (↑(nbr G B x).offDiag : Set (X × X)).PairwiseDisjoint sets := by
    intro p hp q _ ne
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hp
    apply disjoint_left.mpr
    intro y ha hb
    obtain ⟨u,v⟩ := mem_product.mp ha
    obtain ⟨w,z⟩ := mem_product.mp hb
    exact ne (Prod.ext (unique_middle hi u w) (unique_middle hj v z))
  unfold ends
  rw [card_biUnion d]
  simp only [sets,card_product]

theorem pairs_size (hd : 4 ≤ δ) (deg : δ ≤ (B.card:ℝ)) :
    δ^2/2 ≤ (B.offDiag.card:ℝ) := by
  have hp : 0 < B.card := (Nat.cast_pos (α:=ℝ)).mp (by linarith)
  have le : B.card ≤ B.card * B.card := by
    simpa using Nat.mul_le_mul_left B.card (show 1 ≤ B.card from hp)
  rw [offDiag_card,Nat.cast_sub le,Nat.cast_mul]
  nlinarith [sq_nonneg ((B.card:ℝ)-δ)]

theorem fork_count (s : Sides G A B δ) (hd : 4 ≤ δ) (hx : x ∈ A)
    (few : ∀ y ∈ nbr G B x, ((repeats G A B x y).card:ℝ) < δ/4) :
    δ^4/8 ≤ ((ends G A B x).card:ℝ) := by
  have each (q : X × X) (hq : q ∈ (nbr G B x).offDiag) :
      δ/2*(δ/2) ≤ (((singles G A B x q.1).card * (singles G A B x q.2).card:ℕ):ℝ) := by
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hq
    rw [Nat.cast_mul]
    exact mul_le_mul (many s hd hx hi (few _ hi)) (many s hd hx hj (few _ hj))
      (by linarith) (by positivity)
  rw [ends_card,Nat.cast_sum]
  apply le_trans _ (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul]
  have h : 0 ≤ δ := by linarith
  convert mul_le_mul_of_nonneg_right (pairs_size hd (B:=nbr G B x) (s.left _ hx))
    (show 0 ≤ δ/2*(δ/2) by positivity) using 1
  ring

end Path
end
end EightCycle
