import Conjectures.FourierProjectLower

/-! Summing the nonvanishing bounds over the occupied classes. -/

namespace FourierDim.Project
open Finset
open scoped Classical
noncomputable section

theorem average_classes {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq Y] (T : Finset Y)
    (k : Y → ℕ) (A : X → Finset Y)
    (survive : ∀ y ∈ T, Fintype.card X ≤ k y * (univ.filter fun x => y ∈ A x).card) :
    ∃ x, T.card^2 ≤ (∑ y ∈ T, k y) * (A x).card := by
  let n := Fintype.card X
  let b := fun y => (univ.filter fun x => y ∈ A x).card
  obtain ⟨x,_,best⟩ := exists_max_image univ (fun x => (A x).card) univ_nonempty
  have count : ∑ y ∈ T, b y ≤ n * (A x).card := calc
    _ = ∑ y ∈ T, ∑ z, if y ∈ A z then 1 else 0 := by simp only [sum_boole,b,Nat.cast_id]
    _ = ∑ z, (T.filter fun y => y ∈ A z).card := by rw [sum_comm]; simp only [sum_boole,Nat.cast_id]
    _ ≤ ∑ _z : X, (A x).card := by
      refine sum_le_sum fun z hz => le_trans (card_le_card ?_) (best z hz)
      exact fun y hy => (mem_filter.mp hy).2
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ]
  refine ⟨x,?_⟩
  have pos : 0 < n := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
  calc
    _ = (∑ _ ∈ T, n)^2 := by rw [sum_const,smul_eq_mul,mul_pow]
    _ ≤ (∑ y ∈ T, k y) * ∑ y ∈ T, b y * n := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul T (fun _ _ => Nat.zero_le _)
        (fun _ _ => Nat.zero_le _) ?_
      intro y hy
      rw [sq,← mul_assoc]
      exact Nat.mul_le_mul_right _ (survive y hy)
    _ ≤ (∑ y ∈ T, k y) * (n * (A x).card * n) := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ count)
    _ = _ := by ring

end
end FourierDim.Project
