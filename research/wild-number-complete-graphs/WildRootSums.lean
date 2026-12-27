import WildRootLocal
import WildRootMoments
import WildRootPairs
import WildRootSubcubic

/-! # Two estimates for the number of rainbow five-sets through a point

Count four-sets by the number of supported faces. Combining two bounds
for the mixed moment gives weight to both the three- and four-face terms.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V)

private theorem choose_counts (q : ℕ) (h : q ≤ 4) :
    (if q = 0 then 1 else 0) + q + q.choose 3 =
        1 + q.choose 2 + (if q = 4 then 1 else 0) ∧
    3 * q.choose 3 + (if q = 2 then 1 else 0) =
        q.choose 2 + 6 * (if q = 4 then 1 else 0) ∧
    (if q = 3 then 1 else 0) + 4 * (if q = 4 then 1 else 0) = q.choose 3 := by
  have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases cases with (rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem counts (nv : Fintype.card V = 16) :
    count F z 0 + (∑ Q ∈ (pool z).powersetCard 4, (faces F z Q).card) + triangles F z =
        1365 + (∑ Q ∈ (pool z).powersetCard 4, (faces F z Q).card.choose 2) + count F z 4 ∧
    3 * triangles F z + count F z 2 =
        (∑ Q ∈ (pool z).powersetCard 4, (faces F z Q).card.choose 2) + 6 * count F z 4 ∧
    count F z 3 + 4 * count F z 4 = triangles F z := by
  have four (Q) (hQ : Q ∈ (pool z).powersetCard 4) : (faces F z Q).card ≤ 4 := by
    refine (card_filter_le ..).trans ?_
    rw [card_powersetCard, (mem_powersetCard.mp hQ).2]
    decide
  have card : (1365 : ℕ) = ∑ _ ∈ (pool z).powersetCard 4, 1 := by
    rw [sum_const, Nat.nsmul_eq_mul, card_powersetCard, pool_size z nv]
    decide
  rw [← triangles_eq F z, card]
  simp only [count, card_filter, mul_sum, ← sum_add_distrib]
  exact ⟨sum_congr rfl fun Q h => (choose_counts _ (four Q h)).1,
    sum_congr rfl fun Q h => (choose_counts _ (four Q h)).2.1,
    sum_congr rfl fun Q h => (choose_counts _ (four Q h)).2.2⟩

private def overlap : ℕ :=
  ∑ Q ∈ (pool z).powersetCard 4, if 0 < (faces F z Q).card then (F.doubles Q).card else 0

private theorem uncovered :
    count F z 0 + overlap F z ≤
      clear F z 0 + ∑ Q ∈ (pool z).powersetCard 4, (F.doubles Q).card := by
  simp only [count, clear, card_filter, overlap, ← sum_add_distrib]
  refine sum_le_sum fun Q _ => ?_
  split_ifs <;> omega

private theorem cost_one :
    (∑ Q ∈ (pool z).powersetCard 4, occ F z Q * (F.doubles Q).card) + clear F z 4 ≤
      3 * overlap F z + count F z 4 := by
  simp only [count, clear, card_filter, overlap, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun Q h => ?_
  have fee := (local_bound F z h).1
  split_ifs at fee ⊢ <;> omega

private theorem cost_two :
    (∑ Q ∈ (pool z).powersetCard 4, occ F z Q * (F.doubles Q).card) +
        clear F z 3 + 2 * clear F z 4 + (∑ Q ∈ (pool z).powersetCard 4, (faces F z Q).card) ≤
      2 * overlap F z + count F z 3 + 2 * count F z 4 +
        (∑ Q ∈ (pool z).powersetCard 4, occ F z Q) := by
  simp only [count, clear, card_filter, overlap, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun Q h => ?_
  have fee := (local_bound F z h).2
  have le := faces_le F z (Q := Q)
  split_ifs at fee ⊢ <;> omega

/-- Keep the second binomial moment explicit until the last step. -/
theorem weighted (nv : Fintype.card V = 16) :
    ∃ P : ℕ, 315 ≤ P + 6 * reps F z ∧
    3 * triangles F z + count F z 2 = P + 6 * count F z 4 ∧
    210 + 21 * reps F z + count F z 2 + clear F z 4 ≤
      3 * clear F z 0 + 4 * count F z 4 ∧
    7 * P + 2 * count F z 4 + 60 * reps F z + 2 * count F z 2 +
        3 * clear F z 3 + 7 * clear F z 4 ≤
      9 * clear F z 0 + 6 * triangles F z + 1050 := by
  classical
  obtain ⟨v,hv,h,q⟩ := moments F z nv
  obtain ⟨zero,t,f⟩ := counts F z nv
  have p := pairs F z nv
  have free := uncovered F z
  have one := cost_one F z
  have two := cost_two F z
  exact ⟨_, p, t, by omega, by omega⟩

end WildFour.Factorization.Rooted
