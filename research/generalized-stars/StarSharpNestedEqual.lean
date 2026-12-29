import StarSharpNestedBase

/-!
# Equality in the shift-one bound for nested selections

Assume each row has at least q columns. Give each incidence in a
column of degree D weight 2/D, as in the reciprocal-degree argument
of StarExtraRows. Every row contributes at least one unit and a row
longer than q contributes strictly more.
-/

namespace Stars.Extras.Sharp
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    {I : Finset V} {X : Finset ι} {C : ι → Finset V}

/-- With two rows per column, every row has the minimum allowed size. -/
theorem nested_equal {q : ℕ} (hq : 0 < q) (fail : ¬ NestedRows I X C q 1)
    (eq : X.card = 2*I.card) (rows : ∀ i ∈ X, q ≤ (I \ C i).card) :
    ∀ i ∈ X, (I \ C i).card = q := by
  let D (x : V) := (X.filter fun j => x ∉ C j).card
  let w (x : V) : ℚ := 2 / (D x : ℚ)
  let W (i : ι) := ∑ x ∈ I, if x ∉ C i then w x else 0
  have row (i : ι) (hi : i ∈ X) : 1 ≤ W i ∧ (q < (I \ C i).card → 1 < W i) := by
    let k := (I \ C i).card
    have low : q ≤ k := rows i hi
    have pos : (0 : ℚ) < k := Nat.cast_pos.mpr (hq.trans_le low)
    have inc (x : V) (hx : x ∈ I \ C i) :
        1 / (k : ℚ) ≤ w x ∧ (q < k → 1 / (k : ℚ) < w x) := by
      have col : i ∈ X.filter fun j => x ∉ C j := mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩
      have pd : (0 : ℚ) < D x := Nat.cast_pos.mpr (card_pos.mpr ⟨i, col⟩)
      have cap := nested_base ((nested_rules C q).column (j := 0) fail hi hx)
      have dc := card_erase_add_one col
      have dk := card_erase_add_one hx
      have le : D x ≤ 2 * k := by unfold D; omega
      have lt : q < k → D x < 2 * k := by unfold D; omega
      unfold w
      rw [div_le_div_iff₀ pos pd, div_lt_div_iff₀ pos pd, one_mul]
      exact ⟨by exact_mod_cast le, fun h => by exact_mod_cast lt h⟩
    have one : (1 : ℚ) = ∑ _x ∈ I \ C i, 1 / (k : ℚ) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact (div_self pos.ne').symm
    unfold W
    rw [← sum_filter, filter_notMem_eq_sdiff, one]
    exact ⟨sum_le_sum fun x hx => (inc x hx).1, fun h =>
      sum_lt_sum_of_nonempty (card_pos.mp (hq.trans_le low)) fun x hx => (inc x hx).2 h⟩
  have total : ∑ i ∈ X, W i ≤ ∑ _i ∈ X, (1 : ℚ) := by
    unfold W
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ I, (2 : ℚ) := by
        refine sum_le_sum fun x _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        change (D x : ℚ) * (2 / (D x : ℚ)) ≤ 2
        by_cases zero : (D x : ℚ) = 0
        · simp [zero]
        rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ zero]
      _ = _ := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
        exact_mod_cast eq.symm
  intro i hi
  refine le_antisymm (le_of_not_gt fun long => total.not_gt ?_) (rows i hi)
  exact sum_lt_sum (fun j hj => (row j hj).1) ⟨i, hi, (row i hi).2 long⟩

end Stars.Extras.Sharp
