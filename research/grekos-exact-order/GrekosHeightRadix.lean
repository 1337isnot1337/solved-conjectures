import GrekosHeightAnchor

/-!
# Signed digits and stability of the comparison tests
-/

namespace GrekosHeight
open Finset

/-- Sum of the positive powers through B^d. -/
def powers (B : ℤ) (d : ℕ) := ∑ j ∈ range d, B^(j+1)

/-- Signed digits of any anchored lift. Use signed tops and digit
increments for the two directions. An unselected positive digit has
increment zero and therefore contribution minus the scaled weight. -/
theorem anchor_expansion {m C : ℕ} {s : Scale m C} (r : Resolution s)
    (B : ℤ) (d : ℕ) (leading : r.W = B*B^(d+1)) (weight : r.Y = powers B (d+1))
    (z : Anchor) (t : ℤ) (v : ℕ → ℤ) :
    z.val r + t*B^(d+1) + ∑ j ∈ range (d+1), v j * B^j =
      (B*z.J - z.α + t)*B^(d+1) +
        ∑ j ∈ range (d+1), ((if j = 0 then z.ε else -z.α) + v j) * B^j := by
  have eq : (∑ j ∈ range (d+1), (if j = 0 then z.ε else -z.α)*B^j) =
      z.ε - z.α*powers B d := by
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_zero, mul_one, ← mul_sum, powers]
    ring
  have finalPow : powers B (d+1) = powers B d + B^(d+1) := sum_range_succ _ _
  simp only [Anchor.val, leading, weight, finalPow, add_mul, sum_add_distrib, eq]
  ring

private theorem signed_test {a X e : ℤ} (small : |e| < X) :
    0 < a*X+e ↔ 0 < a ∨ (a = 0 ∧ 0 < e) := by
  have xp := (abs_nonneg e).trans small.le
  obtain ⟨lo,hi⟩ := abs_lt.mp small
  rcases lt_trichotomy a 0 with neg | zero | pos
  · have h := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) xp
    rw [neg_one_mul] at h
    omega
  · rw [zero, zero_mul]; omega
  have h := le_mul_of_one_le_left xp (show 1 ≤ a by omega)
  omega

private theorem geometric (B : ℤ) (d : ℕ) (large : 2 ≤ B) :
    (d : ℤ) ≤ powers B d ∧ (B-1)*powers B d = B^(d+1)-B := by
  unfold powers
  constructor
  · have h : (∑ _ ∈ range d, (1 : ℤ)) ≤ ∑ j ∈ range d, B^(j+1) :=
      sum_le_sum fun _ _ => one_le_pow₀ (by omega)
    simpa using h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ B (d+1)]
    ring

private theorem fixed_test (B a c e : ℤ) (d : ℕ) (large : 2 ≤ B)
    (small : 10*|c| < B) (late : |e| < d) :
    0 < a*B^(d+1) - c*powers B d + e ↔
      0 < a ∨ (a = 0 ∧ (c < 0 ∨ (c = 0 ∧ 0 < e))) := by
  obtain ⟨lo,eq⟩ := geometric B d large
  have pos := (Int.natCast_nonneg d).trans lo
  have cap := mul_le_mul_of_nonneg_right (show |c|+1 ≤ B-1 by omega) pos
  rw [add_mul, one_mul, eq] at cap
  have bound : |(-c)*powers B d + e| < B^(d+1) := by
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_neg, abs_of_nonneg pos]
    omega
  rw [sub_eq_add_neg, add_assoc, ← neg_mul, signed_test bound, signed_test (late.trans_le lo)]
  omega

/-- A single threshold works for every member of a finite family of
comparison tests. Negated tests can be included to detect equality. -/
theorem stable_tests {ι : Type*} [Fintype ι] (B : ℤ) (a c e : ι → ℤ) (large : 2 ≤ B)
    (small : ∀ i, 10*|c i| < B) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ i,
      0 < a i * B^(d+1) - c i * powers B d + e i ↔
        0 < a i ∨ (a i = 0 ∧ (c i < 0 ∨ (c i = 0 ∧ 0 < e i))) := by
  refine ⟨(∑ i, (e i).natAbs)+1,fun d hd i => fixed_test _ _ _ _ _ large (small i) ?_⟩
  have h : (e i).natAbs ≤ ∑ j, (e j).natAbs :=
    single_le_sum (f := fun j => (e j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [abs_lt]
  omega

end GrekosHeight
