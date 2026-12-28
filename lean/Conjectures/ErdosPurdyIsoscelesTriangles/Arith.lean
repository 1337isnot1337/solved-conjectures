import Conjectures.ErdosPurdyIsoscelesTriangles.LocalLine

/-!
# The formal minimization problem

Size and spread of the minimizing tuples in the loss formulas.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The linear coefficient of `6 B(c)` depends on `c` modulo six. -/
def eps (x : ℤ) : ℤ := if x % 2 = 0 then 8 else if x % 6 = 3 then 9 else 5

lemma eps_bounds (x : ℤ) : 5 ≤ eps x ∧ eps x ≤ 9 := by unfold eps; split_ifs <;> omega

lemma six_B (c : ℕ) : 6 * B c = (c : ℤ) ^ 3 - 6 * (c : ℤ) ^ 2 + eps c * c := by
  have h1 := choose_three_int c
  unfold B T eps
  rcases Nat.even_or_odd' c with ⟨k, hk | hk⟩
  · have e1 : ((c : ℤ) - 1) / 2 = k - 1 := by omega
    have e2 : (c : ℤ) = 2 * k := by exact_mod_cast hk
    rw [ite_eq_right (by omega), ite_eq_left (by omega), e1, mul_sub, ← h1, e2]; ring
  · have e1 : ((c : ℤ) - 1) / 2 = k := by omega
    have e2 : (c : ℤ) = 2 * k + 1 := by exact_mod_cast hk
    rw [ite_eq_right (by omega : ¬ (c : ℤ) % 2 = 0), e1, mul_sub, ← h1]
    by_cases h3 : c % 6 = 3
    · rw [ite_eq_left h3, ite_eq_left (by omega)]
      obtain ⟨j, hj⟩ : ∃ j : ℤ, (c : ℤ) = 3 * j := ⟨c / 3, by omega⟩
      have e3 : 2 * (c : ℤ) / 3 = 2 * j := by omega
      have e4 : 2 * (k : ℤ) = 3 * j - 1 := by omega
      rw [e3, hj]
      linear_combination (-9 * j) * e4
    · rw [ite_eq_right h3, ite_eq_right (by omega), e2]; ring

lemma six_BB (b : Prop) (c : ℕ) :
    (c : ℤ) ^ 3 - 6 * (c : ℤ) ^ 2 + 5 * c ≤ 6 * BB b c ∧
      6 * BB b c ≤ (c : ℤ) ^ 3 - 6 * (c : ℤ) ^ 2 + 9 * c + 6 := by
  have h1 := six_B c
  have h2 := eps_bounds c
  have h3 : (0 : ℤ) ≤ c := Nat.cast_nonneg _
  have h4 : B c ≤ BB b c ∧ BB b c ≤ B c + 1 := by
    unfold BB B₀; split_ifs <;> constructor <;> omega
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h2.1) h3, mul_nonneg (sub_nonneg.2 h2.2) h3]

lemma six_B_bounds (c : ℕ) : (c : ℤ) ^ 3 - 6 * (c : ℤ) ^ 2 + 5 * c ≤ 6 * B c ∧
    6 * B c ≤ (c : ℤ) ^ 3 - 6 * (c : ℤ) ^ 2 + 9 * c := by
  have h1 := six_B c
  have h2 := eps_bounds c
  have h3 : (0 : ℤ) ≤ c := Nat.cast_nonneg _
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h2.1) h3, mul_nonneg (sub_nonneg.2 h2.2) h3]

/-- The parity term in `2 J(m) = 3 m - od m`. -/
def od (m : ℕ) : ℤ := if m % 2 = 1 then 1 else 0

lemma two_J_od (m : ℕ) : 2 * J m = 3 * m - od m := by
  unfold J od; split_ifs <;> omega

lemma two_choose (m : ℕ) : 2 * (m.choose 2 : ℤ) = m * (m - 1) := by
  have h := Nat.choose_two_right m
  have h1 : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
  have h2 : 2 * m.choose 2 = m * (m - 1) := by rw [h, Nat.mul_div_cancel' h1]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp
  · zify [h0] at h2; exact h2

lemma six_oddLoss {p : ℕ} (c : Fin p → ℕ) (m : ℕ) :
    6 * oddLoss c m = ∑ i, 6 * B (c i) + m * ((m - 1) * (m - 2)) +
      3 * (∑ i, (c i : ℤ)) * (m ^ 2 - 4 * m + od m) := by
  have h1 := choose_three_int m
  have h2 := two_choose m
  have h3 := two_J_od m
  rw [oddLoss, ← mul_sum]
  linear_combination -h1 + 3 * (∑ i, (c i : ℤ)) * h2 - 3 * (∑ i, (c i : ℤ)) * h3

/-! ### Exchanges -/

lemma sum_update_two {p : ℕ} (g : ℕ → ℤ) (c : Fin p → ℕ) {i j : Fin p} (hij : i ≠ j) (x y : ℕ) :
    ∑ k, g (Function.update (Function.update c i x) j y k) =
      ∑ k, g (c k) + (g x - g (c i)) + (g y - g (c j)) := by
  have h : ∑ k, (g (Function.update (Function.update c i x) j y k) - g (c k)) =
      (g x - g (c i)) + (g y - g (c j)) := by
    rw [sum_eq_add i j hij]
    · simp [Function.update_of_ne hij]
    · intro k _ hk
      rw [Function.update_of_ne hk.2, Function.update_of_ne hk.1, sub_self]
    · intro h; exact absurd (mem_univ _) h
    · intro h; exact absurd (mem_univ _) h
  rw [sum_sub_distrib] at h; linarith

lemma sum_update_one {p : ℕ} (g : ℕ → ℤ) (c : Fin p → ℕ) (i : Fin p) (x : ℕ) :
    ∑ k, g (Function.update c i x k) = ∑ k, g (c k) + (g x - g (c i)) := by
  have h : ∑ k, (g (Function.update c i x k) - g (c k)) = g x - g (c i) := by
    rw [sum_eq_single i]
    · simp
    · intro k _ hk; rw [Function.update_of_ne hk, sub_self]
    · intro h; exact absurd (mem_univ _) h
  rw [sum_sub_distrib] at h; linarith

/-- The exchange inequality between two circles. -/
lemma exchange_ineq (b : Prop) {x y : ℕ} (h : y + 3 ≤ x) (hs : 19 ≤ x + y) :
    BB b (x - 1) + BB b (y + 1) < BB b x + BB b y := by
  obtain ⟨j, rfl⟩ : ∃ j, x = y + j + 3 := ⟨x - y - 3, by omega⟩
  have h1 := (six_BB b (y + j + 3)).1
  have h2 := (six_BB b y).1
  have h3 := (six_BB b (y + j + 2)).2
  have h4 := (six_BB b (y + 1)).2
  have e : y + j + 3 - 1 = y + j + 2 := by omega
  rw [e]
  have hs' : (16 : ℤ) ≤ 2 * y + j := by exact_mod_cast (by omega : 16 ≤ 2 * y + j)
  have hj : (0 : ℤ) ≤ j := Nat.cast_nonneg _
  have hy : (0 : ℤ) ≤ y := Nat.cast_nonneg _
  push_cast at h1 h2 h3 h4
  nlinarith [mul_nonneg hj (by linarith : (0 : ℤ) ≤ 2 * y + j - 16), mul_nonneg hj hj]

/-- Circle sizes of a tuple that no exchange improves differ by at most two. -/
lemma spread_of_min (b : Prop) {p : ℕ} {c : Fin p → ℕ}
    (hmin : ∀ c' : Fin p → ℕ, ∑ i, c' i = ∑ i, c i → ∑ i, BB b (c i) ≤ ∑ i, BB b (c' i))
    {i j : Fin p} (hi : 19 ≤ c i) : c i ≤ c j + 2 := by
  by_contra hlt
  push Not at hlt
  have hij : i ≠ j := by rintro rfl; omega
  have h1 := exchange_ineq b (x := c i) (y := c j) hlt (by omega)
  have h2 := hmin (Function.update (Function.update c i (c i - 1)) j (c j + 1)) (by
    have := sum_update_two (fun x => (x : ℤ)) c hij (c i - 1) (c j + 1)
    zify
    rw [this, Nat.cast_sub (by omega)]; push_cast; ring)
  rw [sum_update_two (BB b) c hij] at h2
  linarith

lemma exists_large {p : ℕ} (hp : 0 < p) (c : Fin p → ℕ) :
    ∃ i, (∀ k, c k ≤ c i) ∧ ∑ k, c k ≤ p * c i := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ c univ_nonempty
  refine ⟨i, fun k => hi k (mem_univ _), ?_⟩
  have := sum_le_card_nsmul univ c (c i) fun k hk => hi k hk
  simpa using this

/-- Moving a point from the line to a circle. -/
lemma line_to_circle {p : ℕ} {c : Fin p → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hmin : ∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ i, c' i + m' = ∑ i, c i + m →
      oddLoss c m ≤ oddLoss c' m') (i : Fin p) :
    6 * (∑ k, (c k : ℤ)) * m + 5 * c i ≤ 3 * (c i : ℤ) ^ 2 + 18 * (∑ k, (c k : ℤ)) + 16 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hs := sum_update_one (fun x => (x : ℤ)) c i (c i + 1)
  have h1 := hmin (Function.update c i (c i + 1)) m' (by
    zify; rw [hs]; push_cast; ring)
  have h2 := six_oddLoss c (m' + 1)
  have h3 := six_oddLoss (Function.update c i (c i + 1)) m'
  rw [hs, sum_update_one (fun x => 6 * B x)] at h3
  have h4 := (six_B_bounds (c i)).1
  have h5 := (six_B_bounds (c i + 1)).2
  have hs0 : (0 : ℤ) ≤ ∑ k, (c k : ℤ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  set s := ∑ k, (c k : ℤ)
  have hod : od m' ≤ 1 ∧ 0 ≤ od m' ∧ od m' - od (m' + 1) ≤ 1 := by
    unfold od; split_ifs <;> omega
  have h6 : s * (od m' - od (m' + 1)) ≤ s * 1 := mul_le_mul_of_nonneg_left hod.2.2 hs0
  have hm0 : (0 : ℤ) ≤ m' := Nat.cast_nonneg _
  push_cast at h1 h2 h3 h4 h5 ⊢
  nlinarith

/-- Moving a point from a circle to the line. -/
lemma circle_to_line {p : ℕ} {c : Fin p → ℕ} {m : ℕ}
    (hmin : ∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ i, c' i + m' = ∑ i, c i + m →
      oddLoss c m ≤ oddLoss c' m') {i : Fin p} (hi : 1 ≤ c i) :
    3 * (c i : ℤ) ^ 2 ≤ 6 * (∑ k, (c k : ℤ)) * m + 19 * c i + 3 * m := by
  obtain ⟨a, ha⟩ : ∃ a, c i = a + 1 := ⟨c i - 1, by omega⟩
  have hs := sum_update_one (fun x => (x : ℤ)) c i a
  have h1 := hmin (Function.update c i a) (m + 1) (by
    zify; rw [hs, ha]; push_cast; ring)
  have h2 := six_oddLoss c m
  have h3 := six_oddLoss (Function.update c i a) (m + 1)
  rw [hs, sum_update_one (fun x => 6 * B x)] at h3
  have h4 := (six_B_bounds (c i)).1
  have h5 := (six_B_bounds a).2
  have hs0 : (1 : ℤ) ≤ ∑ k, (c k : ℤ) := by
    have := single_le_sum (f := fun k => (c k : ℤ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
    have h6 : (1 : ℤ) ≤ c i := by exact_mod_cast hi
    exact h6.trans this
  set s := ∑ k, (c k : ℤ)
  have hod : 0 ≤ od (m + 1) ∧ od (m + 1) - od m ≤ 1 := by
    unfold od; split_ifs <;> omega
  have h6 : s * (od (m + 1) - od m) ≤ s * 1 := mul_le_mul_of_nonneg_left hod.2 (by linarith)
  have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg _
  rw [ha] at h3 h4 ⊢
  push_cast at h1 h2 h3 h4 h5 ⊢
  nlinarith

end ErdosPurdyIsoscelesTriangles
