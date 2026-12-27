import GrekosSegmentDefs

/-!
# Cubic budget for consecutive segments

Shift the exponent by 8 times the logarithmic factor. A segment of
charged length r then multiplies its cube by at most 3^r. This controls
the cost after any number of segments using just their total length.
-/

namespace GrekosScalar

variable {m u e r : ℕ}

/-- The larger of the two coefficients of the shifted exponent grows
by a factor at most 10/7 after length three. Its cube therefore grows by
a factor at most three. -/
private theorem coefficient_cube (r : ℕ) (hr : 1 ≤ r) :
    (max (8*r) (r^2+8))^3 ≤ 3^r * 8^3 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    by_cases big : 3 ≤ r
    · have step : 7 * max (8*(r+1)) ((r+1)^2+8) ≤ 10 * max (8*r) (r^2+8) := by
        rcases max_choice (8*(r+1)) ((r+1)^2+8) with h | h <;> rw [h]
        · exact (show 7*(8*(r+1)) ≤ 10*(8*r) by omega).trans
            (Nat.mul_le_mul_left _ (le_max_left _ _))
        · apply le_trans _ (Nat.mul_le_mul_left 10 (le_max_right _ _))
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le big
          nlinarith
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 7^3)
      calc
        _ = (7 * max (8*(r+1)) ((r+1)^2+8))^3 := (Nat.mul_pow _ _ _).symm
        _ ≤ (10 * max (8*r) (r^2+8))^3 := Nat.pow_le_pow_left step 3
        _ = 10^3 * (max (8*r) (r^2+8))^3 := Nat.mul_pow _ _ _
        _ ≤ (3 * 7^3) * (3^r * 8^3) := Nat.mul_le_mul (by decide) ih
        _ = _ := by rw [pow_succ (3 : ℕ) r]; ring
    rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> decide

private theorem shift_cube (A e r : ℕ) (hr : 1 ≤ r) :
    (r*e + A*r^2 + 8*A)^3 ≤ 3^r * (e + 8*A)^3 := by
  let M := max (8*r) (r^2+8)
  have step : 8 * (r*e + A*r^2 + 8*A) ≤ M * (e + 8*A) := by
    calc
      _ = 8*r*e + (r^2+8)*(8*A) := by ring
      _ ≤ M*e + M*(8*A) := Nat.add_le_add
        (Nat.mul_le_mul_right _ (le_max_left _ _))
        (Nat.mul_le_mul_right _ (le_max_right _ _))
      _ = _ := (Nat.mul_add _ _ _).symm
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8^3)
  rw [← Nat.mul_pow]
  calc
    _ ≤ (M * (e + 8*A))^3 := Nat.pow_le_pow_left step 3
    _ = M^3 * (e + 8*A)^3 := Nat.mul_pow _ _ _
    _ ≤ 3^r * 8^3 * (e + 8*A)^3 := Nat.mul_le_mul_right _ (coefficient_cube r hr)
    _ = _ := by ring

/-- Accumulate the charged length, allowing a final extra step for the
last segment when its option cost is still present. -/
theorem SegBudget.update (h : SegBudget m u e) (hr : 1 ≤ r) :
    SegBudget m (u+r) (segCost m e r) := by
  unfold SegBudget at h ⊢
  unfold segCost
  refine (shift_cube _ _ _ hr).trans ?_
  rw [Nat.add_comm u r, Nat.pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

private theorem SegBudget.exponent (h : SegBudget m u e) (hu : u ≤ m+2) :
    e ≤ 9*(segmentA m+3)*segmentL m := by
  have scale : 3^u ≤ (segmentL m)^3 := by
    rw [segmentL, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have shifted : e + 8*(segmentA m+3) ≤ (2 + 8*(segmentA m+3))*segmentL m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [Nat.mul_pow, Nat.mul_comm _ ((segmentL m)^3)]
    exact le_trans h (Nat.mul_le_mul_right _ scale)
  exact (Nat.le_add_right _ _).trans
    (shifted.trans (Nat.mul_le_mul_right _ (by omega)))

theorem SegBudget.finish (h : SegBudget m u e) (hu : u ≤ m+2) : 2^e ≤ segmentN m :=
  Nat.pow_le_pow_right (by decide) ((h.exponent hu).trans (Nat.mul_le_mul_right _ (by omega)))

/-- There is room for the next fiber insertion, based only on the
budget at the segment start and the current length. -/
theorem SegBudget.room (h : SegBudget m u e) (hm : 2 ≤ m)
    (hu : u ≤ m+2) (hr : r ≤ m+1) :
    4*(m+1)*2^(e+segmentA m+3*r) ≤ segmentN m := by
  have small : 4*(m+1) ≤ 2^segmentA m :=
    (show 4*(m+1) ≤ 8*m by omega).trans (Nat.le_pow_clog (by decide) _)
  have short : r ≤ 3 * segmentL m := by
    apply le_trans (show r ≤ 3*((m+4)/3) by omega)
    exact Nat.mul_le_mul_left 3 (Nat.lt_pow_self (by decide : 1 < 3)).le
  have pos : 0 < segmentL m := by unfold segmentL; positivity
  have := Nat.le_mul_of_pos_right (segmentA m + 3) pos
  have := Nat.mul_le_mul_right (segmentL m) (show 3 ≤ segmentA m + 3 by omega)
  have exponent := h.exponent hu
  refine (Nat.mul_le_mul_right _ small).trans ?_
  rw [← Nat.pow_add, segmentN]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc] at exponent ⊢
  omega

theorem segment_side (m : ℕ) : 4 ≤ segmentN m := by
  have pos : 0 < segmentL m := by unfold segmentL; positivity
  have := Nat.le_mul_of_pos_right (16 * (segmentA m + 3)) pos
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ 16*(segmentA m+3)*segmentL m by omega)

end GrekosScalar
