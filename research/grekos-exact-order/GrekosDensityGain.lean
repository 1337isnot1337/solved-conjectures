import GrekosDensityDefs

/-! The label quota after the initial shifts and the expansion rounds. -/
namespace GrekosDensity

theorem after_zero (m : ℕ) : after m 0 = seed m (L m) := by
  simp [after]

theorem after_succ (m j : ℕ) : after m (j+1) = cycleQ m (after m j) := by
  apply Prod.ext <;> simp only [after, cycleQ, decay, enlarge, pow_succ' _ j] <;> ring

/-- Two expansions more than offset five losses of a fraction (m-1)/P. -/
private theorem gain_gt_loss {m : ℕ} (hm : 2 ≤ m) :
    (P m ^ 3)^2 * P m < (keep m ^ 2 * gain m)^2 * keep m := by
  let a := m-1
  have ha : 0 < a := by omega
  have hp : 15*a ≤ P m := by
    rw [show (15:ℕ) = 3*5 by decide, mul_assoc]
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (by omega : 5 ≤ 2*m+1))
  have hk : P m = keep m + a := by unfold keep; omega
  have hP : 0 < P m := by omega
  have h₁ := Nat.mul_le_mul_right (a*keep m) (show 14*a ≤ keep m by omega)
  have h₂ := Nat.mul_le_mul_right (a^2) (show 14*a ≤ keep m by omega)
  have h₃ : 0 < a^3 := Nat.pow_pos ha
  have hg : gain m = P m + 3*a := rfl
  have step : P m^2 * (3*P m+2*a) ≤ 3*(keep m^2*gain m) := by
    rw [hg, hk]
    nlinarith only [h₁, h₂, h₃]
  have bonus : 9*P m^3 < (3*P m+2*a)^2*keep m := by
    rw [hk]
    nlinarith only [h₁, h₂, h₃]
  apply Nat.lt_of_mul_lt_mul_left (a := 9)
  calc
    _ = (P m^2)^2 * (9*P m^3) := by ring
    _ < (P m^2)^2 * ((3*P m+2*a)^2*keep m) :=
      Nat.mul_lt_mul_of_pos_left bonus (by positivity)
    _ = (P m^2 * (3*P m+2*a))^2 * keep m := by ring
    _ ≤ (3*(keep m^2*gain m))^2 * keep m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left step _)
    _ = _ := by ring

/-- After all rounds, the required number of labels exceeds the grid size. -/
theorem strict_gain {m : ℕ} (hm : 2 ≤ m) :
    (after m (cycles m)).2 * G m < (after m (cycles m)).1 := by
  have hL : L m ≠ 0 := Nat.succ_ne_zero _
  have hG : 0 < G m := Nat.pow_pos (Nat.succ_pos _)
  have h := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (gain_gt_loss hm) hL) hG
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (P m^3) 2,
    ← Nat.pow_mul (keep m^2*gain m) 2] at h
  simpa only [after, seed, cycles, ← mul_assoc] using h

end GrekosDensity
