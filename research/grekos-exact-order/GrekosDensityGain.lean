import GrekosDensityDefs

/-! The label quota after the initial shifts and the expansion rounds. -/
namespace GrekosDensity

theorem after_zero (m : ℕ) : after m 0 = seed m (L m) := by
  simp [after]

theorem after_succ (m j : ℕ) : after m (j+1) = cycleQ m (after m j) := by
  apply Prod.ext <;> simp only [after, cycleQ, decay, enlarge, pow_succ' _ j] <;> ring

/-- One expansion more than offsets four losses of a fraction (m-1)/P. -/
private theorem gain_gt_loss {m : ℕ} (hm : 2 ≤ m) :
    P m ^ 3 * P m ^ 2 < (keep m ^ 2 * gain m) * keep m ^ 2 := by
  let a := m-1
  have ha : 0 < a := by omega
  have hp : 25 * a ≤ P m := by
    rw [show (25:ℕ) = 5*5 by decide, mul_assoc]
    exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ (by omega : 5 ≤ 2*m+1))
  have hk : P m = keep m + a := by unfold keep; omega
  have h₁ : P m ^ 4 ≤ keep m ^ 4 + 4*a*P m ^ 3 := by
    rw [hk]
    calc
      _ ≤ _ + (6*a^2*keep m^2 + 8*a^3*keep m + 3*a^4) := Nat.le_add_right _ _
      _ = _ := by ring
  have h₂ : 4*a*gain m < 5*a*P m := by
    change 4*a*(P m + 5*a) < 5*a*P m
    nlinarith only [Nat.mul_lt_mul_of_pos_right (show 20*a < P m by omega) ha]
  have hP : 0 < P m := by omega
  have hg : gain m = P m + 5*a := rfl
  have h₃ := Nat.mul_le_mul_right (gain m) h₁
  have h₄ := Nat.mul_lt_mul_of_pos_right h₂ (Nat.pow_pos hP : 0 < P m ^ 3)
  rw [hg] at h₃ h₄ ⊢
  nlinarith only [h₃,h₄]

private theorem twice_cycles (m : ℕ) : 2 * cycles m = L m := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd m with he | ho
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
  · obtain ⟨k, hk⟩ := ho
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨k, by omega⟩ (2*m+1)) m

/-- After all rounds, the required number of labels exceeds the grid size. -/
theorem strict_gain {m : ℕ} (hm : 2 ≤ m) :
    (after m (cycles m)).2 * G m < (after m (cycles m)).1 := by
  have hL : 0 < L m := by
    have h : 0 < m - 1 := by omega
    unfold L d
    positivity
  have hc : cycles m ≠ 0 := by have := twice_cycles m; omega
  have hG : 0 < G m := Nat.pow_pos (Nat.succ_pos _)
  have h := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (gain_gt_loss hm) hc) hG
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (P m) 2, ← Nat.pow_mul (keep m) 2,
    twice_cycles] at h
  simpa only [after, seed, ← mul_assoc] using h

end GrekosDensity
