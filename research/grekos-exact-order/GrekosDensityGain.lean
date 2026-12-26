import GrekosDensityDefs

/-! The label quota after the initial shifts and the expansion rounds. -/
namespace GrekosDensity

theorem after_zero (m : ℕ) : after m 0 = seed m (L m) := by
  simp [after]

theorem after_succ (m j : ℕ) : after m (j+1) = cycleQ m (after m j) := by
  apply Prod.ext <;> simp only [after, cycleQ, decay, enlarge, pow_succ' _ j] <;> ring

/-- One expansion more than offsets three losses of a fraction (m-1)/P. -/
private theorem gain_gt_loss {m : ℕ} (hm : 2 ≤ m) :
    P m ^ 3 * P m < (keep m ^ 2 * gain m) * keep m := by
  let a := m-1
  have ha : 0 < a := by omega
  have hp : 8 * a ≤ P m :=
    Nat.mul_le_mul_left 8 ((Nat.sub_le m 1).trans (Nat.le_self_pow (by decide : 2 ≠ 0) m))
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hp
  have hk : keep m = 7*a + t := by unfold keep; omega
  have hg : gain m = 12*a + t := by unfold gain; omega
  calc
    _ < P m ^ 3 * P m + (20*a^4 + 59*a^3*t + 15*a^2*t^2 + a*t^3) :=
      Nat.lt_add_of_pos_right (by positivity)
    _ = _ := by rw [ht, hk, hg]; ring

/-- After all rounds, the required number of labels exceeds the grid size. -/
theorem strict_gain {m : ℕ} (hm : 2 ≤ m) :
    (after m (L m)).2 * G m < (after m (L m)).1 := by
  have hL : L m ≠ 0 := by unfold L d; positivity
  have hG : 0 < G m := Nat.pow_pos (Nat.succ_pos _)
  have h := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (gain_gt_loss hm) hL) hG
  rw [Nat.mul_pow, Nat.mul_pow] at h
  simpa only [after, seed, ← mul_assoc] using h

end GrekosDensity
