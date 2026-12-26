import GrekosDensityDefs

/-! The label quota after the initial shifts and the expansion rounds. -/
namespace GrekosDensity

theorem after_zero (m : ℕ) : after m 0 = seed m (L m) := by
  simp [after]

theorem after_succ (m j : ℕ) : after m (j+1) = cycleQ m (after m j) := by
  apply Prod.ext <;> simp only [after, cycleQ, decay, enlarge, pow_succ' _ j] <;> ring

/-- The difference of consecutive powers is controlled by the larger base. -/
private theorem loss_bound {p k a : ℕ} (hk : p = k+a) (j : ℕ) :
    p^(j+1) ≤ k^(j+1)+(j+1)*a*p^j := by
  induction j with
  | zero => simp [hk]
  | succ j ih =>
    have h := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by omega : k ≤ p) (j+1))
    have h' := Nat.mul_le_mul_right p ih
    simp only [pow_succ] at h h' ⊢
    nlinarith only [h, h', congrArg (k^j*k * ·) hk]

/-- One expansion more than offsets 2b+2 losses of a fraction (m-1)/P. -/
private theorem gain_gt_loss {m : ℕ} (hm : 2 ≤ m) :
    P m ^ 3 * P m ^ (2*b m) < (keep m ^ 2 * gain m) * keep m ^ (2*b m) := by
  let a := m-1
  have ha : 0 < a := by omega
  have hp := (sizes hm).1
  have hk : P m = keep m + a := by unfold keep a; omega
  have head : (2*b m+2)*a < b m*d m := by
    rw [d, ← mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ ha
    have h := (width_bounds m).1
    nlinarith only [h, hm, b_pos m, Nat.mul_le_mul_left (b m) hm]
  have room : (2*b m+2)*gain m < (2*b m+3)*P m := by
    unfold gain P
    unfold a at head
    nlinarith only [Nat.mul_lt_mul_of_pos_left head (by omega : 0 < 2*b m+3)]
  have h₁ := Nat.mul_le_mul_right (gain m) (loss_bound hk (2*b m+1))
  have h₂ := Nat.mul_lt_mul_of_pos_right room (Nat.mul_pos ha
    (Nat.pow_pos (show 0 < P m by omega) : 0 < P m ^ (2*b m+1)))
  simp only [pow_succ] at h₁ h₂
  unfold a at h₁ h₂
  unfold gain at h₁ h₂ ⊢
  nlinarith only [h₁, h₂]

/-- Rounding the number of rounds up leaves only surplus losses. -/
private theorem drop_surplus {p k x y j t : ℕ} (hk : k ≤ p) (hj : j ≤ t)
    (h : x*p^t < y*k^t) : x*p^j < y*k^j := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right (h.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk s)))

/-- After all rounds, the required number of labels exceeds the grid size. -/
theorem strict_gain {m : ℕ} (hm : 2 ≤ m) :
    (after m (cycles m)).2 * G m < (after m (cycles m)).1 := by
  have budget := cycle_budget m
  have hc : cycles m ≠ 0 := by
    intro he
    rw [he, mul_zero] at budget
    by_cases hb : 2 ≤ b m
    · simp only [Z, hb, ↓reduceIte] at budget
      have := (sizes hm).1
      omega
    rw [L_old hb] at budget
    have hd : 0 < d m := (Nat.pow_pos (show 0 < m by omega)).trans_le (d_ge_sq hm)
    have := Nat.mul_pos (by omega : 0 < m) hd
    omega
  have h := Nat.pow_lt_pow_left (gain_gt_loss hm) hc
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (P m) (2*b m),
      ← Nat.pow_mul (keep m) (2*b m)] at h
  rw [Nat.add_comm] at budget
  have done := drop_surplus (show keep m ≤ P m from Nat.sub_le _ _) budget h
  have hG : 0 < G m := Nat.pow_pos (Nat.succ_pos _)
  simpa only [after, seed, ← mul_assoc] using Nat.mul_lt_mul_of_pos_right done hG

end GrekosDensity
