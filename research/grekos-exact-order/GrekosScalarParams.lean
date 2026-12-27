import GrekosScalarDefs

/-! Estimates for the scalar density iteration. -/
namespace GrekosScalar

variable {m : ℕ}

theorem D_ge (hm : 2 ≤ m) (j : ℕ) : 4 ≤ D m j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [D]
    exact (by decide : 4 ≤ 4*2^2*4^2).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
        (Nat.pow_le_pow_left ih _))

theorem N_ge (m : ℕ) (hm : 2 ≤ m) : 4 ≤ N m := D_ge hm _

theorem D_ready (hm : 2 ≤ m) {j : ℕ} (hj : j < m+1) :
    2*(m+1)*m*D m j ≤ N m := by
  have step (i : ℕ) : 2*(m+1)*m*D m i ≤ D m (i+1) := by
    rw [D]
    exact Nat.mul_le_mul (by nlinarith) (Nat.le_self_pow (by decide) _)
  have mono : Monotone (D m) := by
    apply monotone_nat_of_le_succ
    intro i
    have h : 0 < 2*(m+1)*m := by
      have : 0 < m := by omega
      positivity
    exact (Nat.le_mul_of_pos_left _ h).trans (step i)
  exact (step j).trans (mono hj)

/-- Closed form of the density parameter, including the two initial reflections. -/
theorem D_formula (m j : ℕ) : 4*m^2*D m j = (16*m^2)^(2^j) := by
  induction j with
  | zero => simp [D]; ring
  | succ j ih =>
    rw [pow_succ (2 : ℕ) j, Nat.pow_mul, ← ih, D]
    ring

theorem pool_size (hm : 2 ≤ m) :
    dim m + 1 ≤ 2*(16*m^2)^(2^(m+1)) := by
  rw [← D_formula, dim, N]
  have hN : 4 ≤ D m (m+1) := D_ge hm _
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) hN
  nlinarith only [h]

/-- Uniform comparison with the previous offset-table and cubic estimates. -/
theorem compare_rates (hm : 2 ≤ m) :
    2*(16*m^2)^(2^(m+1)) ≤ 2^((64*(m+1))^(2*m^2)) ∧
    2^((64*(m+1))^(2*m^2)) ≤ 2^2^(10*m^3) := by
  constructor
  · calc
      _ ≤ (32*m^2)^(2^(m+1)) := by
        rw [show 32*m^2 = 2*(16*m^2) by ring, Nat.mul_pow 2 (16*m^2)]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (show (2:ℕ)^(m+1) ≠ 0 by positivity) _)
      _ ≤ (2^((64*(m+1))^2))^(2^(m+1)) := by
        apply Nat.pow_le_pow_left
        exact (show 32*m^2 ≤ (64*(m+1))^2 by nlinarith).trans Nat.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← Nat.pow_mul]
        refine Nat.pow_le_pow_right (by decide) ?_
        calc
          _ ≤ (64*(m+1))^2 * (64*(m+1))^(m+1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ ≤ _ := by
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  · apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ (2^6 * 2^m)^(2*m^2) := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 64 Nat.lt_two_pow_self) _
      _ ≤ _ := by
        rw [← Nat.pow_add, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide)
          (by nlinarith only [Nat.mul_le_mul_right (m^2) hm, Nat.zero_le (m^2)])

end GrekosScalar
