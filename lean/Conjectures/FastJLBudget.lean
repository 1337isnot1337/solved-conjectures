import Conjectures.FastJLLevels

/-! Constants for the union bounds on sparse nets. -/
namespace FastJL
open Real
noncomputable section

variable {B p j : ℕ} {v q : ℝ}

theorem price_pos (hB : 1 < B) : 0 < price B := by
  have h : 1 ≤ (B:ℝ) := by exact_mod_cast hB.le
  have := log_nonneg h
  unfold price
  positivity

theorem steps_bound (j : ℕ) : (j:ℝ) + 1 ≤ (2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ i ih => rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem log_width (hB : 1 < B) (hj : j ≤ p) :
    log (↑(B^p : ℕ)/(width B p j:ℝ)) = j * log B := by
  have hh : ↑(B^j : ℕ) * (width B p j:ℝ) = ↑(B^p:ℕ) := by exact_mod_cast width_ratio B hj
  have hw := width_pos hB p j
  rw [← hh,mul_div_cancel_right₀ _ (by positivity),Nat.cast_pow,log_pow]

theorem charge_bound (hB : 1 < B) (hj : j ≤ p) :
    chargePair (B^p) (width B p j) ≤ width B p j * price B * ((2:ℝ)^j)^2 := by
  have hl := log_nonneg (show 1 ≤ (B:ℝ) by exact_mod_cast hB.le)
  have h₁ := steps_bound j
  have h₂ : j + 1 ≤ ((2:ℝ)^j)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  unfold chargePair budget
  rw [log_width hB hj]
  calc
    _ = width B p j * (22+2*j*log B) := by ring
    _ ≤ width B p j * (price B * ((2:ℝ)^j)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have H := mul_le_mul_of_nonneg_right h₂ (price_pos hB).le
      unfold price at *
      nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    _ = _ := by ring

def fee (B : ℕ) (v : ℝ) := 1 + 2 * price B * v
theorem fee_pos (hB : 1 < B) (hv : 0 ≤ v) : 0 < fee B v := by
  have := price_pos hB
  unfold fee
  positivity

theorem pay (hB : 1 < B) (hj : j ≤ p) (hv : 0 ≤ v) (q : ℝ) :
    chargePair (B^p) (width B p j) * (2 * (v * (q^j)^2 / width B p j)) ≤
      (fee B v * (2*q)^j)^2 := by
  have hw := width_pos hB p j
  have hh : 2*price B*v ≤ (fee B v)^2 := by
    unfold fee
    nlinarith [sq_nonneg (2*price B*v+1/2)]
  calc
    _ ≤ width B p j * price B * ((2:ℝ)^j)^2 * (2*(v*(q^j)^2/width B p j)) :=
      mul_le_mul_of_nonneg_right (charge_bound hB hj) (by positivity)
    _ = 2*price B*v * ((2*q)^j)^2 := by rw [mul_pow (2:ℝ) q]; field_simp
    _ ≤ _ := by rw [mul_pow (fee B v)]; exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

end
end FastJL
