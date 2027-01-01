import HookSampling

/-! # Contributions from a divisor and a complementary divisor -/

namespace HookAudit.Forms.Window
open Finset

variable {i j h p d : ℕ}

def slice (p d h : ℕ) : Seq := fun j =>
  if h ∣ j ∧ j/h ≠ 1 ∧ j/h ≠ d then w p j * (j/h:ℕ) else 0

def debit (i d : ℕ) : ℤ := if d = 0 then 0 else (i:ℤ)^2

theorem slice_nonneg (p d h : ℕ) : 0 ≤ slice p d h := by
  intro j
  change 0 ≤ slice p d h j
  rw [slice]
  split
  · exact mul_nonneg (by have := weight p j; omega) (by positivity)
  exact le_rfl

private theorem entry (p d : ℕ) (pos : 0 < h) (le : j ≤ i) :
    sample h (term p i) j ≤ (h:ℤ)* (slice p d h j * slice p d 1 (i-j)) +
      (if j = h then 4*(i:ℤ)*h else 0) + (if j = i-1 then 4*(i:ℤ) else 0) +
      (if j = d*h then debit i d else 0) + (if j = i-d then debit i d else 0) := by
  have main : 0 ≤ (h:ℤ)* (slice p d h j * slice p d 1 (i-j)) :=
    mul_nonneg (by positivity) (mul_nonneg (slice_nonneg _ _ _ _) (slice_nonneg _ _ _ _))
  have paid : 0 ≤ debit i d := by unfold debit; split <;> positivity
  have e₁ : 0 ≤ (if j = h then 4*(i:ℤ)*h else 0) := by split <;> positivity
  have e₂ : 0 ≤ (if j = i-1 then 4*(i:ℤ) else 0) := by split <;> positivity
  have e₃ : 0 ≤ (if j = d*h then debit i d else 0) := by split <;> omega
  have e₄ : 0 ≤ (if j = i-d then debit i d else 0) := by split <;> omega
  rw [sample]
  split
  next dv =>
    have eq := Nat.div_mul_cancel dv
    obtain ⟨_,b,x,y⟩ := term_bounds p le
    by_cases a : j/h = 1
    · rw [a,one_mul] at eq
      have g : j = h := eq.symm
      rw [ite_eq_left g]
      have hh : 4*(i:ℤ)*j = 4*(i:ℤ)*h := by rw [g]
      omega
    by_cases b₁ : i-j = 1
    · have g : j = i-1 := by omega
      rw [ite_eq_left g]
      rw [show (i:ℤ)-j=1 by omega,mul_one] at y
      omega
    by_cases u : j/h = d
    · rw [u] at eq
      rw [ite_eq_left eq.symm]
      by_cases z : d = 0
      · rw [z,zero_mul] at eq
        have : 4*(i:ℤ)*j = 0 := by rw [← eq,Nat.cast_zero,mul_zero]
        omega
      have : debit i d = (i:ℤ)^2 := ite_eq_right z
      omega
    by_cases v : i-j = d
    · have g : j = i-d := by omega
      rw [ite_eq_left g]
      by_cases z : d = 0
      · rw [show (i:ℤ)-j=0 by omega,mul_zero] at y
        omega
      have : debit i d = (i:ℤ)^2 := ite_eq_right z
      omega
    have exactTerm : (h:ℤ)*(slice p d h j * slice p d 1 (i-j)) = term p i j := by
      rw [slice,ite_eq_left (show h ∣ j ∧ j/h ≠ 1 ∧ j/h ≠ d from ⟨dv,a,u⟩)]
      simp only [slice,one_dvd,Nat.div_one,b₁,v,ne_eq,not_false_eq_true,and_self,ite_true,
        term,parabola,Nat.cast_sub le]
      have e : ((j/h:ℕ):ℤ)*h = j := by exact_mod_cast eq
      linear_combination (w p j * w p (i-j) * ((i:ℤ)-j)) * e
    omega
  omega

private theorem one_cost (i j : ℕ) {u : ℤ} (non : 0 ≤ u) :
    (∑ x ∈ range (i+1), if x = j then u else 0) ≤ u := by
  rw [sum_ite_eq']
  split <;> omega

theorem slice_lower (p i d : ℕ) (pos : 0 < h) :
    total p i ≤ (h:ℤ)^2*conv (slice p d h) (slice p d 1) i +
      h*((i:ℤ)^2+4*i*(h+1)+2*debit i d) := by
  have e := sum_le_sum (s := range (i+1)) fun j hj => entry p d pos
    (i := i) (j := j) (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at e
  have nn : 0 ≤ debit i d := by unfold debit; split <;> positivity
  have b :
      (∑ j ∈ range (i+1), sample h (term p i) j) ≤
      h*conv (slice p d h) (slice p d 1) i + 4*(i:ℤ)*h + 4*i + debit i d + debit i d := by
    rw [conv]
    exact e.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (one_cost i h (by positivity))) (one_cost i (i-1) (by positivity)))
      (one_cost i (d*h) nn)) (one_cost i (i-d) nn))
  nlinarith only [sparse_term pos p i, mul_le_mul_of_nonneg_left b (Int.natCast_nonneg h)]

end HookAudit.Forms.Window
