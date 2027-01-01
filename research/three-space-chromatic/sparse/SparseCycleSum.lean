import SparseSelection

/-!
# A short-cycle estimate uniform in both parameters

After counting paths in the Cartesian power, take out four powers
of the ratio x. This treats all lengths at least four with the same
constant. Triangles use the one-coordinate count separately.
-/

namespace SparseColour
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem decay (j : ℕ) :
    ((j : R)+4)^3 * (1/4 : R)^j ≤ 64 * (1/2 : R)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have l : ((j : R)+1+4)^3 ≤ 2*((j : R)+4)^3 := by
      have x : (0 : R) ≤ j := Nat.cast_nonneg _
      have y : (0 : R) ≤ (j : R)^3 := by positivity
      nlinarith [sq_nonneg (j : R)]
    rw [Nat.cast_succ,pow_succ (1/4 : R) j,pow_succ (1/2 : R) j]
    have p : (0 : R) ≤ (1/4 : R)^j := by positivity
    linarith [mul_le_mul_of_nonneg_right l p]

private theorem series (n : ℕ) : ∑ j ∈ range n, (1/2 : R)^j ≤ 2 := by
  suffices (∑ j ∈ range n, (1/2 : R)^j) + 2*(1/2 : R)^n = 2 by
    linarith [show (0 : R) < (1/2 : R)^n by positivity]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith

theorem cycle_sum {A C b t g : R} (ha : 0 < A) (hc : 0 < C)
    (ht : 0 < t) (hg : 0 ≤ g) (x : ℕ → R) (n : ℕ)
    (bound : ∀ j ∈ range n, 0 ≤ x j ∧ x j ≤ 1/4 ∧
      A*(t+g)*(x j)^2 ≤ b*((j : R)+4)) :
    (∑ j ∈ range n, A*t*(t+g)/C * ((j : R)+4) * (x j)^(j+4)) ≤
      128*b^2 / (C*A) := by
  have c : (0 : R) ≤ b^2 / (C*A) := by positivity
  have term (j) (hj : j ∈ range n) :
      A*t*(t+g)/C * ((j : R)+4) * (x j)^(j+4) ≤
        b^2 / (C*A) * 64 * (1/2 : R)^j := by
    obtain ⟨p,q,h⟩ := bound j hj
    have y : (0 : R) ≤ A*(t+g)*(x j)^2 := by positivity
    have z := mul_self_le_mul_self y h
    have step : A*t*(t+g)/C * (x j)^4 ≤ b^2/(C*A)*((j : R)+4)^2 := by
      have p0 : 0 ≤ A^2*(t+g)*g*(x j)^4 := by positivity
      field_simp
      linarith only [p0,z]
    calc
      _ = (A*t*(t+g)/C * (x j)^4) * ((j : R)+4) * (x j)^j := by rw [pow_add]; ring
      _ ≤ (b^2/(C*A)*((j : R)+4)^2) * ((j : R)+4) * (1/4 : R)^j :=
        mul_le_mul (mul_le_mul_of_nonneg_right step (by positivity))
          (pow_le_pow_left₀ p q j) (by positivity) (by positivity)
      _ = b^2/(C*A)*(((j : R)+4)^3 * (1/4 : R)^j) := by ring
      _ ≤ _ := by
        rw [mul_assoc (b^2/(C*A)) 64]
        exact mul_le_mul_of_nonneg_left (decay j) c
  apply (sum_le_sum term).trans
  rw [← mul_sum]
  have u := mul_le_mul_of_nonneg_left (series (R := R) n)
    (show (0 : R) ≤ b^2 / (C*A)*64 by positivity)
  exact u.trans_eq (by ring)

end SparseColour
