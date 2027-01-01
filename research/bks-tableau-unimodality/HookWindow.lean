import HookDivisorSum

/-!
# A discrete weighted quadratic sum

The weight is two through p and one above p. This normalization
keeps the convolution and all progression estimates integral.
-/

namespace HookAudit.Forms.Window
open Finset

def w (p i : ℕ) : ℤ := if i ≤ p then 2 else 1

def parabola (i j : ℕ) : ℤ := (j:ℤ)*(i-j:ℤ)

def term (p i j : ℕ) : ℤ := w p j * w p (i-j) * parabola i j
def total (p i : ℕ) : ℤ := ∑ j ∈ range (i+1), term p i j

variable {p i j : ℕ}

theorem weight (p i : ℕ) : 1 ≤ w p i ∧ w p i ≤ 2 := by
  unfold w
  split <;> omega

theorem term_bounds (p : ℕ) (le : j ≤ i) :
    0 ≤ term p i j ∧ term p i j ≤ (i:ℤ)^2 ∧
    term p i j ≤ 4*i*(j:ℤ) ∧ term p i j ≤ 4*i*((i:ℤ)-j) := by
  have a : 0 ≤ parabola i j := mul_nonneg (by omega) (by omega)
  have b : w p j * w p (i-j) ≤ 4 :=
    mul_le_mul (weight p j).2 (weight p (i-j)).2 (by have := weight p (i-j); omega) (by decide)
  have c := mul_le_mul_of_nonneg_right b a
  rw [term]
  refine ⟨mul_nonneg (mul_nonneg (by have := weight p j; omega)
    (by have := weight p (i-j); omega)) a, c.trans ?_, c.trans ?_, c.trans ?_⟩
  · rw [parabola]
    nlinarith only [sq_nonneg ((i:ℤ)-2*j)]
  · rw [parabola]
    nlinarith only [sq_nonneg (j:ℤ)]
  rw [parabola]
  nlinarith only [sq_nonneg ((i:ℤ)-j)]

theorem prefix_sum (i p : ℕ) :
    6 * (∑ j ∈ range (p+1), parabola i j) =
      (p:ℤ)*(p+1)*(3*i-2*p-1) := by
  induction p with
  | zero => simp [parabola]
  | succ p ih =>
    rw [sum_range_succ,mul_add,ih,parabola]
    push_cast
    ring

private theorem left_sum (lt : p < i) :
    (∑ j ∈ range (i+1), if j ≤ p then parabola i j else 0) =
      ∑ j ∈ range (p+1), parabola i j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  omega

private theorem right_sum (lt : p < i) :
    (∑ j ∈ range (i+1), if i-j ≤ p then parabola i j else 0) =
      ∑ j ∈ range (p+1), parabola i j := by
  have rev := sum_range_reflect (fun j => if j ≤ p then parabola i j else 0) (i+1)
  refine Eq.trans ?_ (rev.trans (left_sum lt))
  apply sum_congr rfl
  intro j hj
  have le : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Nat.add_sub_cancel]
  split
  · rw [parabola,parabola,Nat.cast_sub le]
    ring
  rfl

theorem total_bound (lt : p < i) : 4*(p:ℤ)*i^2 ≤ 6*total p i := by
  have l := left_sum lt
  have r := right_sum lt
  have h := prefix_sum i p
  have u := prefix_sum i i
  rw [total]
  by_cases small : i ≤ 2*p
  · have same (j) (hj : j ∈ range (i+1)) :
        term p i j = 2*(if j ≤ p then parabola i j else 0) +
          2*(if i-j ≤ p then parabola i j else 0) := by
      unfold term w
      split_ifs <;> omega
    rw [sum_congr rfl same,sum_add_distrib,← mul_sum,← mul_sum,l,r]
    have b := mul_nonneg (show 0 ≤ (i:ℤ)-p by omega) (show 0 ≤ 2*(p:ℤ)-i by omega)
    nlinarith only [h,mul_nonneg (Int.natCast_nonneg p) b,
      mul_nonneg (Int.natCast_nonneg p) (show 0 ≤ 3*(i:ℤ)-3*p-1 by omega)]
  have same (j) (hj : j ∈ range (i+1)) :
      term p i j = parabola i j + (if j ≤ p then parabola i j else 0) +
        (if i-j ≤ p then parabola i j else 0) := by
    unfold term w
    split_ifs <;> omega
  rw [sum_congr rfl same,sum_add_distrib,sum_add_distrib,l,r]
  by_cases z : p = 0
  · subst p
    simp only [Nat.cast_zero,zero_mul] at h ⊢
    have h1 : 1 ≤ (i:ℤ) := by omega
    nlinarith only [u,h,mul_nonneg (show 0 ≤ (i:ℤ)^2-1 by nlinarith) (Int.natCast_nonneg i)]
  have pos : 0 ≤ (i:ℤ)-2*p := by omega
  have e := mul_nonneg pos (add_nonneg (sq_nonneg ((i:ℤ)-p)) (sq_nonneg (p:ℤ)))
  have f := mul_nonneg pos (show 0 ≤ 6*(p:ℤ)-1 by omega)
  nlinarith only [u,h,e,f,mul_nonneg (Int.natCast_nonneg p) (show 0 ≤ 6*(p:ℤ)-4 by omega)]

end HookAudit.Forms.Window
