import Conjectures.UlamLowBasic
import Conjectures.UlamMomentMargin
import Conjectures.UlamManyAsymptotic

namespace Ulam.Low
open Finset Function Real Filter Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k : ℕ} {i j : Fin k} {S : Fin k → Side n}

/-- Multiplicative slack for the three possible coincidence counts. -/
structure Good (k n m : ℕ) : Prop where
  hk : 4 ≤ k
  nn : 1 < (n:ℝ)
  pm : 0 < m
  log_one : 1 ≤ log n
  cap : p n m ≤ 1
  zero : s m*log n*(n:ℝ)^b k ≤ n
  one : s m*log n*((n:ℝ)^b k)^(k-1) ≤ (n:ℝ)^2*(p n m)^2
  two : log n*(n:ℝ)^(-a k) ≤ μ k n m

theorem one_margin (hk : 4 ≤ k) (hn : 1 < (n:ℝ))
    (lo : (n:ℝ)^(-lam k - b k) ≤ p n m) (hi : p n m ≤ (n:ℝ)^(-lam k + b k))
    (lc : log n ≤ (n:ℝ)^(1/100:ℝ)) :
    s m*log n*((n:ℝ)^b k)^(k-1) ≤ (n:ℝ)^2*(p n m)^2 := by
  have pn : 0 < (n:ℝ) := by linarith
  have l := log_pos hn
  have small : s m ≤ (n:ℝ)^(1+(-lam k+b k)/3) := by
    apply (pow_le_pow_iff_left₀ (by unfold s; positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [cube,← rpow_mul_natCast pn.le]
    unfold p at hi
    refine ((div_le_iff₀ (by positivity : 0 < (n:ℝ)^3)).mp hi).trans_eq ?_
    rw [← rpow_natCast (n:ℝ) 3,← rpow_add pn]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (n:ℝ)^(1+(-lam k+b k)/3)*(n:ℝ)^(1/100:ℝ)*((n:ℝ)^b k)^(k-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul small lc l.le (by positivity)) (by positivity)
    _ ≤ (n:ℝ)^2*((n:ℝ)^(-lam k - b k))^2 := by
      rw [← rpow_add pn,← rpow_mul_natCast pn.le,← rpow_add pn,← rpow_natCast (n:ℝ) 2,
        ← rpow_mul_natCast pn.le,← rpow_add pn]
      apply rpow_le_rpow_of_exponent_le hn.le
      obtain ⟨ap,_,_,_,_,ab,_⟩ := margins hk
      have h : a k*((k-1:ℕ):ℝ) ≥ 0 := by positivity
      obtain ⟨_,ub,_,ba,_⟩ := Moment.exponents hk
      norm_num only [Nat.cast_ofNat]
      linarith [(coefficient hk).2.1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo _) (by positivity)

end
end Ulam.Low
