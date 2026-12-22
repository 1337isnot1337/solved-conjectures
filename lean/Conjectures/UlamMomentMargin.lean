import Conjectures.UlamMomentGrowth
import Conjectures.UlamMomentNumbers

namespace Ulam.Moment
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n r K : ℕ} {U V W β D : ℝ}

open Many
variable {k m z u : ℕ}

theorem exponent_room (hk : 4 ≤ k) : 10*a k ≤ lam k := by
  have f : (4:ℝ) ≤ k := by exact_mod_cast hk
  have x : 0 < (k:ℝ) := by linarith
  have y : 0 < 3*(k:ℝ)-1 := by linarith
  unfold a lam
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) y]
  nlinarith

theorem size_cap (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) (upper : p n m ≤ (n:ℝ)^(-lam k+b k)) :
    s m ≤ (n:ℝ)^(1-3*a k) := by
  obtain ⟨pa,_,_,ba,_⟩ := exponents hk
  have pn : 0 < (n:ℝ) := by linarith
  apply (pow_le_pow_iff_left₀ (by unfold s; positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [cube,← rpow_mul_natCast pn.le]
  unfold p at upper
  refine ((div_le_iff₀ (by positivity : 0 < (n:ℝ)^3)).mp upper).trans ?_
  rw [← rpow_natCast (n:ℝ) 3,← rpow_add pn]
  apply rpow_le_rpow_of_exponent_le hn.le
  push_cast
  linarith [exponent_room hk]

def overhead (K : ℕ) : ℝ := 1000000000*((K:ℝ)+1)^2*4^K

theorem margin (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n)
    (upper : p n m ≤ (n:ℝ)^(-lam k+b k))
    (logcost : overhead K * log n ≤ (n:ℝ)^(a k))
    (support : (z:ℝ) ≤ 3*s m*log n) (avail : c/4*(n:ℝ)^(1-b k) ≤ u)
    (d : D ≤ (n:ℝ)^(a k/5)) :
    4*(K:ℝ)^2*z * (4^K*D/(u:ℝ)) ≤ (1/2:ℝ)^2 := by
  have pn : 0 < (n:ℝ) := by linarith
  have l : 0 < log n := by linarith
  have cp := c_pos
  have up : (0:ℝ) < u := lt_of_lt_of_le (by positivity) avail
  have small := size_cap hk hn upper
  obtain ⟨ap,_,_,ba,_⟩ := exponents hk
  have e : (n:ℝ)^(a k)*(n:ℝ)^(1-3*a k)*(n:ℝ)^(a k/5) ≤ (n:ℝ)^(1-b k) := by
    rw [← rpow_add pn,← rpow_add pn]
    exact rpow_le_rpow_of_exponent_le hn.le (by linarith)
  have f : 12*(K:ℝ)^2*4^K ≤ c/16*overhead K := by
    unfold overhead c
    rw [← mul_assoc _ _ ((4:ℝ)^K)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) K]) (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ up]
  calc
    _ ≤ 4*(K:ℝ)^2*z * (4^K*(n:ℝ)^(a k/5)) := by gcongr
    _ ≤ 4*(K:ℝ)^2*(3*(n:ℝ)^(1-3*a k)*log n) * (4^K*(n:ℝ)^(a k/5)) := by
      gcongr
      exact support.trans (by gcongr)
    _ = 12*(K:ℝ)^2*4^K*log n*(n:ℝ)^(1-3*a k)*(n:ℝ)^(a k/5) := by ring
    _ ≤ c/16*overhead K*log n*(n:ℝ)^(1-3*a k)*(n:ℝ)^(a k/5) := by gcongr
    _ = c/16*(overhead K*log n)*(n:ℝ)^(1-3*a k)*(n:ℝ)^(a k/5) := by ring
    _ ≤ c/16*(n:ℝ)^(a k)*(n:ℝ)^(1-3*a k)*(n:ℝ)^(a k/5) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left e cp.le,avail]

end
end Ulam.Moment
