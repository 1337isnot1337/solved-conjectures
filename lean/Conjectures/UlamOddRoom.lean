import Conjectures.UlamOddBinomial
import Mathlib.NumberTheory.Bertrand

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

theorem room (hd : 2 ≤ d) (big : (2*factor d^2)^3 ≤ (n:ℝ))
    (hx : 1 ≤ x) (xt : x^(d+1) ≤ n) (hs : (s:ℝ) ≤ factor d*x) :
    2*s^2 ≤ n := by
  have f := factor_one d
  have p : 0 < factor d := by linarith
  have x3 := (pow_le_pow_right₀ hx (show 3 ≤ d+1 by omega)).trans xt
  have pp : (2*(s:ℝ)^2)^3 ≤ (n:ℝ)^3 := by
    calc
      _ ≤ (2*(factor d*x)^2)^3 := by gcongr
      _ = (2*factor d^2)^3*(x^3)^2 := by ring
      _ ≤ (n:ℝ)*(n:ℝ)^2 := by gcongr
      _ = _ := by ring
  exact_mod_cast le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity : (0:ℝ) ≤ n) pp

theorem choose_prime (hs : 0 < s) (fit : 2*s^2 ≤ n) :
    ∃ b : ℕ, b.Prime ∧ s ≤ b ∧ s*b ≤ n ∧ n ≤ 2*b*s := by
  have z : s ≤ n/(2*s) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    rw [show s*(2*s) = 2*s^2 by ring]
    exact fit)
  obtain ⟨b,p,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul _ (by omega : n/(2*s) ≠ 0)
  refine ⟨b,p,by omega,?_,?_⟩
  · refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [← mul_assoc,mul_comm s 2,mul_comm]
    exact Nat.div_mul_le_self _ _
  have e := (Nat.div_lt_iff_lt_mul (by positivity)).mp l
  rw [show 2*b*s = b*(2*s) by ring]
  exact e.le

end
end Ulam.Odd.Construction
