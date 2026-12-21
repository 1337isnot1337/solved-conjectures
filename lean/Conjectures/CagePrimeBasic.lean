import Conjectures.MooreRootsBasic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The squares of the path eigenvalues at length 256 are all obtained
from primitive 257th roots by the same polynomial. -/

namespace MooreGap.Cage.Prime
open Polynomial
noncomputable section

def turn (i : Fin 256) : ℂ :=
  Complex.exp (((2 * Roots.theta i : ℝ) : ℂ) * Complex.I)

theorem primitive (i : Fin 256) : IsPrimitiveRoot (turn i) 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have hc : (i.val+1).Coprime 257 := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro h
    have := Nat.le_of_dvd (Nat.succ_pos _) h
    omega
  have he := Complex.isPrimitiveRoot_exp_of_coprime (i.val+1) 257 (by decide) hc
  unfold turn Roots.theta
  convert he using 2
  push_cast
  ring

theorem turn_sum (i : Fin 256) :
    (((Roots.alpha i)^2 : ℝ) : ℂ) = 2 + turn i + turn i ^ 256 := by
  have hinv : turn i ^ 256 = (turn i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact (primitive i).pow_eq_one
  have trig : (Roots.alpha i)^2 = 2 + 2 * Real.cos (2 * Roots.theta i) := by
    rw [Roots.alpha,Real.cos_two_mul]
    ring
  rw [trig,hinv,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_cos,Complex.two_cos,neg_mul,Complex.exp_neg,add_assoc]
  rfl

end
end MooreGap.Cage.Prime
