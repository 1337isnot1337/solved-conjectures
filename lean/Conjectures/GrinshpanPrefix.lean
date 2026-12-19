import Conjectures.GrinshpanEnergy
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace Grinshpan.Root
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {c : PowerSeries ℂ} {r : ℕ}

def L (r : ℕ) : PowerSeries ℝ := (mk 1)^r
def B (r n : ℕ) : ℝ := coeff n (L r)
def sqCoeff (c : PowerSeries ℂ) : PowerSeries ℝ := mk fun i => ‖coeff i c‖ ^ 2

def Prefix (c : PowerSeries ℂ) :=
  ∀ n : ℕ, (∑ i ∈ range (n+1), ‖coeff i c‖ ^ 2) ≤ (n:ℝ)+1

theorem L_nn (r : ℕ) : Nonnegative (L r) := by
  intro n
  cases r with
  | zero => simp only [L,pow_zero,coeff_one]; split <;> simp
  | succ r =>
    rw [L,mk_one_pow_eq_mk_choose_add,coeff_mk]
    positivity

theorem binomial (r n : ℕ) : B (r+1) n = ((r+n).choose n : ℝ) := by
  rw [B,L,mk_one_pow_eq_mk_choose_add,coeff_mk]
  congr 1
  exact Nat.choose_symm_add

theorem positive (hr : 0 < r) (n : ℕ) : 0 < B r n := by
  obtain _|r := r
  · omega
  rw [binomial]
  exact_mod_cast Nat.choose_pos (show n ≤ r+n by omega)

theorem L_succ (r : ℕ) : L (r+1) = mk 1 * L r := by rw [L,L,pow_succ']

theorem weighted (h : Prefix c) (hr : 1 ≤ r) (n : ℕ) :
    coeff n (sqCoeff c * L r) ≤ B (r+1) n := by
  have ht : Nonnegative (kernel - sqCoeff c * mk 1) := by
    intro m
    rw [map_sub,kernel_coeff,sub_nonneg,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa [sqCoeff] using h m
  have hu := Nonnegative.mul ht (L_nn (r-1)) n
  rw [sub_mul,map_sub,sub_nonneg,mul_assoc (sqCoeff c),← L_succ,
    Nat.sub_add_cancel hr,kernel,L,L,← pow_add,show 2+(r-1)=r+1 by omega] at hu
  exact hu

end
end Grinshpan.Root
