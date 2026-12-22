import Conjectures.GrinshpanPay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {R : ℝ → ℕ → ℂ} {T : ℝ → ℕ → ℝ} {x : ℝ}

open scoped ComplexConjugate

theorem inner_eq (u v : ℂ) : inner ℝ u v = (u * conj v).re := by
  have h := norm_add_sq_real u v
  rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_add] at h
  linarith

theorem deficit_deriv {f : ℝ → ℂ} {z : ℂ} {d : ℝ}
    (hf : HasDerivAt f (d • z) x) :
    HasDerivAt (fun s => deficit (f s)) (rate d (f x) z) x := by
  have h := hf.norm_sq.const_sub 1
  rw [real_inner_smul_right,inner_eq,← mul_assoc] at h
  exact h

def potential (a : Parameters) (m : ℕ) (R : ℝ → ℕ → ℂ) (T : ℝ → ℕ → ℝ) (s : ℝ) :=
  ∑ j ∈ range (m+1), a.h j * ((T s j + T s (j+1)) * deficit (R s j))

def Equations (a : Parameters) (m : ℕ) (R : ℝ → ℕ → ℂ) (T : ℝ → ℕ → ℝ)
    (x : ℝ) (z : ℕ → ℂ) :=
  ∀ j ≤ m, HasDerivAt (fun s => R s j) (a.d j • z j) x ∧
    HasDerivAt (fun s => T s j + T s (j+1)) (a.d j*T x j - a.e j*T x (j+1)) x

theorem derivative (h : Equations a m R T x z) :
    deriv (potential a m R T) x = ∑ j ∈ range (m+1), slope a (R x) z (T x) j := by
  apply HasDerivAt.deriv
  unfold potential
  apply HasDerivAt.fun_sum
  intro j hj
  obtain ⟨hr,ht⟩ := h j (Nat.le_of_lt_succ (mem_range.mp hj))
  exact (ht.mul (deficit_deriv hr)).const_mul _

end
end Grinshpan.Flow
