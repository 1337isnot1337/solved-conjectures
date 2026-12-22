import Conjectures.GrinshpanPotential
import Conjectures.GrinshpanLebedevMilin

/-!
# Formal square root and its logarithmic derivative

Construct c with c(0) = 1 and c² = f/z, and its reciprocal h.
The logarithmic coefficients are those of z c' h with the initial
zero omitted. All coefficients inherit boundedness and local absolute
continuity from the original series.
-/

namespace Grinshpan.Flow.Milin
open Finset PowerSeries Radial Generating
noncomputable section

private def roots (F : Series) : ℕ → ℂ
  | 0 => 1
  | n+1 => (coeff (n+1) F -
      ∑ i : Fin n, roots F (i.val+1) * roots F (n-i.val)) / 2
termination_by n => n
decreasing_by all_goals omega

def root (F : Series) : Series := mk (roots (quotient F))

def reciprocal (F : Series) : Series := (1-J F) * root F

def logarithm (F : Series) : Series := euler (root F) * reciprocal F

def logCoeff (F : Series) (j : ℕ) := coeff (j+1) (logarithm F)

def inverseCoeff (F : Series) (j : ℕ) := coeff (j+1) (reciprocal F)

theorem root_zero (F : Series) : coeff 0 (root F) = 1 := by
  rw [root,coeff_mk,roots]

variable {F : Series}

theorem root_sq (h₁ : coeff 1 F = 1) : root F ^ 2 = quotient F := by
  ext n
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases n with
  | zero => simp [root_zero,quotient,h₁]
  | succ n =>
    rw [sum_range_succ,sum_range_succ',← Fin.sum_univ_eq_sum_range]
    simp only [Nat.add_sub_add_right,Nat.sub_self,Nat.sub_zero,root,coeff_mk,roots.eq_1,mul_one,
      one_mul]
    rw [roots.eq_2]
    ring

theorem reciprocal_mul (h₀ : constantCoeff F = 0) (h₁ : coeff 1 F = 1) :
    reciprocal F * root F = 1 := by
  rw [reciprocal,mul_assoc,← sq,root_sq h₁]
  apply X_mul_cancel
  rw [mul_left_comm,X_quotient h₀,equation h₀ h₁,mul_one]

theorem reciprocal_zero (h₀ : constantCoeff F = 0) (h₁ : coeff 1 F = 1) :
    coeff 0 (reciprocal F) = 1 := by
  have he := congrArg (coeff 0) (reciprocal_mul h₀ h₁)
  simpa [coeff_mul,root_zero] using he

theorem reciprocal_one (h₀ : constantCoeff F = 0) (h₁ : coeff 1 F = 1) :
    inverseCoeff F 0 = -coeff 2 F / 2 := by
  have he := congrArg (coeff 1) (reciprocal_mul h₀ h₁)
  have hc := congrArg (coeff 1) (root_sq h₁)
  simp [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,root_zero,reciprocal_zero h₀ h₁,quotient] at he hc
  rw [inverseCoeff,Nat.zero_add]
  linear_combination he - hc / 2

theorem logarithm_zero (F : Series) : coeff 0 (logarithm F) = 0 := by
  simp [logarithm,coeff_mul,euler]

theorem logarithmic (h₀ : constantCoeff F = 0) (h₁ : coeff 1 F = 1) :
    Logarithmic (root F) (logCoeff F) := by
  intro n
  have he : logarithm F * root F = euler (root F) := by
    rw [logarithm,mul_assoc,reciprocal_mul h₀ h₁,mul_one]
  have hh := congrArg (coeff (n+1)) he
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    logarithm_zero,zero_mul,add_zero,euler,coeff_mk,Nat.cast_succ] at hh
  simpa only [logCoeff,Nat.add_sub_add_right] using hh.symm

def tail (F : Series) : Series := mk fun j => inverseCoeff F (j+1)

theorem expand_reciprocal (h₀ : constantCoeff F = 0) (h₁ : coeff 1 F = 1) :
    1 - C (coeff 2 F / 2)*X + X^2 * tail F = reciprocal F := by
  ext j
  match j with
  | 0 => simp [reciprocal_zero h₀ h₁]
  | 1 =>
    have he : coeff 1 (reciprocal F) = -coeff 2 F / 2 := reciprocal_one h₀ h₁
    simp [he,coeff_X_pow_mul',neg_div]
  | j+2 => simp [coeff_X_pow_mul,tail,inverseCoeff]

variable {f : ℝ → Series}

theorem root_ac (hf : SeriesAC f) : SeriesAC (fun t => root (f t)) := by
  intro j
  simp only [root,coeff_mk]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp only [roots]; exact BoundedAC.const _
    | succ n =>
      have hq (t : ℝ) : coeff (n+1) (quotient (f t)) = coeff (n+1+1) (f t) :=
        coeff_mk _ _
      have hs := BoundedAC.sum univ (fun i : Fin n => fun t =>
        roots (quotient (f t)) (i.val+1) * roots (quotient (f t)) (n-i.val))
        fun i _ => (ih (i.val+1) (by omega)).mul (ih (n-i.val) (by omega))
      simp only [fun t => roots.eq_2 (quotient (f t)) n,hq,div_eq_mul_inv]
      exact ((hf (n+1+1)).sub hs).mul (BoundedAC.const ((2:ℂ)⁻¹))

theorem reciprocal_ac (hf : SeriesAC f) : SeriesAC (fun t => reciprocal (f t)) :=
  ((SeriesAC.const _).sub hf.reciprocal).mul (root_ac hf)

theorem logarithm_ac (hf : SeriesAC f) : SeriesAC (fun t => logarithm (f t)) := by
  have he : SeriesAC (fun t => euler (root (f t))) := by
    intro j
    simp only [euler,coeff_mk]
    exact (BoundedAC.const _).mul (root_ac hf j)
  exact he.mul (reciprocal_ac hf)

end
end Grinshpan.Flow.Milin
