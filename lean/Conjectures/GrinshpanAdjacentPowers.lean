import Conjectures.GrinshpanKoebe
import Conjectures.GrinshpanEnergy
import Mathlib.Tactic.LinearCombination

/-!
# Adjacent powers from a single-part estimate

The Euler operator counts the size of the distinguished part in the
coefficient convolution. The product rule then implements the averaging
over positions in Section 3 of the linear index argument.
-/

namespace Grinshpan.Linear
open Finset PowerSeries
noncomputable section

variable {R : Type} [CommRing R]

private def D (f : PowerSeries R) : PowerSeries R := mk fun n => (n:R) * coeff n f

private theorem product_rule (f g : PowerSeries R) : D (f*g) = D f*g + f*D g := by
  ext n
  simp only [D,coeff_mk,coeff_mul,map_add,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun ij hij => ?_
  have he : (n:R) = (ij.1:R)+ij.2 := by rw [← Nat.cast_add,mem_antidiagonal.mp hij]
  rw [he]
  ring

private theorem power_rule (f : PowerSeries R) (j : ℕ) :
    D (f^(j+1)) = C ((j:R)+1)*(D f * f^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ f (j+1),product_rule,ih,pow_succ,Nat.cast_succ]
    simp only [map_add,map_one]
    ring

private def mix (a : R) (f : PowerSeries R) :=
  C a * (D (f^2) + C 17 * f^2) - C 3 * (D f - f)

private theorem coefficient (a : R) (f : PowerSeries R) (n : ℕ) :
    coeff n (mix a f) =
      a*((n:R)+17)*coeff n (f^2) - 3*((n:R)-1)*coeff n f := by
  simp only [mix,map_sub,map_add,coeff_C_mul,D,coeff_mk]
  ring

private theorem scaled (a : R) (f : PowerSeries R) (j n : ℕ) :
    (((j:R)+2)*(j+1)) * coeff n (mix a f * f^j) =
      (2*n*((j:R)+1)+17*(j+2)*(j+1)) * (a * coeff n (f^(j+2))) -
      (3*(j+2)*((n:R)-(j+1))) * coeff n (f^(j+1)) := by
  have he : mix a f * f^j =
      C a * (C 2 * (D f * f^(j+1)) + C 17 * f^(j+2)) -
      C 3 * (D f * f^j - f^(j+1)) := by
    rw [mix,sq f,product_rule,pow_succ f (j+1),pow_succ]
    simp only [map_ofNat]
    ring
  have hp (i : ℕ) : (n:R) * coeff n (f^(i+1)) =
      ((i:R)+1) * coeff n (D f * f^i) := by
    have h := congrArg (coeff n) (power_rule f i)
    rw [D,coeff_mk,coeff_C_mul] at h
    exact h
  rw [he,map_sub,coeff_C_mul,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,map_sub]
  have h := hp (j+1)
  rw [Nat.cast_succ] at h
  linear_combination -2*((j:R)+1)*a*h + 3*(j+2)*hp j

variable {f : PowerSeries ℂ} {p n : ℕ}

/-- Cleared form of (3), after taking the supremum over the phase.
Multiplication by 3(m−1) replaces λ/2 with m+17. -/
def Split (f : PowerSeries ℂ) :=
  ∀ m : ℕ, 2 ≤ m →
    ‖coeff 2 f*((m:ℂ)+17)*coeff m (f^2) - 3*((m:ℂ)-1)*coeff m f‖ ≤
      2*((m:ℝ)+17)*coeff m (koebe^2) - 3*((m:ℝ)-1)*coeff m koebe

private theorem major (h₀ : constantCoeff f = 0) (hs : Split f) :
    Major (mix (coeff 2 f) f) (mix 2 koebe) := by
  intro m
  rw [coefficient,coefficient]
  by_cases hm : 2 ≤ m
  · exact hs m hm
  rw [power_zero h₀ (by omega : m < 2),power_zero koebe_zero (by omega : m < 2)]
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl|rfl <;> simp [h₀,koebe_zero]

private theorem extend {x y : ℂ} {u v A B : ℝ} (hx : ‖x‖ ≤ 2*u)
    (hb : 0 < B) (hab : A ≤ B)
    (hm : ‖(A:ℂ)*x - B*y‖ ≤ A*(2*u)-B*v) : ‖x-y‖ ≤ 2*u-v := by
  apply le_of_mul_le_mul_left _ hb
  have he : B*‖x-y‖ = ‖(B:ℂ)*(x-y)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.le]
  rw [he,
    show (B:ℂ)*(x-y) = ((A:ℂ)*x - B*y) + ((B-A:ℝ):ℂ)*x by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  nlinarith only [hm,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hab)]

/-- Equation (8) at the exact threshold (20). -/
theorem adjacent (h₀ : constantCoeff f = 0) (hf : Major f koebe) (hs : Split f)
    (hp : 2 ≤ p) (hn : p < n) (ht : 20*p*(p-1) ≤ n*(p+2)) :
    ‖coeff 2 f * coeff n (f^p) - coeff n (f^(p-1))‖ ≤
      2 * coeff n (koebe^p) - coeff n (koebe^(p-1)) := by
  obtain _|_|j := p
  · omega
  · omega
  rw [show j+2-1 = j+1 by omega]
  have hm := ((major h₀ hs).mul (hf.pow j)) n
  have hx : ‖coeff 2 f * coeff n (f^(j+2))‖ ≤ 2 * coeff n (koebe^(j+2)) := by
    rw [norm_mul]
    have he : coeff 2 koebe = 2 := by
      rw [show koebe = X*kernel from rfl,coeff_succ_X_mul,kernel_coeff]
      norm_num
    exact mul_le_mul ((hf 2).trans_eq he) (hf.pow _ _) (norm_nonneg _) (by norm_num)
  let A := 2*n*((j:ℝ)+1)+17*(j+2)*(j+1)
  let B := 3*((j:ℝ)+2)*((n:ℝ)-(j+1))
  rw [show j+2-1 = j+1 by omega] at ht
  have ha : A ≤ B := by
    have he : 20*((j:ℝ)+2)*(j+1) ≤ n*(j+2+2) := by exact_mod_cast ht
    unfold A B
    linarith only [he]
  have hb : 0 < B := by
    have : (j:ℝ)+1 < n := by exact_mod_cast (by omega : j+1 < n)
    unfold B
    exact mul_pos (by positivity) (sub_pos.mpr this)
  apply extend hx hb ha
  have hu := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ ((j:ℝ)+2)*(j+1))
  have he : ‖((((j:ℝ)+2)*(j+1):ℝ):ℂ)‖ = ((j:ℝ)+2)*(j+1) := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hu' : ((j:ℝ)+2)*(j+1)*‖coeff n (mix (coeff 2 f) f * f^j)‖ =
      ‖((((j:ℝ)+2)*(j+1):ℝ):ℂ) * coeff n (mix (coeff 2 f) f * f^j)‖ := by
    rw [norm_mul,he]
  rw [hu'] at hu
  unfold A B
  push_cast at hu ⊢
  rw [scaled,scaled] at hu
  exact hu

end
end Grinshpan.Linear
