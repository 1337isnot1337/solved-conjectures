import Conjectures.GrinshpanCore

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def Nonnegative (F : PowerSeries ℝ) := ∀ n, 0 ≤ coeff n F
def moduli (f : PowerSeries ℂ) : PowerSeries ℝ := mk fun n => ‖coeff n f‖
def kernel : PowerSeries ℝ := (mk 1)^2
def Convex (F : PowerSeries ℝ) := ∃ U, Nonnegative U ∧ F = kernel * U
def Energy (f : PowerSeries ℂ) (F : PowerSeries ℝ) :=
  Nonnegative (kernel * (F-moduli f))
def Local (f : PowerSeries ℂ) (F : PowerSeries ℝ) (m : ℕ) :=
  ∀ i ≤ m, ‖coeff i f‖ ≤ coeff i F

theorem kernel_coeff (n : ℕ) : coeff n kernel = n+1 := by
  rw [kernel,mk_one_pow_eq_mk_choose_add ℝ 1,coeff_mk,Nat.choose_one_right,Nat.cast_add,
    Nat.cast_one,add_comm]

theorem moduli_nn (f : PowerSeries ℂ) : Major f (moduli f) := by
  intro n
  rw [moduli,coeff_mk]

theorem Nonnegative.mul (hF : Nonnegative F) (hG : Nonnegative G) :
    Nonnegative (F*G) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hF _) (hG _)

theorem Energy.product (h : Energy f F) (hc : Convex G) (hg : Major g G) :
    Major (f*g) (F*G) := by
  intro n
  refine (((moduli_nn f).mul hg) n).trans ?_
  obtain ⟨U,hU,he⟩ := hc
  have ht := Nonnegative.mul h hU n
  rw [mul_right_comm,mul_sub,map_sub] at ht
  rw [he,mul_comm F,mul_comm (moduli f)]
  exact sub_nonneg.mp ht

theorem Local.product (h : Local f F m) (hg : Major g G) :
    ‖coeff m (f*g)‖ ≤ coeff m (F*G) := by
  rw [coeff_mul,coeff_mul]
  refine norm_sum_le_of_le _ fun ij hij => ?_
  have hi : ij.1 ≤ m := Nat.le.intro (mem_antidiagonal.mp hij)
  rw [norm_mul]
  exact mul_le_mul (h _ hi) (hg _) (norm_nonneg _) ((norm_nonneg _).trans (h _ hi))

end
end Grinshpan
