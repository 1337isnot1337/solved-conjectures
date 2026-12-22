import Conjectures.GrinshpanLebedevMilin
import Conjectures.GrinshpanGenerating

/-!
# Products of the reciprocal-root error

Here e is the series after removing the leading z from the error in
the quadratic proof. The weighted area inequality implies a squared
coefficient prefix bound δ² for e². Convolution then replaces the
triple sum V in the third-difference argument by (N−2)(N−1)/2.
The coefficient bound for c²−(1−z)⁻² replaces U by (N−1)^(3/2).
-/

namespace Grinshpan.Flow.Milin
open Finset PowerSeries Generating
noncomputable section

variable {c e : Series} {δ : ℝ}

def Weighted (e : Series) (δ : ℝ) := ∀ n : ℕ,
  ∑ j ∈ range (n+1), (2*(j:ℝ)+1)*‖coeff j e‖^2 ≤ δ

private def energy (e : Series) : PowerSeries ℝ :=
  mk fun j => (2*(j:ℝ)+1)*‖coeff j e‖^2

theorem Weighted.bound (he : Weighted e δ) (j : ℕ) :
    (2*(j:ℝ)+1)*‖coeff j e‖^2 ≤ δ := by
  have hh := he j
  rw [sum_range_succ] at hh
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ => by positivity)).trans hh

theorem Weighted.nn (he : Weighted e δ) : 0 ≤ δ :=
  le_trans (by positivity) (he.bound 0)

theorem Weighted.prefix (he : Weighted e δ) (n : ℕ) :
    ∑ j ∈ range (n+1), ‖coeff j e‖^2 ≤ δ := by
  refine (sum_le_sum ?_).trans (he n)
  intro j _
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) j])

private theorem square_point (e : Series) (n : ℕ) :
    ‖coeff n (e^2)‖^2 ≤ coeff n (energy e ^ 2) := by
  rw [sq e,sq (energy e),coeff_mul,coeff_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq (antidiagonal n) (fun _ => (1:ℝ))
    (fun ij => ‖coeff ij.1 e * coeff ij.2 e‖)
  simp only [one_mul,one_pow,sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,mul_one,
    Nat.cast_succ,mul_sum] at h
  refine h.trans (sum_le_sum ?_)
  intro ij hij
  have hn : (n:ℝ) = ij.1 + (ij.2:ℝ) := by
    rw [← Nat.cast_add,mem_antidiagonal.mp hij]
  have hw : (n:ℝ)+1 ≤ (2*(ij.1:ℝ)+1)*(2*(ij.2:ℝ)+1) := by
    rw [hn]
    nlinarith [Nat.cast_nonneg (α := ℝ) ij.1,Nat.cast_nonneg (α := ℝ) ij.2]
  rw [energy,coeff_mk,coeff_mk,norm_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ ‖coeff ij.1 e‖^2 * ‖coeff ij.2 e‖^2)).trans_eq ?_
  ring

theorem Weighted.square (he : Weighted e δ) (n : ℕ) :
    ∑ j ∈ range (n+1), ‖coeff j (e^2)‖^2 ≤ δ^2 := by
  have hp (u : PowerSeries ℝ) (k : ℕ) :
      coeff k (u*mk 1) = ∑ i ∈ range (k+1), coeff i u := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  have hb (k : ℕ) : coeff k (energy e*mk 1) ≤ δ := by
    rw [hp]
    simpa only [energy,coeff_mk] using he k
  have hn : Nonnegative (C δ * mk 1 - energy e * mk 1) := by
    intro k
    rw [map_sub,coeff_C_mul,coeff_mk,Pi.one_apply,mul_one,sub_nonneg]
    exact hb k
  have hu : Nonnegative (energy e) := by
    intro k
    rw [energy,coeff_mk]
    positivity
  have ht := hu.mul hn n
  rw [mul_sub,mul_left_comm (energy e) (C δ),← mul_assoc (energy e) (energy e),
    ← sq,map_sub,coeff_C_mul,sub_nonneg] at ht
  refine (sum_le_sum fun i _ => square_point e i).trans ?_
  rw [← hp,sq δ]
  exact ht.trans (mul_le_mul_of_nonneg_left (hb n) he.nn)

private theorem pair (a b : Series) (n : ℕ) :
    ‖coeff n (a*b)‖^2 ≤
      (∑ j ∈ range (n+1), ‖coeff j a‖^2)*(∑ j ∈ range (n+1), ‖coeff j b‖^2) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact convolution_bound (fun i => coeff i a) (fun i => coeff i b) n

theorem Weighted.square_root (he : Weighted e δ) (hc : Root.Prefix c) (n : ℕ) :
    ‖coeff n (e^2*c)‖^2 ≤ δ^2*((n:ℝ)+1) :=
  (pair _ _ n).trans (mul_le_mul (he.square n) (hc n)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem Weighted.cube (he : Weighted e δ) (n : ℕ) :
    ‖coeff n (e^3)‖^2 ≤ δ^3 := by
  rw [pow_succ,pow_succ δ]
  exact (pair _ _ n).trans (mul_le_mul (he.square n) (he.prefix n)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

private theorem triangle (n : ℕ) :
    (∑ i ∈ range (n+1), ((i:ℝ)+1)) = ((n:ℝ)+1)*(n+2)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem Weighted.cube_direct (he : Weighted e δ) (hc : Major (c^2) kernel)
    (n : ℕ) :
    ‖coeff n (e^3*c^2)‖ ≤ δ*Real.sqrt δ * (((n:ℝ)+1)*(n+2)/2) := by
  rw [mul_comm (e^3),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← triangle,mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  have ht : ‖coeff (n-i) (e^3)‖ ≤ δ*Real.sqrt δ := by
    have hz := he.nn
    have hs : (δ*Real.sqrt δ)^2 = δ^3 := by rw [mul_pow,Real.sq_sqrt hz]; ring
    exact le_of_sq_le_sq ((he.cube (n-i)).trans_eq hs.symm) (by positivity)
  rw [norm_mul,mul_comm]
  have hh := hc i
  rw [kernel_coeff] at hh
  exact mul_le_mul ht hh (norm_nonneg _) ((norm_nonneg _).trans ht)

private def R : Series := mk 1

private theorem root_prefix (hp : Root.Prefix c) : Major (c*R) kernel := by
  intro n
  have h := pair c R n
  simp [R] at h
  rw [kernel_coeff,R]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith only [h,mul_le_mul_of_nonneg_right (hp n) (by positivity : 0 ≤ (n:ℝ)+1)]

private theorem major_R : Major R (mk 1) := by
  intro n
  simp [R]

private theorem factor (hp : Root.Prefix c) (hc : Major (c^2) kernel) (n : ℕ) :
    ‖coeff n (c^2*R + c*R^2)‖ ≤ ((n:ℝ)+1)*(n+2) := by
  have h := ((hc.mul major_R).add ((root_prefix hp).mul major_R)) n
  rw [mul_assoc c,← sq] at h
  refine h.trans ?_
  rw [map_add,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [kernel_coeff,coeff_mk,Pi.one_apply,mul_one,triangle]
  linarith

private theorem factor_identity (hr : (1-X+X*e)*c = 1) :
    c^2 - R^2 = -(X*(e*(c^2*R + c*R^2))) := by
  have hx : R*(1-X) = 1 := mk_one_mul_one_sub_eq_one ℂ
  linear_combination (c+R)*(R*hr-c*hx)

theorem Weighted.discrepancy (he : Weighted e δ) (hp : Root.Prefix c)
    (hc : Major (c^2) kernel) (hr : (1-X+X*e)*c = 1) (n : ℕ) :
    ‖coeff (n+1) (c^2) - ((n:ℂ)+2)‖^2 ≤ δ*((n:ℝ)+2)^2*(n+1)^3 := by
  have ht : coeff (n+1) (R^2) = (n:ℂ)+2 := by
    rw [R,mk_one_pow_eq_mk_choose_add ℂ 1,coeff_mk,Nat.choose_one_right]
    push_cast
    ring
  rw [← ht,← map_sub,factor_identity hr,map_neg,norm_neg,coeff_succ_X_mul]
  have hd := he.nn
  have hu : (∑ j ∈ range (n+1), ‖coeff j (c^2*R + c*R^2)‖^2) ≤
      ((n:ℝ)+1)*(((n:ℝ)+1)*(n+2))^2 := by
    have ha : ((n:ℝ)+1)*(((n:ℝ)+1)*(n+2))^2 =
        ∑ _i ∈ range (n+1), (((n:ℝ)+1)*(n+2))^2 := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    rw [ha]
    refine sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ((factor hp hc i).trans ?_) 2
    have hh : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  refine (pair _ _ _).trans ((mul_le_mul (he.prefix n) hu
    (sum_nonneg fun _ _ => sq_nonneg _) hd).trans_eq ?_)
  ring

end
end Grinshpan.Flow.Milin
