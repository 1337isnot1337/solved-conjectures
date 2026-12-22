import Conjectures.GrinshpanSymmetricPower
import Conjectures.GrinshpanWeightCurve

/-!
# Nonnegativity of the Weinstein coefficients

Take the two reflections with rows (u,v),(v,-u) and (u,v/z),(vz,-u),
where u² = 1-s and v² = s. The determinant of their product is one.
In degree n its symmetric power has the desired Chebyshev trace.
The second reflection scales the (j,i) entry by z^(j-i). Transposition
of the first one makes each coefficient a sum of nonnegative products.
Multiplying by z^n permits ordinary polynomial coefficient extraction.
-/

namespace Grinshpan.Flow.Weinstein
open Finset Polynomial SymmetricPower
noncomputable section

variable {n i j k : ℕ} {u v : ℝ} {z : ℂ}

private theorem entry_real (u v : ℝ) (n i j : ℕ) :
    entry (u:ℂ) v v (-u) n i j = ((entry u v v (-u) n i j : ℝ):ℂ) := by
  have he : (column u v v (-u) n j).map Complex.ofRealHom =
      column (u:ℂ) v v (-u) n j := by
    simp [column,form,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow]
  unfold entry
  rw [← he,coeff_map]
  rfl

private def term (u v : ℝ) (n i j : ℕ) :=
  entry u v v (-u) n i j * entry u v v (-u) n j i

private theorem term_nonneg (u v : ℝ) (hi : i ≤ n) (hj : j ≤ n) : 0 ≤ term u v n i j := by
  have ht := SymmetricPower.transpose u v v (-u) hi hj
  have hp : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi
  have he : (n.choose i:ℝ) * term u v n i j =
      n.choose j * entry u v v (-u) n i j ^ 2 := by
    rw [term,mul_left_comm,← ht]
    ring
  apply nonneg_of_mul_nonneg_right _ hp
  rw [he]
  positivity

private theorem conjugate_entry (a b c d : ℂ) (hz : z ≠ 0) (hi : i ≤ n) (hj : j ≤ n) :
    entry a (b/z) (c*z) d n j i = z^((j:ℤ)-i) * entry a b c d n j i := by
  have e := substitute a b c d (C z*X) 1 hi
  have ha : C a*(C z*X) + C b*1 = C z * form a (b/z) := by
    rw [form,mul_add,← map_mul,mul_div_cancel₀ _ hz]
    ring
  have hc : C c*(C z*X) + C d*1 = form (c*z) d := by rw [form,map_mul]; ring
  rw [ha,hc,mul_pow,mul_assoc,← C_pow] at e
  have he := congrArg (fun P : Polynomial ℂ => P.coeff j) e
  rw [finsetSum_coeff,coeff_C_mul,sum_eq_single_of_mem j (mem_range.mpr (by omega))] at he
  · rw [one_pow,mul_one,mul_pow,← C_pow,coeff_C_mul,coeff_C_mul_X_pow,ite_eq_left rfl] at he
    apply mul_left_cancel₀ (pow_ne_zero i hz)
    rw [← mul_assoc,← zpow_natCast,← zpow_add₀ hz,add_sub_cancel,zpow_natCast]
    exact he.symm.trans (mul_comm _ _)
  intro k _ h
  rw [one_pow,mul_one,mul_pow,← C_pow,coeff_C_mul,coeff_C_mul_X_pow,
    ite_eq_right (Ne.symm h),mul_zero]

private theorem trace_U {a b c d x : ℂ} (ht : a+d = 2*x) (hd : a*d-b*c = 1) (n : ℕ) :
    tr a b c d n = U x n := by
  induction n using Nat.twoStepInduction with
  | zero => exact tr_zero _ _ _ _
  | one => exact (tr_one _ _ _ _).trans ht
  | more n ih₀ ih₁ => rw [trace_recurrence,ht,hd,one_mul,ih₀,ih₁,U]

private theorem det_product (a b c d e f g h : ℂ) :
    (a*e+b*g)*(c*f+d*h) - (a*f+b*h)*(c*e+d*g) = (a*d-b*c)*(e*h-f*g) := by ring

private theorem product_formula (n : ℕ) (t : ℝ) (hz : z ≠ 0)
    (hu : u^2 = 1-Real.exp t) (hv : v^2 = Real.exp t) :
    fourier n z t =
      ∑ j ∈ range (n+1), ∑ i ∈ range (n+1), (term u v n i j:ℂ) * z^((j:ℤ)-i) := by
  have hu' : (u:ℂ)^2 = 1-Real.exp t := by exact_mod_cast hu
  have hv' : (v:ℂ)^2 = Real.exp t := by exact_mod_cast hv
  have h₀ : (u:ℂ)*(-u)-v*v = -1 := by linear_combination -hu' - hv'
  have h₁ : (u:ℂ)*(-u)-v/z*(v*z) = -1 := by
    rw [mul_comm (v:ℂ) z,← mul_assoc,div_mul_cancel₀ _ hz,h₀]
  have ht : (u:ℂ)*u + v*(v*z) + (v*(v/z)+(-u)*(-u)) =
      2*(1-(Real.exp t:ℂ)+(Real.exp t:ℂ)*(z+z⁻¹)/2) := by
    rw [div_eq_mul_inv]
    linear_combination 2*hu' + (z+z⁻¹)*hv'
  have hd := det_product (u:ℂ) v v (-u) u (v/z) (v*z) (-u)
  rw [h₀,h₁,neg_one_mul,neg_neg] at hd
  rw [fourier_eq _ hz,← trace_U ht hd,trace_product]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [conjugate_entry _ _ _ _ hz (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)),entry_real,entry_real,term,Complex.ofReal_mul]
  ring

private def left (n : ℕ) (t : ℝ) : Polynomial ℂ :=
  ∑ k ∈ Icc (-(n:ℤ)) n, C (W n k t:ℂ) * X^((n:ℤ)+k).toNat

private def right (n : ℕ) (u v : ℝ) : Polynomial ℂ :=
  ∑ j ∈ range (n+1), ∑ i ∈ range (n+1), C (term u v n i j:ℂ) * X^(n+j-i)

private theorem polynomial_identity (n : ℕ) (t : ℝ)
    (hu : u^2 = 1-Real.exp t) (hv : v^2 = Real.exp t) :
    left n t = right n u v := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
  apply Polynomial.funext
  intro z
  rw [eval_mul,eval_mul,eval_X]
  by_cases hz : z = 0
  · rw [hz,zero_mul,zero_mul]
  congr 1
  calc
    _ = z^n * fourier n z t := by
      rw [left,eval_finsetSum,fourier,mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have := mem_Icc.mp hk
      rw [eval_mul,eval_C,eval_pow,eval_X,← zpow_natCast,Int.toNat_of_nonneg (by omega),
        zpow_add₀ hz,zpow_natCast]
      ring
    _ = _ := by
      rw [product_formula n t hz hu hv,mul_sum,right,eval_finsetSum]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_sum,eval_finsetSum]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [eval_mul,eval_C,eval_pow,eval_X,mul_left_comm,← zpow_natCast,← zpow_add₀ hz,
        show (n:ℤ)+(j-i)=((n+j-i:ℕ):ℤ) by omega,zpow_natCast]

private theorem left_coeff (hk : k ≤ n) (t : ℝ) :
    (left n t).coeff (n+k) = (W n k t:ℂ) := by
  rw [left,finsetSum_coeff,sum_eq_single_of_mem (k:ℤ) (mem_Icc.mpr (by omega)),
    coeff_C_mul_X_pow,ite_eq_left (by omega)]
  intro i hi h
  have := mem_Icc.mp hi
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

/-- Nonnegativity of every Fourier coefficient for 0 < s ≤ 1, with s = exp t. -/
theorem positive : Nonnegative := by
  intro n k t ht
  by_cases hk : k ≤ n
  · let u := Real.sqrt (1-Real.exp t)
    let v := Real.sqrt (Real.exp t)
    have hu : u^2 = 1-Real.exp t :=
      Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht))
    have hv : v^2 = Real.exp t := Real.sq_sqrt (Real.exp_pos t).le
    change (0:ℝ) ≤ Complex.reCLM (W n k t:ℂ)
    rw [← left_coeff hk,polynomial_identity n t hu hv,right,finsetSum_coeff,map_sum]
    refine sum_nonneg fun j hj => ?_
    rw [finsetSum_coeff,map_sum]
    refine sum_nonneg fun i hi => ?_
    rw [coeff_C_mul_X_pow]
    split
    · exact term_nonneg u v (Nat.le_of_lt_succ (mem_range.mp hi))
        (Nat.le_of_lt_succ (mem_range.mp hj))
    · rw [map_zero]
  rw [support (Or.inr (by omega : (n:ℤ) < k))]

open Generating Radial MeasureTheory

/-- The terminal polynomial estimate no longer requires any assumptions on weights. -/
theorem terminal_polynomial {P n : ℕ} {f : ℝ → Series} (hf : LocallyAC f)
    (ha : ∀ t ≤ 0, ∃ G d, Approximates G d (f t))
    (hr : ∀ t ≤ 0, ∃ c e, c^2 = quotient (f t) ∧ Root.Hyp c e (PowerSeries.coeff 2 (f t) / 2))
    (hpde : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ l : ℂ, ‖l‖ = 1 ∧
      evolve l t f = (1+PowerSeries.C l*PowerSeries.X)*f t)
    (ho : ∀ p j, 0 < p → Outer p j →
      ‖PowerSeries.coeff j (row (f 0) (rev (f 0)) p)‖ ≤ PowerSeries.coeff j (target p))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖PowerSeries.coeff n (q.eval₂ PowerSeries.C (f 0))‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖PowerSeries.coeff k (q.eval₂ PowerSeries.C (f 0))‖ :=
  polynomial positive hf ha hr hpde ho q hq hn

end
end Grinshpan.Flow.Weinstein
