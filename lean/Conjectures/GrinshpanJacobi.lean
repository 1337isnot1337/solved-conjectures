import Conjectures.GrinshpanSymmetricPower
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Diagonal entries for the real part estimate

The transfer polynomial of degree q+j is the diagonal entry indexed
by q in the symmetric power of degree 2(q+j) of a reflection. The
binomial factors for a column and its transpose cancel on the diagonal.
-/

namespace Grinshpan.Flow.Jacobi
open Finset Polynomial SymmetricPower
noncomputable section

variable {u v x : ℝ} {n i j : ℕ}

private theorem positive (u v : ℝ) (hi : i ≤ n) (hj : j ≤ n) :
    0 ≤ entry (-u) v v u n i j * entry (-u) v v u n j i := by
  have ht := SymmetricPower.transpose (-u) v v u hi hj
  have hp : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi
  apply nonneg_of_mul_nonneg_right _ hp
  rw [mul_left_comm,← ht,mul_left_comm,← sq]
  positivity

private theorem row (h : u^2+v^2 = 1) (hj : j ≤ n) :
    ∑ i ∈ range (n+1), entry (-u) v v u n i j * entry (-u) v v u n j i = 1 := by
  have he := substitute (-u) v v u (form (-u) v) (form v u) hj
  have hx : C (-u)*form (-u) v + C v*form v u = X := by
    have hu := congrArg (C : ℝ →+* Polynomial ℝ) h
    simp only [map_add,map_pow,map_one] at hu
    simp only [form,map_neg]
    linear_combination X*hu
  have hy : C v*form (-u) v + C u*form v u = 1 := by
    have hu := congrArg (C : ℝ →+* Polynomial ℝ) h
    simp only [map_add,map_pow,map_one] at hu
    simp only [form,map_neg]
    linear_combination hu
  rw [hx,hy,one_pow,mul_one] at he
  have hh := congrArg (fun P : Polynomial ℝ => P.coeff j) he
  rw [finsetSum_coeff,coeff_X_pow_self] at hh
  simp only [coeff_C_mul] at hh
  exact hh

theorem diagonal_bound (h : u^2+v^2 = 1) (hj : j ≤ n) :
    |entry (-u) v v u n j j| ≤ 1 := by
  have hh : entry (-u) v v u n j j * entry (-u) v v u n j j ≤ 1 := by
    rw [← row h hj]
    exact single_le_sum (fun i hi => positive u v (Nat.le_of_lt_succ (mem_range.mp hi)) hj)
      (mem_range.mpr (Nat.lt_succ_of_le hj))
  nlinarith only [hh,sq_abs (entry (-u) v v u n j j)]

def term (q j i : ℕ) (x : ℝ) :=
  (-1:ℝ)^i * (q.choose i:ℝ) * ((q+2*j).choose (q-i):ℝ) * x^(j+i) * (1-x)^(q-i)

def kernel (q j : ℕ) (x : ℝ) := ∑ i ∈ range (q+1), term q j i x

private theorem reflection (hu : u^2 = x) (hv : v^2 = 1-x) (q j : ℕ) :
    kernel q j x = entry (-u) v v u (2*(q+j)) q q := by
  rw [kernel,entry,column,show 2*(q+j)-q = q+2*j by omega,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [term,SymmetricPower.coeff_pow _ _ hi',SymmetricPower.coeff_pow _ _ (by omega),
    show q+2*j-(q-i) = 2*j+i by omega,neg_pow,pow_add u,← hu]
  rw [show 1-u^2 = v^2 by rw [hu,hv],pow_add (u^2),pow_mul u 2 j,
    ← pow_mul u 2 i,Nat.mul_comm 2 i,pow_mul u i 2,
    ← pow_mul v 2 (q-i),Nat.mul_comm 2 (q-i),pow_mul v (q-i) 2]
  ring

theorem bound (hx : x ∈ Set.Icc (0:ℝ) 1) (q j : ℕ) : |kernel q j x| ≤ 1 := by
  have hu := Real.sq_sqrt hx.1
  have hv := Real.sq_sqrt (sub_nonneg.mpr hx.2)
  rw [reflection hu hv]
  exact diagonal_bound (by rw [hu,hv]; ring) (by omega)

theorem endpoint (q j : ℕ) : kernel q j 1 = (-1:ℝ)^q := by
  rw [kernel,sum_eq_single_of_mem q (mem_range.mpr (Nat.lt_succ_self q))]
  · simp [term]
  intro i hi hne
  have ht : q-i ≠ 0 := by have := mem_range.mp hi; omega
  simp [term,zero_pow ht]

end
end Grinshpan.Flow.Jacobi
