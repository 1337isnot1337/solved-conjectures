import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Symmetric powers of a two-by-two matrix

Use the basis XʲY^(n-j), setting Y = 1 after substitution. The column
with index j is (aX+b)ʲ(cX+d)^(n-j). Two diagonal sums give the
second-order trace recurrence without choosing eigenvalues.
-/

namespace Grinshpan.SymmetricPower
open Finset Polynomial
noncomputable section

variable {R : Type} [CommRing R] {n i j : ℕ}

def form (a b : R) := C a * X + C b

def column (a b c d : R) (n j : ℕ) := form a b ^ j * form c d ^ (n-j)

def entry (a b c d : R) (n i j : ℕ) := (column a b c d n j).coeff i

def tr (a b c d : R) (n : ℕ) := ∑ j ∈ range (n+1), entry a b c d n j j

private def upper (a b c d : R) (n : ℕ) := ∑ j ∈ range n, entry a b c d n j (j+1)

private theorem degree_form (a b : R) : (form a b).natDegree ≤ 1 := by
  exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp)

theorem degree_column (a b c d : R) (hj : j ≤ n) : (column a b c d n j).natDegree ≤ n := by
  apply natDegree_mul_le.trans
  have h := natDegree_pow_le_of_le j (degree_form a b)
  have h' := natDegree_pow_le_of_le (n-j) (degree_form c d)
  simp only [mul_one] at h h'
  omega

private theorem diagonal (a b c d e f : R) (n : ℕ) :
    (∑ j ∈ range (n+1), (form e f * column a b c d n j).coeff j) =
      e * upper a b c d n + f * tr a b c d n := by
  simp only [form,add_mul,mul_assoc,coeff_add,coeff_C_mul,sum_add_distrib,← mul_sum]
  congr 2
  rw [sum_range_succ']
  simp only [coeff_X_mul_zero,coeff_X_mul,add_zero]
  rfl

theorem coeff_pow (a b : R) (hi : i ≤ n) :
    (form a b ^ n).coeff i = (n.choose i : R) * a^i * b^(n-i) := by
  rw [form,add_pow,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [mul_pow,← C_pow,← C_pow,coeff_mul_natCast,coeff_mul_C,coeff_C_mul,coeff_X_pow_self]
    ring
  intro j _ hj
  rw [mul_pow,← C_pow,← C_pow,coeff_mul_natCast,coeff_mul_C,coeff_C_mul,coeff_X_pow,
    ite_eq_right hj.symm]
  ring

private theorem next_trace (a b c d : R) (n : ℕ) :
    tr a b c d (n+1) = c * upper a b c d n + d * tr a b c d n + a^(n+1) := by
  rw [tr,sum_range_succ,← diagonal]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [entry,column,column,show n+1-j=n-j+1 by omega,pow_succ' (form c d)]
    ring_nf
  · rw [entry,column,Nat.sub_self,pow_zero,mul_one,coeff_pow _ _ le_rfl,Nat.choose_self]
    simp

private theorem next_upper (a b c d : R) (n : ℕ) :
    upper a b c d (n+1) = a * upper a b c d n + b * tr a b c d n := by
  rw [upper,← diagonal]
  refine sum_congr rfl fun j _ => ?_
  rw [entry,column,column,Nat.add_sub_add_right,pow_succ',mul_assoc]

theorem tr_zero (a b c d : R) : tr a b c d 0 = 1 := by
  simp [tr,entry,column]

theorem tr_one (a b c d : R) : tr a b c d 1 = a+d := by
  rw [next_trace,tr_zero]
  simp [upper,add_comm]

theorem trace_recurrence (a b c d : R) (n : ℕ) :
    tr a b c d (n+2) =
      (a+d) * tr a b c d (n+1) - (a*d-b*c) * tr a b c d n := by
  rw [next_trace,next_trace a b c d n,next_upper]
  ring

private def lift (P U V : Polynomial R) (n : ℕ) :=
  ∑ i ∈ range (n+1), C (P.coeff i) * (U^i * V^(n-i))

private theorem lift_linear (P U V : Polynomial R) (a b : R) (h : P.natDegree ≤ n) :
    lift (form a b * P) U V (n+1) = (C a * U + C b * V) * lift P U V n := by
  simp only [lift,form,add_mul,mul_assoc,coeff_add,coeff_C_mul,map_add,map_mul,
    sum_add_distrib]
  congr 1
  · rw [sum_range_succ']
    simp only [coeff_X_mul_zero,map_zero,zero_mul,mul_zero,add_zero,coeff_X_mul,
      Nat.add_sub_add_right,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  · rw [sum_range_succ,coeff_eq_zero_of_natDegree_lt (show P.natDegree < n+1 by omega),
      map_zero,zero_mul,mul_zero,add_zero,mul_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,pow_succ V]
    ring

/-- Homogeneous substitution, before extracting a row. -/
theorem substitute (a b c d : R) (U V : Polynomial R) (hj : j ≤ n) :
    (∑ i ∈ range (n+1), C (entry a b c d n i j) * (U^i * V^(n-i))) =
      (C a*U + C b*V)^j * (C c*U + C d*V)^(n-j) := by
  change lift (column a b c d n j) U V n = _
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    simp [this,lift,column]
  | succ n ih =>
    cases j with
    | zero =>
      have he : column a b c d (n+1) 0 = form c d * column a b c d n 0 := by
        simp [column,pow_succ']
      rw [he,lift_linear _ _ _ _ _ (degree_column _ _ _ _ (Nat.zero_le n)),
        ih (Nat.zero_le n)]
      simp [pow_succ']
    | succ j =>
      have hj' : j ≤ n := by omega
      have he : column a b c d (n+1) (j+1) = form a b * column a b c d n j := by
        rw [column,column,Nat.add_sub_add_right,pow_succ',mul_assoc]
      rw [he,lift_linear _ _ _ _ _ (degree_column _ _ _ _ hj'),ih hj',
        Nat.add_sub_add_right,pow_succ',mul_assoc]

/-- The trace of the product in terms of the individual columns. -/
theorem trace_product (a b c d u v w y : R) (n : ℕ) :
    tr (a*u+b*w) (a*v+b*y) (c*u+d*w) (c*v+d*y) n =
      ∑ j ∈ range (n+1), ∑ i ∈ range (n+1), entry a b c d n i j * entry u v w y n j i := by
  refine sum_congr rfl fun j hj => ?_
  have e (a b : R) :
      form (a*u+b*w) (a*v+b*y) = C a*form u v + C b*form w y := by
    simp only [form,map_add,map_mul]; ring
  rw [entry,column,e,e,← substitute _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj)),
    finsetSum_coeff]
  exact sum_congr rfl fun _ _ => coeff_C_mul _

/-- Binomial normalization for transposition. In the unnormalized basis
the two off-diagonal entries differ by the ratio of the binomial factors. -/
theorem transpose [IsDomain R] [Infinite R] (a b c d : R) (hi : i ≤ n) (hj : j ≤ n) :
    (n.choose j : R) * entry a b c d n i j = n.choose i * entry a c b d n j i := by
  have he : (∑ r ∈ range (n+1), C ((n.choose r : R)*entry a b c d n i r)*X^r) =
      C (n.choose i : R) * column a c b d n i := by
    apply Polynomial.funext
    intro x
    have hx : form (a*x+c) (b*x+d) = C x * form a b + form c d := by
      simp only [form,map_add,map_mul]; ring
    have ht := coeff_pow (a*x+c) (b*x+d) hi
    rw [hx,add_pow,finsetSum_coeff] at ht
    rw [eval_finsetSum,eval_mul,eval_C,column,eval_mul,eval_pow,eval_pow]
    simp only [form,eval_add,eval_mul,eval_C,eval_X]
    rw [← mul_assoc,← ht]
    refine sum_congr rfl fun r _ => ?_
    rw [eval_pow,eval_X,mul_pow,← C_pow,coeff_mul_natCast,
      mul_assoc (C (x^r)),coeff_C_mul,entry,column]
    ring
  have hh := congrArg (fun P : Polynomial R => P.coeff j) he
  rw [finsetSum_coeff,coeff_C_mul,sum_eq_single_of_mem j (mem_range.mpr (by omega))] at hh
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl] at hh
    exact hh
  intro k _ h
  rw [coeff_C_mul_X_pow,ite_eq_right h.symm]

end
end Grinshpan.SymmetricPower
