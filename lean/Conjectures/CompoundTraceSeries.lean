import Conjectures.CompoundTraceInterlace
import Conjectures.CompoundTraceBipartite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

def series (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) : Polynomial ℝ :=
  ∑ M ∈ family R C, Polynomial.monomial M.card (weight E r c R C M)

def counts (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) (k : ℕ) : ℝ :=
  (series E r c R C).coeff k

theorem eval_series (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) (z : ℝ) :
    (series E r c R C).eval z = Z (fun i j => z*E i j) r c R C := by
  unfold series Z
  rw [Polynomial.eval_finsetSum]
  refine sum_congr rfl fun M _ => ?_
  rw [Polynomial.eval_monomial]
  unfold weight
  rw [prod_mul_distrib,prod_const]
  ring

theorem swap_counts (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) :
    counts E r c R C = counts (Function.swap E) c r C R := by
  have h : series E r c R C = series (Function.swap E) c r C R := by
    apply Polynomial.funext
    intro z
    rw [eval_series,eval_series,transpose]
  funext k
  exact congrArg (fun p : Polynomial ℝ => p.coeff k) h

theorem expand_series (E : I → I → ℝ) (r c : I → ℝ) (hi : i ∈ R) (C : Finset I) :
    series E r c R C = Polynomial.C (r i) * series E r c (R.erase i) C +
      ∑ j ∈ C, Polynomial.C (E i j) * (Polynomial.X * series E r c (R.erase i) (C.erase j)) := by
  apply Polynomial.funext
  intro z
  rw [eval_series,expand_row _ _ _ hi,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,eval_series,Polynomial.eval_finsetSum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,eval_series]
  ring

theorem expand_counts (E : I → I → ℝ) (r c : I → ℝ) (hi : i ∈ R) (C : Finset I) :
    counts E r c R C = fun k => r i * counts E r c (R.erase i) C k +
      ∑ j ∈ C, E i j * delay (counts E r c (R.erase i) (C.erase j)) k := by
  funext k
  unfold counts
  rw [expand_series E r c hi,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul]
  cases k with
  | zero => rw [Polynomial.coeff_X_mul_zero]; rfl
  | succ k => rw [Polynomial.coeff_X_mul]; rfl

end
end CompoundTrace
