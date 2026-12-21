import Conjectures.MooreEvenSupport

/-! The two exceptional directions have an additive cost independent
of the number of nonprincipal eigenvalues. -/

namespace MooreGap.Even
open Finset Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem sum_bound {S : Finset V} {i j : V} {f g : V → ℝ} {x y z : ℝ}
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (first : f i + 3/4*g i*z ≤ x) (second : f j + 3/4*g j*z ≤ x)
    (other : ∀ l ∈ S, l ≠ i → l ≠ j → f l + 3/4*g l*z ≤ y)
    (pos : 0 ≤ ∑ l ∈ S, f l) (zero : ∀ l, l ∉ S → g l = 0) :
    3/4*(∑ l, g l)*z ≤ (S.card:ℝ)*y + 2*x := by
  have single (v : V) : (∑ l ∈ S, if l = v then x else 0) ≤ x := by
    rw [sum_ite_eq']
    split <;> simp [nx]
  have upper : (∑ l ∈ S, (f l + 3/4*g l*z)) ≤
      ∑ l ∈ S, (y + (if l = i then x else 0) + (if l = j then x else 0)) := by
    refine sum_le_sum fun l hl => ?_
    by_cases a : l = i
    · rw [a,ite_eq_left rfl]
      split <;> linarith only [first,nx,ny]
    by_cases b : l = j
    · rw [ite_eq_right a,b,ite_eq_left rfl]
      linarith only [second,ny]
    rw [ite_eq_right a,ite_eq_right b,add_zero,add_zero]
    exact other l hl a b
  have eq : ∑ l ∈ S, g l = ∑ l, g l :=
    sum_subset (subset_univ S) fun l _ h => zero l h
  rw [sum_add_distrib,← sum_mul,← mul_sum,eq,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul] at upper
  linarith only [upper,pos,single i,single j]

end
end MooreGap.Even
