import Conjectures.UlamOddHighCap
import Conjectures.UlamCenters

/-! Find a family J of d-sets. Every member is heavy both at the absolute threshold and relative to the final number of selected sets. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

variable [Fintype V]

omit [Fintype V] in
theorem retain (A P : System V) (d W : ℕ) (mass : 0 < A.card) (uniform : Uniform d P)
    (cap : P.card ≤ W) (total : A.card ≤ ∑ s ∈ P, codegree A s) :
    ∃ J ⊆ P, Uniform d J ∧ 0 < J.card ∧ ∀ s ∈ J,
      A.card ≤ 2*W*codegree A s ∧ A.card ≤ 8*J.card^2*codegree A s := by
  let R := P.filter fun s => A.card ≤ 2*W*codegree A s
  have pos : 0 < W := by
    by_contra! h
    have e : P = ∅ := card_eq_zero.mp (by omega)
    rw [e,sum_empty] at total
    omega
  have loss : 2*(∑ s ∈ P \ R, codegree A s) ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← mul_assoc,mul_comm W,mul_sum]
    have miss (s) (m : s ∈ P \ R) : 2*W*codegree A s ≤ A.card := by
      obtain ⟨sp,sr⟩ := mem_sdiff.mp m
      exact le_of_not_ge (fun high => sr (mem_filter.mpr ⟨sp,high⟩))
    refine (sum_le_sum miss).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans cap)
  have eq := sum_sdiff (s₁:=R) (s₂:=P) (f:=codegree A) (filter_subset _ _)
  have large : (A.card:ℝ)/4 ≤ ∑ s ∈ R, (codegree A s:ℝ) := by
    rw [← Nat.cast_sum,div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : A.card ≤ (∑ s ∈ R, codegree A s)*4)
  obtain ⟨J,sub,j,high⟩ := centre_selection _ _ (by positivity) large
  have jp : J ⊆ P := sub.trans (filter_subset _ _)
  refine ⟨J,jp,fun e m => uniform _ (jp m),j,fun s m => ⟨(mem_filter.mp (sub m)).2,?_⟩⟩
  have cost := (div_le_iff₀ (by positivity)).mp (high s m)
  rw [mul_comm] at cost
  exact_mod_cast cost

theorem heavy (b : Uniform (arity d) B)
    (cnt : 0 < B.card) (miss : ∀ i < d, i ∉ sizes B (arity d) h) :
    ∃ J : System V, Uniform d J ∧ 0 < J.card ∧ ∀ s ∈ J,
      B.card ≤ 2*(arity d*h)^d*codegree B s ∧ B.card ≤ 8*J.card^2*codegree B s := by
  obtain ⟨P,u,cap,c⟩ := projection (S:=∅) (j:=d) (h:=h) b
    (by rw [card_empty]; unfold arity; omega) (fun i _ lo => miss i (by simpa using lo))
  rw [around_empty] at c
  obtain ⟨J,_,q⟩ := retain B P d _ cnt u cap (covered_sum _ _ c)
  exact ⟨J,q⟩

end
end Ulam.Odd.High
