import Conjectures.UlamMomentMarginal
import Conjectures.UlamMomentRaw

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {n r K k : ℕ}

private theorem draw_nn' (A : Link n) (a : Sample n r) : 0 ≤ draw A a := by
  apply prod_nonneg
  intro j _
  unfold cell
  split <;> positivity

private theorem draw_in {A : Link n} {a : Sample n r} (h : 0 < draw A a)
    (j : Fin r) : a j ∈ A := by
  by_contra out
  exact h.ne' (prod_eq_zero (mem_univ j) (show cell A (a j) = 0 from ite_eq_right out))

theorem witness_give (A : Link n) (R : Fin K → Fin n → Link n) (r : ℕ)
    (ω : Alignment n K) (B : Fin K → Finset (Fin n))
    (h : (∑ i, ∑ x ∈ B i, Marginal (live (r:=r) A) (localFactor R ω) i x) <
      Total (live (r:=r) A) (localFactor R ω)) :
    ∃ v, Witness A R r ω v ∧ ∀ i, v i ∉ B i := by
  refine give ?_ ?_ ?_ B h
  · intro a
    unfold live
    split
    · exact draw_nn' _ _
    · exact le_rfl
  · intro a i x
    unfold localFactor pick factor
    have hx := draw_nn' (R i x) (pushed (ω i) a)
    split <;> positivity
  intro a v ha hv
  unfold live at ha
  split at ha
  · next ord =>
      refine ⟨a, draw_in ha, ord, fun i j => ?_⟩
      have hi := hv i
      unfold localFactor pick factor at hi
      split at hi
      · have pos := pos_of_mul_pos_right hi (by positivity)
        exact draw_in (pos_of_mul_pos_right pos (by positivity)) j
      exact (lt_irrefl _ hi).elim
  exact (lt_irrefl _ ha).elim

end
end Ulam.Moment
