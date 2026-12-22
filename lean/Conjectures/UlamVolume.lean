import Conjectures.UlamManyHigh
import Conjectures.UlamManyAlgebra
import Conjectures.UlamSupportLemma

namespace Ulam.Many
open Finset Real
open scoped Classical
noncomputable section

variable {n m : ℕ}

/-- When fewer than half the triples meet a low-degree vertex,
the others are supported on at most three times the natural scale. -/
theorem retained (A : System (Fin n)) (tr : Triple A) (mass : A.card = m)
    (hm : 0 < m) (hl : 1 ≤ log n)
    (few : 2*(A.filter fun e => ∃ x ∈ e, (degree A x:ℝ) ≤ (s m)^2/log n).card < m) :
    ∃ B' ⊆ A, m ≤ 2*B'.card ∧ ((Duo.supp B').card:ℝ) ≤ 3*s m*log n := by
  let B' := A.filter fun e => ¬∃ x ∈ e, (degree A x:ℝ) ≤ (s m)^2/log n
  have eq : (A.filter fun e => ∃ x ∈ e, (degree A x:ℝ) ≤ (s m)^2/log n).card +
      B'.card = A.card := card_filter_add_card_filter_not _
  refine ⟨B',filter_subset _ _,by omega,?_⟩
  have high (x : Fin n) (hx : x ∈ Duo.supp B') : (s m)^2/log n ≤ (degree A x:ℝ) := by
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (lt_of_not_ge fun low => (mem_filter.mp he).2 ⟨x,hx,low⟩).le
  have lp : 0 < log n := by linarith
  have sp := s_pos hm
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (s m)^2/log n)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum high).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    Nat.cast_nonneg _)).trans ?_
  rw [← Nat.cast_sum,triple_degrees tr,mass,Nat.cast_mul,← cube m,Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

end
end Ulam.Many
