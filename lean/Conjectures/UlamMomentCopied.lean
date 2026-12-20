import Conjectures.UlamMomentRestrict

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r : ℕ} {p : Pattern r} {u v β : ℝ} {M : Link n} {R : Fin n → Link n}

theorem copied_tag (cp : 0 < copies p) : ∃ i j, p j = (some i,some i) := by
  obtain ⟨j,hj⟩ := card_pos.mp cp
  obtain ⟨i,h⟩ := (mem_filter.mp hj).2
  exact ⟨i,j,h⟩

theorem avg_in (m : M.Nonempty) (i : Fin r)
    (rare : ∀ e, (((rows R).filter fun x => e ∈ R x).card:ℝ) ≤ β*(rows R).card) :
    ∑ x ∈ rows R, prob (fun w : Fin r → ↥M => (w i).val ∈ R x) ≤ β*(rows R).card := by
  have _ := m.to_subtype
  unfold prob
  rw [← avg_sum]
  refine (avg_mono (g:=fun _ => β*(rows R).card) ?_).trans (avg_const _).le
  intro w
  refine le_trans (le_of_eq ?_) (rare (w i).val)
  rw [card_filter,Nat.cast_sum]
  exact sum_congr rfl fun x _ => by by_cases h : (w i).val ∈ R x <;> simp [h]

theorem corr_copy (m : Limits M u v) (cp : 0 < copies p)
    (a : ∀ x ∈ rows R, Limits (R x) u v)
    (rare : ∀ e, (((rows R).filter fun x => e ∈ R x).card:ℝ) ≤ β*(rows R).card) :
    ∑ x ∈ rows R, corr M (R x) p ≤ (rows R).card * (weight u v u p * β) := by
  obtain ⟨i,j,e⟩ := copied_tag cp
  have one (x) (hx : x ∈ rows R) : corr M (R x) p ≤
      weight u v u p * prob (fun w : Fin r → ↥M => (w i).val ∈ R x) :=
    corr_event (a x hx) p _ (fun _ _ d => required_edge d e)
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum,mul_comm ((rows R).card:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (avg_in m.live i rare) (limits_weight_nn m _)

end
end Ulam.Moment
