import Conjectures.MooreNonlinearResult

/-! Pass from distinct roots of one factor to the full spectrum with multiplicities. -/

namespace MooreGap.Nonlinear
open Finset Real Polynomial
open scoped Classical
noncomputable section

def term (y : ℝ) := if ¬ ∃ j : ℤ, y = (j:ℝ) then y else 0

variable {a ε : ℝ} {z : ℕ}

theorem term_bound {p : ℤ[X]} {S : Finset ℝ} (r : Factor.Record p S) (he : 0 < ε)
    (large : 2 ≤ S.card → (a+1)*|∑ x ∈ S,x| ≤ ε*S.card*z) :
    (a+1)*|(S.val.map term).sum| ≤ ε*S.card*z := by
  change (a+1)*|∑ x ∈ S, term x| ≤ _
  by_cases size : 2 ≤ S.card
  · have eq (x : ℝ) (hx : x ∈ S) : term x = x := by
      apply ite_eq_left
      rintro ⟨j,hj⟩
      exact irrational r size hx (j:ℚ) (by simpa using hj)
    rw [sum_congr rfl eq]
    exact large size
  have pos := card_pos.mpr r.valid.nonempty
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨j,hj⟩ := r.valid.trace
  rw [sum_singleton] at hj
  have eq : term x = 0 := ite_eq_right (not_not_intro ⟨j,hj⟩)
  rw [sum_singleton,eq,abs_zero,mul_zero]
  positivity

theorem sum_bound (T : Multiset (ℤ[X] × Finset ℝ)) (ha : 0 ≤ a)
    (each : ∀ q ∈ T, (a+1)*|(q.2.val.map term).sum| ≤ ε*q.2.card*z) :
    let R := (T.map fun q => q.2.val).sum
    (a+1)*|(R.map term).sum| ≤ ε*R.card*z := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons q T ih =>
    dsimp only
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,Multiset.sum_add,
      Multiset.card_add,Nat.cast_add,mul_add,add_mul _ _ (z:ℝ)]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (show 0 ≤ a+1 by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (each q (Multiset.mem_cons_self _ _))
      (ih fun q hq => each q (Multiset.mem_cons_of_mem hq))

end
end MooreGap.Nonlinear
