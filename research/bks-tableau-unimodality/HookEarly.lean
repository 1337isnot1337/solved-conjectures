import HookPrefix
import HookSystem

/-!
# The uniform initial interval of increase

This is the theorem from EARLY.md for the cardinalities of fibres
of the major index on the standard fillings of the diagram.
-/

namespace HookAudit
open Gaps Forms Cells Sporadic Formula Rows

theorem early {a : Shape} (shape : a.Pairwise (· ≥ ·))
    (pos : ∀ x ∈ a, 0 < x) (u : Unequal a) (seven : 7 ≤ a.sum) :
    (∀ j < shift a, distribution (diagram a) j = 0) ∧
    distribution (diagram a) (shift a) = 1 ∧
    ∀ j, 1 ≤ j → j ≤ a.sum/2 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  obtain ⟨w,e,hw,c⟩ := remove_hook shape pos u seven
  obtain ⟨fs,s⟩ := build c
  have eq := (normalized (decreasing shape)).2
  rw [factors_perm e,factors] at eq
  have agree := through_cutoff hw (Nat.div_le_self a.sum 2) eq s
  refine ⟨(first shape).1,(first shape).2,?_⟩
  intro j lo hi
  have h := nonnegative hw (Ideal.ofList fs) j
  rw [← agree j hi,diff,ite_eq_left lo] at h
  rw [original shape,add_comm (shift a),add_comm (shift a)]
  exact sub_nonneg.mp h

end HookAudit
