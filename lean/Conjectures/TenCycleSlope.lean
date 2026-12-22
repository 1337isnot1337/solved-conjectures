import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The sphere argument for the ten-cycle construction.  Keeping the coordinates
separate makes the absence of carries automatic.
-/

namespace DukeErdosRodlTenCycles.Sample

open Finset

abbrev Vec (k M : ℕ) := Fin k → Fin M

variable {k M : ℕ}

def energy (x : Vec k M) : ℕ := ∑ i, (x i).val ^ 2

private lemma strict_square {h j x y z : ℕ} (hh : 0 < h) (hj : 0 < j)
    (eq : h * x + j * y = (h+j) * z) (ne : x ≠ y) :
    (h+j) * z^2 < h * x^2 + j * y^2 := by
  have gap : 2*x*y < x^2 + y^2 := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · nlinarith
    · nlinarith
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (h+j))
  have sq : (h*x+j*y)^2 = ((h+j)*z)^2 := by rw [eq]
  nlinarith only [sq, Nat.mul_lt_mul_of_pos_left gap (Nat.mul_pos hh hj)]

/-- Two slopes whose positive weighted average lies on the same sphere coincide. -/
theorem same_slope {x y z : Vec k M} {h j : ℕ} (hh : 0 < h) (hj : 0 < j)
    (hx : energy x = energy z) (hy : energy y = energy z)
    (eq : ∀ i, h * (x i).val + j * (y i).val = (h+j) * (z i).val) : x = y := by
  by_contra ne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have lt : (h+j) * energy z < h * energy x + j * energy y := by
    unfold energy
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_lt_sum (fun b _ => ?_) ⟨i, mem_univ _, strict_square hh hj (eq i)
      (fun e => hi (Fin.ext e))⟩
    by_cases e : x b = y b
    · have ez : (y b).val = (z b).val := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < h+j by omega)
        rw [add_mul, ← e]
        simpa [e] using eq b
      rw [e, ez, add_mul]
    · exact (strict_square hh hj (eq b) (fun a => e (Fin.ext a))).le
  rw [hx, hy, add_mul] at lt
  exact (lt_irrefl _) lt

end DukeErdosRodlTenCycles.Sample
