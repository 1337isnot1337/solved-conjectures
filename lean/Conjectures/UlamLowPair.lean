import Conjectures.UlamLowAxis

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem hit_low (hn : 8 ≤ n) (x : Fin 3 → Fin n) (a : Fin n × Fin n) :
    1 ≤ (n:ℝ)^2 * prob (fun σ => rotate σ x = a) := by
  have e : (fun σ => rotate σ x = a) = (fun σ : Move n =>
      σ.1 (x 0) = a.1 ∧ σ.2 (x 2) = a.2) := by
    funext σ
    exact propext Prod.ext_iff
  rw [e,move_prob (fun σ => σ (x 0) = a.1) (fun σ => σ (x 2) = a.2),
    pow_two,mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le (atom_bounds hn _ _).1 (atom_bounds hn _ _).1

theorem hit_pair (hn : 8 ≤ n) (x y : Fin 3 → Fin n) (a b : Fin n × Fin n) :
    (n:ℝ)^4 * prob (fun σ => rotate σ x = a ∧ rotate σ y = b) ≤
      4 * price (x 0) (y 0) * price (x 2) (y 2) := by
  let E (p : Equiv.Perm (Fin n)) := p (x 0) = a.1 ∧ p (y 0) = b.1
  let F (p : Equiv.Perm (Fin n)) := p (x 2) = a.2 ∧ p (y 2) = b.2
  have e : (fun σ => rotate σ x = a ∧ rotate σ y = b) =
      (fun σ : Move n => E σ.1 ∧ F σ.2) := by
    funext σ
    apply propext
    simp only [Prod.ext_iff,rotate,E,F]
    exact and_and_and_comm
  rw [e,move_prob,show (n:ℝ)^4 = n^2*(n:ℝ)^2 by ring,mul_mul_mul_comm]
  refine (mul_le_mul (axis_bound hn _ _ _ _) (axis_bound hn _ _ _ _)
    (mul_nonneg (by positivity) (prob_nonneg _)) ?_).trans (le_of_eq (by ring))
  unfold price
  split <;> positivity

end
end Ulam.Low
