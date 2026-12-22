import Conjectures.UlamMomentBudget
import Conjectures.UlamManyDefs

/-! Bounds on one source row and all target rows for the moment estimate. -/

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

def c : ℝ := 1/1000000

def MaxRow (M : Link n) (t : ℝ) : Prop :=
  (∀ y, ((M.filter fun e => e.1 = y).card:ℝ) ≤ t) ∧
  ∀ y, ((M.filter fun e => e.2 = y).card:ℝ) ≤ t

structure Regime (k m : ℕ) (A : Link n) (R : Fin K → Fin n → Link n) : Prop where
  initial : c*(s m)^2/log n ≤ (A.card:ℝ)
  link : MaxRow A (3*s m*log n)
  sum : ∀ i, c*m ≤ ∑ x, ((R i x).card:ℝ)
  size : ∀ i, ∀ x ∈ rows (R i), c*(B n m)^2 ≤ ((R i x).card:ℝ) ∧
    ((R i x).card:ℝ) ≤ 4*(B n m)^2*(n:ℝ)^(b k)
  degree : ∀ i, ∀ x ∈ rows (R i), MaxRow (R i x) (B n m*(n:ℝ)^(2*b k))
  sparse : ∃ i, ∀ x ∈ rows (R i), MaxRow (R i x) (B n m*(n:ℝ)^(-a k))
  rare : ∃ i, ∀ e, (((rows (R i)).filter fun x => e ∈ R i x).card:ℝ) ≤
    (n:ℝ)^(1-a k)

theorem c_pos : 0 < c := by norm_num [c]

end
end Ulam.Moment
