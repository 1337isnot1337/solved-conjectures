import Conjectures.UlamOddAlignMean
import Conjectures.UlamOddAlignEfron

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {k a b : ℕ}

def bit (P : Prop) : ℝ := if P then 1 else 0

theorem bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num

theorem excess_gap (k a b : ℕ) : |excess k a - excess k b| ≤ |(a:ℝ)-b| := by
  unfold excess
  have g := le_abs_self ((a:ℝ)-b)
  have h := neg_le_abs ((a:ℝ)-b)
  rw [abs_le]
  constructor <;> rw [max_def,max_def] <;> split <;> split <;> linarith

theorem H_eq (A R : System V) (S : Finset V) (f : V → V) :
    (H A R S f:ℝ) = ∑ e ∈ A, bit (hit R S e f) := by
  rw [H,tally,card_filter,Nat.cast_sum]
  exact sum_congr rfl fun e _ => by by_cases h : hit R S e f <;> simp [bit,h]

def mark (R : System V) (x : V) (p : Trial V) (f : V → V) :=
  if x ∈ p.2 then bit (occurs R p f) else 0

def influence (A R : System V) (U : Finset V) (x : V) (f : V → V) :=
  ∑ p ∈ U ×ˢ A, mark R x p f

theorem mark_diff (R : System V) (x : V) (p : Trial V) {f g : V → V}
    (h : ∀ y, y ≠ x → f y = g y) :
    |bit (occurs R p f) - bit (occurs R p g)| ≤ mark R x p f + mark R x p g := by
  by_cases m : x ∈ p.2
  · rw [mark,mark,ite_eq_left m,ite_eq_left m,abs_le]
    constructor <;> linarith only [bit_nn (occurs R p f),bit_nn (occurs R p g)]
  have e : occurs R p f ↔ occurs R p g :=
    hit.read _ _ _ _ _ fun y hy => h y (fun eq => m (eq ▸ hy))
  simp [e,m,mark]

theorem sensitive (A R : System V) (U : Finset V) (k : ℕ) :
    Sensitive (Z A R U k) (influence A R U) := by
  intro x f g h
  rw [Z,Z,← sum_sub_distrib,influence,influence,sum_product,sum_product,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro w _
  refine (excess_gap _ _ _).trans ?_
  rw [H_eq,H_eq,← sum_sub_distrib,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => mark_diff R x (w,e) h)

end
end Ulam.Odd.Align
