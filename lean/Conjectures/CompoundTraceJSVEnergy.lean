import Conjectures.CompoundTraceJSVActivity
import Mathlib.Algebra.Order.Chebyshev

/-! # Local energy for a chain with one fixed row hole -/

namespace CompoundTrace.RandomTape.JSV
open Equiv Finset

variable {n : ℕ}

def move (x y : Fin n) (s : State n) : State n :=
  if x = y then (swap none (some x) s.1,s.2)
  else if s.1 = some x then (some y,s.2 * swap x y)
  else if s.1 = some y then (some x,s.2 * swap x y)
  else s

theorem move_twice (x y : Fin n) : Function.Involutive (move x y) := by
  rintro ⟨i,σ⟩
  by_cases xy : x = y
  · simp [move,xy]
  by_cases ix : i = some x
  · simp [move,xy,ix,Ne.symm xy,mul_assoc]
  by_cases iy : i = some y
  · simp [move,xy,iy,Ne.symm xy,mul_assoc]
  simp [move,xy,ix,iy]

def current (s : Track n) : State n := (some s.1,s.2.1)

theorem current_step (a : Fin n) (s : Track n) :
    current s = current (advance a s) ∨
      move s.1 (advance a s).1 (current s) = current (advance a s) := by
  by_cases h : s.1 = follow a s
  · left
    simp [current,advance,← h]
    rfl
  right
  simp [move,current,advance,h]

noncomputable section

variable (M : Input n) (H : Holes n) (g : State n → ℝ)

def cost (s : State n) (x y : Fin n) :=
  let r := move x y s
  min (activity M H s) (activity M H r) * (g s - g r)^2

def localEnergy (s : State n) := ∑ x, ∑ y, cost M H g s x y

def energy := ∑ s, localEnergy M H g s

def fee (s : State n) := localEnergy M H g s / activity M H s

namespace Balanced

variable {M H} (b : Balanced M H)
include b

theorem cost_nn (s : State n) (x y : Fin n) : 0 ≤ cost M H g s x y :=
  mul_nonneg (le_min (b.activity_pos _).le (b.activity_pos _).le) (sq_nonneg _)

theorem local_nn (s : State n) : 0 ≤ localEnergy M H g s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => b.cost_nn _ _ _ _

theorem energy_nn : 0 ≤ energy M H g := sum_nonneg fun _ _ => b.local_nn _ _

theorem fee_nn (s : State n) : 0 ≤ fee M H g s :=
  div_nonneg (b.local_nn _ _) (b.activity_pos _).le

theorem local_eq (s : State n) : activity M H s * fee M H g s = localEnergy M H g s :=
  mul_div_cancel₀ _ (b.activity_pos s).ne'

private theorem small_endpoint (s r : State n) (x y : Fin n) (e : move x y s = r)
    (h : activity M H s ≤ activity M H r) : (g s - g r)^2 ≤ fee M H g s := by
  have c : cost M H g s x y ≤ localEnergy M H g s := by
    refine le_trans (single_le_sum (f:=cost M H g s x) (fun _ _ => b.cost_nn _ _ _ _)
      (mem_univ y)) ?_
    exact single_le_sum (f:=fun x => ∑ y, cost M H g s x y)
      (fun _ _ => sum_nonneg fun _ _ => b.cost_nn _ _ _ _) (mem_univ x)
  simp only [cost,e,min_eq_left h] at c
  rw [fee,le_div_iff₀ (b.activity_pos _),mul_comm]
  exact c

theorem move_fee {s r : State n} (x y : Fin n) (e : move x y s = r) :
    (g s - g r)^2 ≤ fee M H g s + fee M H g r := by
  rcases le_total (activity M H s) (activity M H r) with h|h
  · exact (b.small_endpoint g _ _ x y e h).trans (le_add_of_nonneg_right (b.fee_nn _ _))
  rw [sub_sq_comm]
  have rev : move x y r = s := e ▸ move_twice x y s
  exact (b.small_endpoint g _ _ x y rev h).trans (le_add_of_nonneg_left (b.fee_nn _ _))

end Balanced
/-- A telescoping bound charging each intermediate state twice. -/
theorem path_cost (f u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) {d : ℕ} (hd : d < n)
    (h : ∀ i ≤ d, (f i - f (i+1))^2 ≤ u i + u (i+1)) :
    (f 0 - f (d+1))^2 ≤ (n:ℝ) * (2 * ∑ i ∈ range (d+1), u i + u (d+1)) := by
  have c := sq_sum_le_card_mul_sum_sq (s:=range (d+1)) (f:=fun i => f (i+1)-f i)
  rw [sum_range_sub,card_range,sub_sq_comm] at c
  refine c.trans (mul_le_mul (by exact_mod_cast (show d+1 ≤ n from hd)) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  refine (sum_le_sum (s:=range (d+1)) (g:=fun i => u i + u (i+1)) (fun i hi => ?_)).trans ?_
  · rw [sub_sq_comm]
    exact h i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_add_distrib]
  have e := sum_range_succ' u (d+1)
  rw [sum_range_succ u (d+1)] at e
  linarith only [e,hu 0]

end
end CompoundTrace.RandomTape.JSV
