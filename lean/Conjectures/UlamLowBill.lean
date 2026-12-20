import Conjectures.UlamLowShare

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {u v w : Fin k → ℝ}

def charge (i : Fin k) (x y : Tuple S) :=
  if same i x y then scale n k ^ 2 * prob (fun ω => wins x ω ∧ wins y ω) else 0

def bonus (E : Prop) : ℝ := if E then 1 else 0

theorem charge_le (hn : 8 ≤ n) (i : Fin k) (x y : Tuple S) :
    charge i x y ≤ 4^k * (bonus (same i x y) +
      (n:ℝ)^(k-1)*bonus (same i x y ∧ together x y 0) +
      (n:ℝ)^(k-1)*bonus (same i x y ∧ together x y 2) +
      (n:ℝ)^(2*(k-1))*bonus (same i x y ∧ together x y 0 ∧ together x y 2)) := by
  by_cases e : same i x y
  · rw [charge,ite_eq_left e]
    refine (joint_bound hn i x y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Nat.mul_comm 2,pow_mul]
    have pos := pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (k-1)
    by_cases a : together x y 0 <;> by_cases b : together x y 2 <;>
      simp [factorOf,bonus,e,a,b]
    nlinarith
  simp [charge,e,bonus]

theorem avg_charge (c : Caps S u v w) (hn : 8 ≤ n) (i : Fin k) (x : Tuple S) :
    avg (charge i x) ≤ 4^k * bill S u v w i := by
  refine (avg_mono (charge_le hn i x)).trans ?_
  simp only [avg_mul,avg_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have nz := pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (k-1)
  have all := add_le_add (add_le_add (add_le_add (same_prob c i x)
    (mul_le_mul_of_nonneg_left (one_coord c i x 0 (Or.inl rfl)) nz))
    (mul_le_mul_of_nonneg_left (one_coord c i x 2 (Or.inr rfl)) nz))
    (mul_le_mul_of_nonneg_left (two_coord c i x) (pow_nonneg (Nat.cast_nonneg n) (2*(k-1))))
  refine all.trans (le_of_eq ?_)
  unfold bill
  ring

end
end Ulam.Low
