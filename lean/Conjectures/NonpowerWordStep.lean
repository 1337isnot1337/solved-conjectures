import Conjectures.NonpowerWordColors

/-! One independent switch with replacement. The cycle containing the two
endpoints is sampled by mass. The diagonal event corrects the drift by 1/N. -/

namespace FerayNonpower

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

variable {V A : Type*} [Fintype V] [Fintype A]

/-- Probability that two independent uniform vertices have the same image. -/
theorem coincident_images (f : V → A) :
    pairMean (fun u v => if f u = f v then 1 else 0) =
      ∑ z, (fraction (fun u => f u = z)) ^ 2 := by
  have eq (u v : V) :
      (if f u = f v then (1 : ℝ) else 0) =
        ∑ z, (if f u = z then (1 : ℝ) else 0) * (if f v = z then 1 else 0) := by
    simp [eq_comm]
  simp only [pairMean, uniformMean, eq, div_eq_mul_inv, ← sum_mul]
  simp only [fraction, Fintype.card_subtype]
  rw [show (∑ u, ∑ v, ∑ z, (if f u = z then (1 : ℝ) else 0) *
        (if f v = z then (1 : ℝ) else 0)) =
      ∑ z, (∑ u, if f u = z then (1 : ℝ) else 0)^2 by
    have reorder (u : V) :
        (∑ v, ∑ z, (if f u = z then (1 : ℝ) else 0) * (if f v = z then 1 else 0)) =
        ∑ z, ∑ v, (if f u = z then (1 : ℝ) else 0) * (if f v = z then 1 else 0) := sum_comm
    simp only [reorder]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [pow_two, sum_mul_sum]]
  simp only [sum_mul, sum_boole, div_eq_mul_inv]
  apply sum_congr rfl
  intro z _
  ring

variable {N : ℕ}

/-- Sum of squared normalized sizes over all cycles, including singletons. -/
def cycleMassSquares (W : Perm (Fin N)) : ℝ := by
  let Q := Quotient (SameCycle.setoid W)
  let q : Fin N → Q := Quotient.mk (SameCycle.setoid W)
  let _ := Fintype.ofFinite Q
  exact ∑ z : Q, (fraction (fun u => q u = z)) ^ 2

theorem same_cycle_probability (W : Perm (Fin N)) :
    pairMean (fun u v => if W.SameCycle u v then 1 else 0) = cycleMassSquares W := by
  let Q := Quotient (SameCycle.setoid W)
  let q : Fin N → Q := Quotient.mk (SameCycle.setoid W)
  let _ := Fintype.ofFinite Q
  have h (u v : Fin N) : q u = q v ↔ W.SameCycle u v :=
    ⟨Quotient.exact,fun e => Quotient.sound (s := SameCycle.setoid W) e⟩
  have H := coincident_images q
  simp only [h] at H
  unfold cycleMassSquares
  convert H using 1

/-- Independent right switch on a statistic of the whole permutation. -/
def oneCut (F : Perm (Fin N) → ℝ) (W : Perm (Fin N)) : ℝ :=
  pairMean fun u v => F (W * swap u v)

def cycleStatistic (N : ℕ) (W : Perm (Fin N)) : ℝ := cycleCount W

theorem diagonal_probability [NeZero N] :
    pairMean (fun u v : Fin N => if u = v then (1 : ℝ) else 0) = 1 / (N : ℝ) := by
  have h (u : Fin N) : uniformMean (fun v => if u = v then 1 else 0) = 1 / (N : ℝ) := by
    simp [uniformMean]
  unfold pairMean
  simp only [h, mean_const]

/-- The probability of equal endpoints is subtracted exactly once. -/
theorem one_cut_drift [NeZero N] (W : Perm (Fin N)) :
    oneCut (cycleStatistic N) W - cycleStatistic N W =
      2 * cycleMassSquares W - 1 - 1 / (N : ℝ) := by
  have point (u v : Fin N) : cycleStatistic N (W * swap u v) - cycleStatistic N W =
      2 * (if W.SameCycle u v then (1 : ℝ) else 0) - 1 - (if u = v then 1 else 0) := by
    rw [cycleStatistic, cycleStatistic, cycle_step]
    by_cases h : u = v
    · simp [h, SameCycle.refl]
      norm_num
    · by_cases hc : W.SameCycle u v <;> norm_num [h,hc]
  have avg := congrArg (fun f : Fin N → Fin N → ℝ => pairMean f) (funext fun u => funext (point u))
  rw [← same_cycle_probability W, ← diagonal_probability (N := N)]
  simp only [pairMean, mean_sub, mean_const, mean_smul] at avg
  exact avg

end
end FerayNonpower
