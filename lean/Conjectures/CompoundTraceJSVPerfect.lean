import Conjectures.CompoundTraceJSVCycles

/-! # Comparing perfect matching pairs through one open column -/

namespace CompoundTrace.RandomTape.JSV
open Finset
noncomputable section

variable {n : ℕ} {M : Input n} {H : Holes n} (g : State n → ℝ)

def perfectFactor (n : ℕ) := n*n*(10+8*routeFactor n)

theorem through (x y z : ℝ) : (x-z)^2 ≤ 2*(x-y)^2 + 2*(y-z)^2 := by
  linarith only [sq_nonneg (x-2*y+z)]

namespace Balanced
variable (b : Balanced M H)
include b

theorem open_lower (a : Fin n) (σ : Matching n) :
    full M σ ≤ 4 * openMass M H a σ := by
  rw [full_eq M a,openMass,mul_comm (H a _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b.edge_le _ _) (b.cut_pos _ _).le

private theorem delete_cost (a : Fin n) (σ : Matching n) :
    full M σ * (g (none,σ)-g (some a,σ))^2 ≤
      localEnergy M H g (none,σ) + 4 * localEnergy M H g (some a,σ) := by
  have e : move a a (none,σ) = (some a,σ) := by simp [move]
  refine (mul_le_mul_of_nonneg_left (b.move_fee g a a e) (b.full_pos σ).le).trans ?_
  rw [mul_add,← b.local_eq g (none,σ),← b.local_eq g (some a,σ),← mul_assoc 4]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (b.open_lower a σ) (b.fee_nn _ _))

private theorem cycle_terms (a : Fin n) (p : Duo n) :
    cycleCost M g a p ≤
      2 * (localEnergy M H g (none,p.1) + 4 * localEnergy M H g (some a,p.1)) * full M p.2 +
      8 * routeCharge M H g a p := by
  let x := g (none,p.1)
  let y := g (some a,p.1)
  let z := g (none,(exchange {a} p).1)
  have hp := b.full_pos p.2
  unfold cycleCost
  refine (mul_le_mul_of_nonneg_left (through x y z) (mul_nonneg (b.full_pos _).le hp.le)).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [show full M p.1 * full M p.2 * (2 * (x-y)^2) =
        2 * (full M p.1 * (x-y)^2) * full M p.2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (b.delete_cost g a _) (by norm_num)) hp.le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (b.open_lower a _) hp.le)
    (by positivity : 0 ≤ 2*(y-z)^2)).trans_eq ?_
  unfold routeCharge y z
  ring

theorem cycle_sum (a : Fin n) :
    ∑ p, cycleCost M g a p ≤
      (10 + 8 * (routeFactor n:ℝ)) * total M * energy M H g := by
  refine (sum_le_sum fun p _ => b.cycle_terms g a p).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have first :
      ∑ p : Duo n, 2 * (localEnergy M H g (none,p.1) + 4*localEnergy M H g (some a,p.1)) *
        full M p.2 ≤ 10 * total M * energy M H g := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,← sum_mul,sum_add_distrib]
    change 2 * (_ + 4 * _) * total M ≤ _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (b.column_energy g none) (mul_le_mul_of_nonneg_left (b.column_energy g (some a))
        (by norm_num : (0:ℝ) ≤ 4))) (by norm_num : (0:ℝ) ≤ 2)) b.total_pos.le).trans_eq ?_
    ring
  refine (add_le_add first (mul_le_mul_of_nonneg_left (b.augment g a)
    (by norm_num : (0:ℝ) ≤ 8))).trans_eq ?_
  ring

theorem perfect :
    ∑ p, complete M g p ≤ (perfectFactor n:ℝ) * total M * energy M H g := by
  refine (combine_cycles M g).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => b.cycle_sum g a)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold perfectFactor
  push_cast
  ring

end Balanced
end
end CompoundTrace.RandomTape.JSV
