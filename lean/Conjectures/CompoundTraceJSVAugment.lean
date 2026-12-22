import Conjectures.CompoundTraceJSVTraffic

/-! # Energy cost of an augmenting path for one source column -/

namespace CompoundTrace.RandomTape.JSV
open Finset
noncomputable section

variable {n : ℕ} {M : Input n} {H : Holes n} (g : State n → ℝ)

/-- A common bound after summing over all possible lengths. -/
def routeFactor (n : ℕ) := n*n*(n*(64*n+4))

namespace Balanced
variable (b : Balanced M H)
include b

theorem column_energy (j : Option (Fin n)) :
    ∑ σ, localEnergy M H g (j,σ) ≤ energy M H g := by
  rw [energy,Fintype.sum_prod_type]
  exact single_le_sum (f:=fun i => ∑ σ, localEnergy M H g (i,σ))
    (fun _ _ => sum_nonneg fun _ _ => b.local_nn _ _) (mem_univ j)

private theorem visit_sum (a i : Fin n) (σ : Matching n) :
    ∑ τ, visit M H g a (i,σ,τ) ≤
      64 * n * total M * localEnergy M H g (some i,σ) +
      4 * total M * localEnergy M H g (none,σ) := by
  simp only [visit,mul_add,sum_add_distrib,current,← sum_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (b.load_bound a i σ)
      (mul_nonneg (by norm_num) (b.fee_nn g _))).trans_eq ?_
    rw [← b.local_eq g (some i,σ)]
    simp only [activity]
    ring
  have eq (τ : Matching n) : load M H a (i,σ,τ) * closing M H g a (i,σ,τ) =
      (if τ a = σ i then load M H a (i,σ,τ) else 0) * fee M H g (none,σ) := by
    by_cases e : τ a = σ i <;> simp [closing,e]
  simp only [eq,← sum_mul]
  refine (mul_le_mul_of_nonneg_right (b.finish_bound a i σ) (b.fee_nn _ _)).trans_eq ?_
  rw [← b.local_eq g (none,σ),mul_assoc]
  rfl

private theorem visits (a i : Fin n) :
    ∑ p : Duo n, visit M H g a (i,p) ≤
      (64 * n + 4) * total M * energy M H g := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun σ _ => b.visit_sum g a i σ).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_mul,add_mul]
  have ht := b.total_pos
  exact add_le_add (mul_le_mul_of_nonneg_left (b.column_energy g (some i)) (by positivity))
    (mul_le_mul_of_nonneg_left (b.column_energy g none) (by positivity))

theorem augment (a : Fin n) :
    ∑ p, routeCharge M H g a p ≤ (routeFactor n : ℝ) * total M * energy M H g := by
  refine (b.all_visits g a).trans ?_
  rw [Fintype.sum_prod_type]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => b.visits g a i)
    (by positivity : 0 ≤ (n:ℝ)*n)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold routeFactor
  push_cast
  ring

end Balanced
end
end CompoundTrace.RandomTape.JSV
