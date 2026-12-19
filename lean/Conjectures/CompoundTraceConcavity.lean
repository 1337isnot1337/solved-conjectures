import Conjectures.CompoundTraceLimit

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {A B : Matrix I I ℝ} {z : ℂ} {d : I → ℝ} {t : ℕ} {L : ℝ}

open scoped Matrix.Norms.Operator Topology NNReal
open Filter

theorem rho_nn (E : I → I → ℝ) (k : Degree I) : 0 ≤ rho E k := radius_nn _

/-- Log-concavity in the degree, including the inequalities between
nonadjacent ratios. All terms are Perron roots of actual compounds. -/
theorem log_roots (hE : Positive E) : LogConcave (rho E) := by
  intro i j hij
  refine le_of_tendsto_of_tendsto
    ((totals_limit hE j.succ).mul (totals_limit hE i.castSucc))
    ((totals_limit hE i.succ).mul (totals_limit hE j.castSucc)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  rw [← Real.mul_rpow (totals_nn hE _ _) (totals_nn hE _ _),
    ← Real.mul_rpow (totals_nn hE _ _) (totals_nn hE _ _)]
  exact Real.rpow_le_rpow (mul_nonneg (totals_nn hE _ _) (totals_nn hE _ _))
    (log_totals hE ht i j hij) (by positivity)

end
end CompoundTrace
