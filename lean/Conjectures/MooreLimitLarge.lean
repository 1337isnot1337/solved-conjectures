import Conjectures.MooreLimitSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Large factors have asymptotically equal proportions in every bin. -/

namespace MooreGap.Limit
open Finset Real Filter Topology
open scoped Classical
noncomputable section

variable {k : ℕ} {u : Filter ℕ} {S : ℕ → Finset ℝ} {bin : ℕ → ℝ → Fin k}
  {L ε : ℕ → ℝ}

theorem uniform (err : Tendsto ε u (𝓝 0))
    (ok : ∀ᶠ n in u, Factor.Valid (S n) ∧ Clustered (S n) (bin n) (L n) (ε n))
    (large : Tendsto (fun n => (S n).card) u atTop) :
    Tendsto (fun n => (k:ℝ) • (((S n).card:ℝ)⁻¹ • count (S n) (bin n))) u
      (𝓝 (1 : Fin k → ℝ)) := by
  have growth : Tendsto (fun n => ((S n).card:ℝ)) u atTop :=
    tendsto_natCast_atTop_atTop.comp large
  have zero : Tendsto (fun n => k*ε n + (k:ℝ)^2 / (S n).card) u (𝓝 0) := by
    simpa using (err.const_mul (k:ℝ)).add
      ((tendsto_const_nhds (x:=(k:ℝ)^2)).div_atTop growth)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    (g := fun n => √(k*ε n + (k:ℝ)^2 / (S n).card))
  · filter_upwards [ok] with n h
    simp only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,Real.norm_eq_abs,← div_eq_inv_mul]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h.2.distance h.1 i)
  · simpa using zero.sqrt

end
end MooreGap.Limit
