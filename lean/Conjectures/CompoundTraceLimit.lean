import Conjectures.CompoundTraceGrowth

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

theorem mass_limit (h : ∀ i j, 0 ≤ A i j) :
    Tendsto (fun t : ℕ => mass (A ^ t) ^ (1 / t : ℝ)) atTop (𝓝 (radius A)) := by
  let C := (Fintype.card I : ℝ) + 1
  have hc : 0 < C := by unfold C; positivity
  have he : Tendsto (fun t : ℕ => C ^ (1 / t : ℝ)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x:=C)).rpow (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
        (.inl hc.ne')
  have hb := he.mul (gelfand A)
  rw [one_mul] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    have hl : radius A ^ t ≤ mass (A ^ t) := by
      rw [← radius_power A ht]
      exact radius_mass (Matrix.pow_apply_nonneg h t)
    have hl' := Real.rpow_le_rpow (pow_nonneg (radius_nn A) _) hl
      (show (0:ℝ) ≤ 1 / t by positivity)
    rwa [one_div,Real.pow_rpow_inv_natCast (radius_nn A) ht.ne',← one_div] at hl'
  filter_upwards with t
  have hd : mass (A ^ t) ≤ C * ‖complex A ^ t‖ := by
    have hf : complex (A ^ t) = complex A ^ t := Matrix.map_pow _ _ _
    rw [← hf]
    exact mass_norm _
  rw [← Real.mul_rpow hc.le (norm_nonneg _)]
  exact Real.rpow_le_rpow (mass_nn (Matrix.pow_apply_nonneg h t)) hd (by positivity)

theorem compound_nn (hE : Positive E) (k : Degree I) (i j : Face I k) :
    0 ≤ compound E k i j :=
  transfer_nn hE (Function.Embedding.refl I) (Function.Embedding.refl I) i.val j.val

theorem totals_nn (hE : Positive E) (t : ℕ) (k : Degree I) : 0 ≤ totals E t k :=
  mass_nn (Matrix.pow_apply_nonneg (compound_nn hE k) t)

theorem totals_limit (hE : Positive E) (k : Degree I) :
    Tendsto (fun t : ℕ => totals E t k ^ (1 / t : ℝ)) atTop (𝓝 (rho E k)) :=
  mass_limit (compound_nn hE k)

end
end CompoundTrace
