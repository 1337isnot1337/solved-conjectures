import Conjectures.PathPairMainScale

/-! Existence of the auxiliary scale for fixed positive constants. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

theorem scales (ps : 0 < σ) (small : σ ≤ 1/100) (pd : 0 < δ) (unit : δ ≤ 1)
    (live : 0 < t*κ) : ∀ᶠ n : ℕ in atTop, ∃ u, Scale n u σ δ t κ := by
  let B (n : ℕ) := D n ^ (σ/8)
  have grows : Tendsto B atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < σ/8)).comp D_tendsto
  have rare := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8/σ) _ live).comp grows
  have pm : 0 < Price.ν δ*δ := by unfold Price.ν; positivity
  filter_upwards [eventually_gt_atTop 0, D_tendsto.eventually (eventually_ge_atTop 1),
    grows.eventually (eventually_ge_atTop 100),grows.eventually (eventually_ge_atTop (100/σ)),
    grows.eventually (eventually_ge_atTop (100/δ)),
    grows.eventually (eventually_ge_atTop (100/(Price.ν δ*δ))),
    D_pow_le (a:=1) (by norm_num : (0:ℝ) < 1/2),log_le_D ps,
    rare.eventually (gt_mem_nhds (by positivity : 0 < δ/10))]
    with n pn one large width cut budget high bits tail
  have pD : 0 < D n := zero_lt_one.trans_le one
  refine ⟨B n,pn,ps,small,pd,unit,live,large,(div_le_iff₀' ps).mp width,
    (div_le_iff₀' pd).mp cut,(div_le_iff₀' pm).mp budget,?_,?_,?_,?_,?_⟩
  · unfold B
    rw [← rpow_mul_natCast pD.le]
    exact (rpow_le_rpow_of_exponent_le one (by push_cast; linarith : σ/8*(40:ℕ) ≤ 1)).trans_eq
      (rpow_one _)
  · simpa using high
  · refine bits.trans_eq ?_
    unfold B
    rw [rpow_add pD,rpow_one,← rpow_mul_natCast pD.le]
    push_cast
    ring_nf
  · unfold B
    rw [rpow_sub pD,rpow_one,← rpow_mul_natCast pD.le]
    push_cast
    ring_nf
  · change (B n)^(8/σ) * exp (-(t*κ)*B n) < δ/10 at tail
    have eq : (B n)^(8/σ) = D n := by
      unfold B
      rw [← rpow_mul pD.le,show σ/8*(8/σ) = 1 by field_simp,rpow_one]
    rw [eq] at tail
    linarith only [tail]

end
end PathPair.Tuning
