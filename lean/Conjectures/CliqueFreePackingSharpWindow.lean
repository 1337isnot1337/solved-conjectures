import Conjectures.CliqueFreePackingSharpLevel

/-! Put the rounded board order and the actual proposal rates into
the finite estimates for concentration and iteration. -/

namespace CliqueFreePacking.Sharp
open Real Filter Drift Iteration
noncomputable section

def design (d r X η α θ : ℝ) (k : ℕ) : Rates :=
  let R₀ := d/k
  let R := (1+η)*R₀
  ⟨R,R₀,Clock.cutoffIndex X + (1:ℝ),(η*R₀)^2,r^(1/4:ℝ),α,θ,
    θ*r^5,θ/r^12,1024*θ*r^(7/4:ℝ),1024*R^2/r^5⟩

namespace Level
variable {C η α d r X U μ θ : ℝ} {B k T : ℕ} (s : Level C η α B d r X U μ θ k)
include s

theorem rate : 0 < θ := by
  have h := s.log_positive.trans_le s.multiplier
  rw [s.step]
  positivity

theorem rate_bound : θ ≤ 1/1000 := by
  rw [s.step]
  exact (PowerBound.exact_pow s.base (-100)).fraction (by decide)

theorem stop : ∃ T, Clock X r θ T := by
  obtain ⟨t,ht⟩ := first_stop_exists s.log_positive s.rate (by linarith only [s.rate_bound])
  exact ⟨t,s.size,s.root,s.log_positive,s.log_large,s.log_le,by linarith only [s.rate_bound],ht⟩

theorem init_pos : 0 < d/k := div_pos s.degree s.order_pos

theorem load_positive : 0 < (1+η)*(d/k) :=
  mul_pos (add_pos zero_lt_one s.pos) s.init_pos

theorem load_upper : (1+η)*(d/k) ≤ r :=
  s.toConstants.load_le s.log_positive s.init_pos.le s.start

theorem growth : (1+η)/(1-η)*((1+η)*(d/k)) ≤ (1-5*η)*r :=
  s.toConstants.load s.log_positive s.start

theorem scale : Scale ((1+η)*(d/k)) U μ θ (θ/r^12) := by
  have hp := s.log_positive
  have hu : 0 < U := hp.trans_le s.multiplier
  have hm : 0 < μ := s.weight.symm ▸ rpow_pos_of_pos s.degree _
  refine ⟨s.base,s.load_positive.le,s.load_upper.trans s.multiplier,hm,s.cap_le,s.step,?_,
    div_le_self s.rate.le (one_le_pow₀ s.log_one)⟩
  have hr : PowerBound U 1 r := ⟨s.base,hp.le,by rw [zpow_one];exact s.multiplier⟩
  exact lower_div s.base s.step.ge (hr.pow 12) (by positivity)

theorem valid : (design d r X η α θ k).Valid := by
  have h := s.pos
  have hd := s.init_pos
  have ht := s.rate
  have hr := s.log_positive
  refine ⟨s.load_positive,le_mul_of_one_le_left hd.le (by linarith),
    ?_,?_,?_,s.alpha.le,ht,?_,?_,?_⟩ <;> dsimp [design] <;> positivity

theorem window (c : Clock X r θ T) : Window (design d r X η α θ k) X η T := by
  have ht := s.rate
  have hr := s.log_positive
  refine ⟨s.valid,c.large,s.reciprocal,s.small,s.initial,s.load_upper.trans_eq c.eqn.symm,
    ?_,s.fee,c.gain.le,c.cutoff.1,c.cutoff.2,rfl,c.error ht,?_,c.variance ht,
    c.exposure s.load_positive.le s.load_upper⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [s.small] : 1+η ≤ 2) s.init_pos.le
  dsimp [design]
  positivity

theorem counter_cap (c : Clock X r θ T) :
    (design d r X η α θ k).K ≤ U := by
  have h := zpow_le_zpow_right₀ (by linarith only [s.size] : 1 ≤ X) (by decide : (57:ℤ) ≤ 64)
  exact c.cutoff.2.trans (h.trans (c.eqn.le.trans s.multiplier))

theorem group_bound : θ*r^5*U ≤ 1 := by
  have hr : PowerBound U 1 r :=
    ⟨s.base,s.log_positive.le,by rw [zpow_one];exact s.multiplier⟩
  have hu : PowerBound U 1 U :=
    ⟨s.base,s.log_positive.le.trans s.multiplier,by rw [zpow_one]⟩
  exact ((s.scale.theta.mul (hr.pow 5)).mul hu).unit (by decide)

theorem counter_cost (c : Clock X r θ T) :
    ((design d r X η α θ k).K-1)*log U ≤ η*r := by
  have hx := c.positive
  have hB : PowerBound X 1 B := ⟨c.large,Nat.cast_nonneg _,by rw [zpow_one];exact s.exponent_le⟩
  have hl : PowerBound X 1 (log r) :=
    ⟨c.large,zero_le_one.trans s.log_large,by rw [zpow_one];exact s.log_le⟩
  have hk : PowerBound X 56 (Clock.cutoffIndex X) :=
    ⟨c.large,Nat.cast_nonneg _,Nat.floor_le (by positivity)⟩
  simp only [design,add_sub_cancel_right,s.top,log_pow]
  exact (hk.mul (hB.mul hl)).lower (lower_mul c.large s.reciprocal c.eqn.le) (by decide)

end Level
end
end CliqueFreePacking.Sharp
