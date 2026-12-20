import Conjectures.CliqueFreePackingSharpScale

/-! Compare a board failure probability with the local lemma degree. -/

namespace CliqueFreePacking.Sharp
open Real Drift
noncomputable section

variable {R U μ θ E d k : ℝ}

structure Rarity (d k U : ℝ) : Prop where
  large : 1000 ≤ d
  size : 0 ≤ k
  order : k ≤ d
  log_le : log d ≤ U
  upper : U ≤ d

namespace Rarity

variable (r : Rarity d k U)
include r

private theorem power {a : ℝ} (b : Tiny U 3 a) (ha : 0 ≤ a) :
    PowerBound d (-200) a := by
  have hp : 0 < d := by linarith only [r.large]
  have hu : 1 ≤ U := by linarith only [b.base]
  have h : 203*log d ≤ U^(5000:ℤ) := by
    have hs : U^2 ≤ U^(5000:ℤ) :=
      (zpow_natCast U 2).ge.trans (zpow_le_zpow_right₀ hu (by decide))
    nlinarith only [hs,r.log_le,b.base,hu]
  have e : exp (-(U^(5000:ℤ))) ≤ d^(-203:ℤ) := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_zpow]
    push_cast
    linarith only [h]
  have he : U^(3:ℤ) ≤ d^(3:ℤ) := by
    rw [← show ((3:ℕ):ℤ) = 3 by rfl,zpow_natCast,zpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans hu) r.upper _
  refine ⟨r.large,ha,b.le.trans ((mul_le_mul he e (exp_pos _).le (by positivity)).trans ?_)⟩
  rw [← zpow_add₀ hp.ne']
  exact le_rfl

theorem tests (s : Scale R U μ θ E) :
    PowerBound d (-198) (k^2*tailBase U μ E) := by
  have hk : PowerBound d 1 k := ⟨r.large,r.size,by rw [zpow_one];exact r.order⟩
  exact (hk.pow 2).mul (r.power (s.base.raise (by decide)) (exp_pos _).le)

theorem rare (s : Scale R U μ θ E) {D : ℝ} (hd : 0 ≤ D) (bound : D ≤ d^100) :
    4*(D+1)*boardMiss k U μ E ≤ 1 := by
  have hk : PowerBound d 1 k := ⟨r.large,r.size,by rw [zpow_one];exact r.order⟩
  have degree : PowerBound d 100 D := ⟨r.large,hd,bound.trans_eq (zpow_natCast d 100).symm⟩
  have one : PowerBound d 1 1 := .constant r.large (by norm_num) (by norm_num)
  have two : PowerBound d 1 2 := .constant r.large (by norm_num) (by norm_num)
  have four : PowerBound d 1 4 := .constant r.large (by norm_num) (by norm_num)
  have five : PowerBound d 1 5 := .constant r.large (by norm_num) (by norm_num)
  have a := (((two.mul hk).mul five).add one).mul (r.power s.missed (miss_nonneg _ _ _))
  have b := ((hk.add one).pow 2).mul (two.mul (r.tests s))
  exact ((four.mul (degree.add one)).mul (a.add b)).unit (by decide)

end Rarity
end
end CliqueFreePacking.Sharp
