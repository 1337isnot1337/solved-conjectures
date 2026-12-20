import Conjectures.CliqueFreePackingSharpTime

/-! Recover all the time-dependent power estimates from the first
crossing of the stopping threshold. -/

namespace CliqueFreePacking.Sharp
open Real Drift Iteration
noncomputable section

structure Clock (X r θ : ℝ) (T : ℕ) : Prop where
  size : 1024 ≤ X
  root : X = r^(1/64:ℝ)
  pos : 0 < r
  low : 1 ≤ log r
  upper : log r ≤ X
  small : θ ≤ 1/2
  stop : FirstStop r θ T

namespace Clock
variable {X r θ R : ℝ} {T : ℕ} (c : Clock X r θ T)
include c

theorem large : 1000 ≤ X := by linarith only [c.size]

theorem positive : 0 < X := by linarith only [c.size]

theorem power (i : ℤ) : X^i = r ^ ((1/64:ℝ)*i) := by
  rw [c.root,← rpow_intCast,← rpow_mul c.pos.le]

theorem eqn : X^(64:ℤ) = r := by rw [c.power]; norm_num

theorem gain : X^(16:ℤ) = r^(1/4:ℝ) := by rw [c.power]; norm_num

theorem initial : 1 ≤ r := by
  rw [← c.eqn]
  exact one_le_zpow₀ (by linarith only [c.size]) (by decide)

theorem bounds : 1/r^4/2 ≤ survival θ T ∧ T*θ ≤ 5*log r :=
  c.stop.bounds c.initial c.low c.small

theorem time (ht : 0 < θ) : PowerBound X 2 (T*θ) := by
  have hl : PowerBound X 1 (log r) :=
    ⟨c.large,zero_le_one.trans c.low,by rw [zpow_one];exact c.upper⟩
  have hf : PowerBound X 1 5 := .constant c.large (by norm_num) (by norm_num)
  exact ⟨c.large,by positivity,c.bounds.2.trans (hf.mul hl).le⟩

theorem inverse (n : ℕ) : PowerBound X (-(64*n:ℤ)) (r^n)⁻¹ := by
  have h := PowerBound.exact_pow c.large (-(64*n:ℤ))
  rw [zpow_neg,zpow_mul,zpow_natCast,c.eqn] at h
  exact h

theorem error (ht : 0 < θ) : T*(θ/r^12) ≤ X^(-760:ℤ) := by
  rw [← mul_div_assoc,div_eq_mul_inv]
  exact (((c.time ht).mul (c.inverse 12)).raise (by decide)).le

theorem constant : PowerBound X 1 1024 :=
  ⟨c.large,by norm_num,by rw [zpow_one];exact c.size⟩

theorem variance (ht : 0 < θ) : T*(1024*θ*r^(7/4:ℝ)) ≤ X^(115:ℤ) := by
  have ep : X^(112:ℤ) = r^(7/4:ℝ) := by rw [c.power]; norm_num
  rw [← ep,show (T:ℝ)*(1024*θ*X^(112:ℤ)) =
    1024*(T*θ)*X^(112:ℤ) by ring]
  exact ((c.constant.mul (c.time ht)).mul (.exact_pow c.large 112)).le

theorem exposure (hR : 0 ≤ R) (hu : R ≤ r) :
    1024*R^2/r^5 ≤ X^(-191:ℤ) := by
  have h : PowerBound X 64 R := ⟨c.large,hR,hu.trans_eq c.eqn.symm⟩
  rw [div_eq_mul_inv]
  exact ((c.constant.mul (h.pow 2)).mul (c.inverse 5)).le

def cutoffIndex (X : ℝ) := ⌊X^(56:ℤ)⌋₊

theorem cutoff :
    X^(56:ℤ) ≤ (cutoffIndex X : ℝ) + 1 ∧ (cutoffIndex X : ℝ) + 1 ≤ X^(57:ℤ) := by
  have := c.positive
  have h : PowerBound X 56 (cutoffIndex X) :=
    ⟨c.large,Nat.cast_nonneg _,Nat.floor_le (by positivity)⟩
  have one : PowerBound X 1 1 := .constant c.large (by norm_num) (by norm_num)
  exact ⟨(Nat.lt_floor_add_one _).le,(h.add one).le⟩

end Clock
end
end CliqueFreePacking.Sharp
