import Conjectures.CliqueFreePackingConditional

/-!
# Comparing step parameters to powers of a common base

Take X = d^(1/8000). Then θ, E and μ are exact powers with integer
exponents. A factor of X pays for any fixed coefficient below 1000,
or for adding two nonnegative terms bounded by the same power.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {X y z : ℝ} {i j : ℤ}

structure PowerBound (X : ℝ) (i : ℤ) (y : ℝ) : Prop where
  base : 1000 ≤ X
  nonneg : 0 ≤ y
  le : y ≤ X^i

namespace PowerBound

theorem constant (hX : 1000 ≤ X) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1000) :
    PowerBound X 1 a :=
  ⟨hX,ha,by rw [zpow_one]; exact ha'.trans hX⟩

theorem exact_pow (hX : 1000 ≤ X) (i : ℤ) : PowerBound X i (X^i) :=
  ⟨hX,zpow_nonneg (by linarith) _,le_rfl⟩

theorem raise (a : PowerBound X i y) (e : i ≤ j) : PowerBound X j y :=
  ⟨a.base,a.nonneg,a.le.trans (zpow_le_zpow_right₀ (by linarith only [a.base]) e)⟩

theorem lower (a : PowerBound X i y) (b : X^j ≤ z) (e : i ≤ j) : y ≤ z :=
  (a.raise e).le.trans b

theorem mul (a : PowerBound X i y) (b : PowerBound X j z) :
    PowerBound X (i+j) (y*z) := by
  refine ⟨a.base,mul_nonneg a.nonneg b.nonneg,?_⟩
  rw [zpow_add₀ (by linarith only [a.base] : X ≠ 0)]
  exact mul_le_mul a.le b.le b.nonneg (a.nonneg.trans a.le)

theorem add (a : PowerBound X i y) (b : PowerBound X j z) :
    PowerBound X (max i j + 1) (y+z) := by
  refine ⟨a.base,add_nonneg a.nonneg b.nonneg,?_⟩
  have h := a.raise (le_max_left i j)
  rw [zpow_add₀ (by linarith only [a.base] : X ≠ 0),zpow_one]
  refine (add_le_add h.le (b.raise (le_max_right i j)).le).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [a.base]) (h.nonneg.trans h.le)

theorem pow (a : PowerBound X i y) (n : ℕ) :
    PowerBound X (i*n) (y^n) := by
  refine ⟨a.base,pow_nonneg a.nonneg _,?_⟩
  rw [zpow_mul,zpow_natCast]
  exact pow_le_pow_left₀ a.nonneg a.le _

theorem div (a : PowerBound X i y) (b : 1 ≤ z) : PowerBound X i (y/z) :=
  ⟨a.base,div_nonneg a.nonneg (zero_le_one.trans b),div_le_self a.nonneg b |>.trans a.le⟩

theorem maxBound (a : PowerBound X i y) (b : PowerBound X j z) :
    PowerBound X (max i j) (max y z) :=
  ⟨a.base,le_max_of_le_left a.nonneg,max_le (a.raise (le_max_left _ _)).le
    (b.raise (le_max_right _ _)).le⟩

theorem unit (a : PowerBound X i y) (e : i ≤ 0) : y ≤ 1 := by
  simpa only [zpow_zero] using (a.raise e).le

theorem fraction (a : PowerBound X i y) (e : i ≤ -1) : y ≤ 1/1000 := by
  have h := (a.raise e).le
  rw [zpow_neg_one] at h
  exact h.trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) a.base)

end PowerBound

theorem lower_mul {u v : ℝ} (hX : 1000 ≤ X) (a : X^i ≤ u) (b : X^j ≤ v) :
    X^(i+j) ≤ u*v := by
  have hp : 0 < X := by linarith
  rw [zpow_add₀ hp.ne']
  exact mul_le_mul a b (by positivity) ((by positivity : 0 ≤ X^i).trans a)

theorem lower_div {u v : ℝ} (hX : 1000 ≤ X) (a : X^i ≤ u) (b : PowerBound X j v)
    (hv : 0 < v) : X^(i-j) ≤ u/v := by
  have hp : 0 < X := by linarith
  rw [le_div_iff₀ hv]
  refine (mul_le_mul_of_nonneg_left b.le (by positivity)).trans ?_
  rw [← zpow_add₀ hp.ne',sub_add_cancel]
  exact a

structure StepScale (X : ℝ) (k : ℕ) (θ p Λ μ U L P H E : ℝ) : Prop where
  base : 1000 ≤ X
  k_lo : X^(7998:ℤ) ≤ (k:ℝ)
  k_hi : (k:ℝ) ≤ X^(8001:ℤ)
  theta : θ = X^(-200:ℤ)
  error : E = X^(-300:ℤ)
  weight : μ = X^(-6000:ℤ)
  lower : X^(-4:ℤ) ≤ p
  prob : p ≤ 1
  load : 2 ≤ Λ
  load_le : Λ ≤ X
  multiplier : 1 ≤ U
  mult_le : U ≤ X
  rate : 0 ≤ L
  rate_le : L ≤ X^(4:ℤ)
  support : 1 ≤ P
  support_le : P ≤ X
  fee : 0 ≤ H
  fee_le : H ≤ X
  entropy : 1+Λ/8 ≤ log (k*μ)
  log_le : log (k*(16*U*μ)) ≤ H

namespace StepScale

variable {k : ℕ} {θ p Λ μ U L P H E : ℝ} (s : StepScale X k θ p Λ μ U L P H E)
include s

theorem pos : 0 < X := by linarith only [s.base]

theorem k_bound : PowerBound X 8001 k :=
  ⟨s.base,Nat.cast_nonneg _,s.k_hi⟩

theorem p_bound : PowerBound X 0 p := by
  have hx := s.pos
  exact ⟨s.base,(by positivity : 0 ≤ X^(-4:ℤ)).trans s.lower,by rw [zpow_zero]; exact s.prob⟩

theorem theta_bound : PowerBound X (-200) θ := by
  rw [s.theta]
  exact .exact_pow s.base _

theorem error_bound : PowerBound X (-300) E := by
  rw [s.error]
  exact .exact_pow s.base _

theorem weight_bound : PowerBound X (-6000) μ := by
  rw [s.weight]
  exact .exact_pow s.base _

theorem load_bound : PowerBound X 1 Λ :=
  ⟨s.base,by linarith only [s.load],by rw [zpow_one]; exact s.load_le⟩

theorem upper_bound : PowerBound X 1 U :=
  ⟨s.base,zero_le_one.trans s.multiplier,by rw [zpow_one]; exact s.mult_le⟩

theorem rate_bound : PowerBound X 4 L := ⟨s.base,s.rate,s.rate_le⟩

theorem support_bound : PowerBound X 1 P :=
  ⟨s.base,zero_le_one.trans s.support,by rw [zpow_one]; exact s.support_le⟩

theorem fee_bound : PowerBound X 1 H :=
  ⟨s.base,s.fee,by rw [zpow_one]; exact s.fee_le⟩

theorem two : PowerBound X 1 2 := .constant s.base (by norm_num) (by norm_num)

theorem tau_bound : PowerBound X (-199) (2*θ*p) :=
  (s.two.mul s.theta_bound).mul s.p_bound

theorem rivals_bound : PowerBound X (-197) (2*θ+2*θ*p*Λ) :=
  (s.two.mul s.theta_bound).add (s.tau_bound.mul s.load_bound)

theorem line_bound {c : ℕ} (hc : c ≤ k) : PowerBound X 8001 c :=
  ⟨s.base,Nat.cast_nonneg _,(Nat.cast_le.mpr hc).trans s.k_hi⟩

end StepScale

end
end CliqueFreePacking.Drift
