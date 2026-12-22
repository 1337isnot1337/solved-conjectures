import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A positive gap in the exponents absorbs rounding and any fixed
multiplicative constant. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

open Real

variable {α γ t : ℝ} {k n y d : ℕ}

theorem eventually_power {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M ≤ (n:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop M)

theorem rounded_le (hγ : 0 < γ) (hn : 1 ≤ (n:ℝ)) :
    (⌈(n:ℝ)^γ⌉₊:ℝ) ≤ 2*(n:ℝ)^γ := by
  have h := one_le_rpow hn hγ.le
  linarith only [h,Nat.ceil_lt_add_one (zero_le_one.trans h)]

theorem rounded_cap (hγ : 0 < γ) (gap : γ*k < t) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, (C:ℝ)*(⌈(n:ℝ)^γ⌉₊:ℝ)^k ≤ (n:ℝ)^t := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_power (sub_pos.mpr gap) (C*2^k)] with n hn cost
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by positivity
  calc
    _ ≤ (C:ℝ)*(2*(n:ℝ)^γ)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (rounded_le hγ hn') k)
        (by positivity)
    _ = (C*2^k)*(n:ℝ)^(γ*k) := by rw [mul_pow,rpow_mul_natCast pos.le,mul_assoc]
    _ ≤ (n:ℝ)^(t-γ*k)*(n:ℝ)^(γ*k) := mul_le_mul_of_nonneg_right cost (by positivity)
    _ = _ := by rw [← rpow_add pos,sub_add_cancel]

theorem rounded_edges (hα : 0 < α) (hn : 1 ≤ (n:ℝ)) (hy : 8 ≤ (y:ℝ))
    (size : (n:ℝ)^α ≤ (y:ℝ)^d) :
    2*(2*y)*⌈(n:ℝ)^((1:ℝ)+α)⌉₊ ≤ n*y^(d+2) := by
  have edges : (⌈(n:ℝ)^((1:ℝ)+α)⌉₊:ℝ) ≤ 2*((n:ℝ)*y^d) := by
    refine (rounded_le (by positivity : 0 < 1+α) hn).trans ?_
    rw [rpow_add (show 0 < (n:ℝ) by positivity),rpow_one]
    gcongr
  have cost : 2*(2*(y:ℝ)) * (⌈(n:ℝ)^((1:ℝ)+α)⌉₊:ℝ) ≤ n*(y:ℝ)^(d+2) := by
    refine (mul_le_mul_of_nonneg_left edges (by positivity)).trans ?_
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right hy
      (show 0 ≤ (n:ℝ)*y^d*y by positivity)]
  exact_mod_cast cost

end
end EightCycle.Power
