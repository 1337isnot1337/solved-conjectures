import Conjectures.UlamManyPower
import Conjectures.UlamMomentRegime

namespace Ulam.Moment
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n r K : ℕ} {U V W β D : ℝ}

open Ulam.Many
variable {k m : ℕ} {L M η ρ C : ℝ}

/-- Polynomial powers of the logarithm may be absorbed by any fixed
positive power of n, including the small margins in the pattern sum. -/
theorem log_growth (j : ℕ) {x A : ℝ} (px : 0 < x) (pA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A*(log n)^j ≤ (n:ℝ)^x := by
  have z := (isLittleO_log_rpow_rpow_atTop (j:ℝ) px).bound (inv_pos.mpr pA)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually z,eventually_ge_atTop 1] with n b h
  have l : 0 ≤ log n := log_nonneg (by exact_mod_cast h)
  have g : (log n)^j ≤ A⁻¹*(n:ℝ)^x := by
    simpa only [rpow_natCast,Real.norm_of_nonneg (pow_nonneg l j),
      Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) x)] using b
  exact (le_inv_mul_iff₀ pA).mp g

theorem cross_control (r : ℕ) (hl : 1 ≤ log n) (hr : (r:ℝ) ≤ 20*log n)
    (v : V ≤ (n:ℝ)^(-a k/3)) (w : W ≤ (n:ℝ)^(-a k/3))
    (hn : 0 < (n:ℝ)) (cap : 440*(log n)^2 ≤ (n:ℝ)^(2*a k/15)) :
    2*r*((n:ℝ)^(a k/5)*V) + (r:ℝ)^2*((n:ℝ)^(a k/5)*W) ≤ 1 := by
  have l : 0 < log n := by linarith
  have two {z : ℝ} (h : z ≤ (n:ℝ)^(-a k/3)) :
      (n:ℝ)^(a k/5)*z ≤ ((n:ℝ)^(2*a k/15))⁻¹ := by
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)^(a k/5))).trans_eq ?_
    rw [← rpow_add hn,show a k/5 + -a k/3 = -(2*a k/15) by ring,rpow_neg hn.le]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (two v) (by positivity))
    (mul_le_mul_of_nonneg_left (two w) (by positivity))) ?_
  rw [← add_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact le_trans (by nlinarith [pow_le_pow_left₀ (by positivity) hr 2]) cap

theorem singleton_control (r : ℕ) (hr : r = 1) (pl : 1 ≤ L) (pc : 0 < C)
    (mc : L^(-(2*(k:ℝ))) ≤ M) (rc : c/L ≤ ρ) (upper : U ≤ C/(ρ*M))
    (room : (2+1000000*C)*L^(2*k+1) ≤ D) :
    (2+(r:ℝ)*U)^r ≤ D := by
  have l : 0 < L := by linarith
  have h : 0 < c := c_pos
  have p : 0 < L^(-(2*(k:ℝ))) := by positivity
  have z : U ≤ 1000000*C*L^(2*k+1) := by
    calc
      _ ≤ C/(ρ*M) := upper
      _ ≤ C/(c/L*L^(-(2*(k:ℝ)))) :=
        div_le_div_of_nonneg_left pc.le (by positivity) (mul_le_mul rc mc p.le
          ((div_pos h l).le.trans rc))
      _ = _ := by
        rw [rpow_neg l.le,show (2:ℝ)*k = ((2*k:ℕ):ℝ) by push_cast; rfl,
          rpow_natCast,pow_succ,c]
        field_simp
  rw [hr,Nat.cast_one,one_mul,pow_one]
  linarith only [room,z,one_le_pow₀ (n:=2*k+1) pl]

end
end Ulam.Moment
