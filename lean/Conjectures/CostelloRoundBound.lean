import Conjectures.CostelloInterpolation
import Conjectures.CostelloPush

namespace Costello
open Finset
noncomputable section

open Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def penalty (a : I → ℤ) (n : ℕ) := (Fintype.card I:ℝ)^2 / ringSize a n

omit [DecidableEq I] in
theorem penalty_zero (a : I → ℤ) : Tendsto (penalty a) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (modulus_top (scale_pos a))

theorem penalty_le (ha : Rich a) (n : ℕ) :
    (Fintype.card I:ℝ)^2 * n^(Fintype.card I-1-1) / denom a n ≤ penalty a n := by
  let k := Fintype.card I-1-1
  have hk : Fintype.card I-1 = k+1 := by have := ha.size;unfold k;omega
  have he : denom a n = (ringSize a n:ℝ)^k * ringSize a n := by rw [denom,hk,pow_succ]
  have hp : 0 < (ringSize a n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [he,penalty,div_mul_eq_div_div,div_le_div_iff_of_pos_right hp,div_le_iff₀ (pow_pos hp k)]
  have hn : (n:ℝ) ≤ ringSize a n := by exact_mod_cast (interval_lt a n).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn k) (by positivity)

abbrev normal (a : I → ℤ) := density (scale a) (Fintype.card I-1)

theorem round_bound (ha : Rich a) (P : Colors a n) :
    normal a (least a) n ≤ P.both a + penalty a n := by
  rw [pull_both ha]
  have hh : weights (P.red ∘ enc a) := fun j => P.red_unit (enc a j)
  have hb := div_le_div_of_nonneg_right (round_least ha hh) (denom_pos a n).le
  rw [add_div] at hb
  exact hb.trans (add_le_add_right (penalty_le ha n) _)

end
end Costello
