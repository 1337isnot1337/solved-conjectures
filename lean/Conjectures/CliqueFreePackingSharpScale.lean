import Conjectures.CliqueFreePackingSharpBounds
import Conjectures.CliqueFreePackingRarity

/-! The proposal and rejection tails are exponentially small in a
power of the multiplier bound. This absorbs polynomially many tests. -/

namespace CliqueFreePacking.Sharp
open Real Filter Drift
noncomputable section

structure Scale (R U μ θ E : ℝ) : Prop where
  large : 1000 ≤ U
  load : 0 ≤ R
  load_le : R ≤ U
  weight : 0 < μ
  tiny : μ ≤ U^(-6000:ℤ)
  step : θ = U^(-100:ℤ)
  err : U^(-112:ℤ) ≤ E
  small : E ≤ θ

namespace Scale
variable {R U μ θ E : ℝ} (s : Scale R U μ θ E)
include s

theorem pos : 0 < U := by linarith only [s.large]

theorem theta : PowerBound U (-100) θ := s.step.symm ▸ PowerBound.exact_pow s.large _

theorem error : 0 < E := by
  have := s.pos
  exact lt_of_lt_of_le (by positivity) s.err

theorem weight_cap : PowerBound U (-5980) (cap U μ) := by
  have m : PowerBound U (-6000) μ := ⟨s.large,s.weight.le,s.tiny⟩
  have u : PowerBound U 1 U := ⟨s.large,s.pos.le,by rw [zpow_one]⟩
  exact ((u.pow 20).mul m).raise (by decide)

theorem error_div : U^(-113:ℤ) ≤ E/20 :=
  lower_div s.large s.err (PowerBound.constant s.large (by norm_num) (by norm_num)) (by norm_num)

theorem bounds : TailBounds R U μ θ E := by
  have t := s.theta
  have u : PowerBound U 1 U := ⟨s.large,s.pos.le,by rw [zpow_one]⟩
  have r : PowerBound U 1 R := ⟨s.large,s.load,by rw [zpow_one];exact s.load_le⟩
  have a : PowerBound U 1 2 := .constant s.large (by norm_num) (by norm_num)
  have b : PowerBound U 1 5 := .constant s.large (by norm_num) (by norm_num)
  have c : PowerBound U 1 32 := .constant s.large (by norm_num) (by norm_num)
  have h := (a.mul t).add ((b.mul t).mul r)
  refine ⟨s.load,by linarith only [s.large],s.weight,t.nonneg,t.unit (by decide),
    s.error,h.unit (by decide),?_⟩
  exact (h.mul ((u.pow 20).mul t)).lower
    (lower_div s.large s.error_div c (by norm_num)) (by decide)

theorem base : Tiny U 0 (tailBase U μ E) := by
  have t := s.theta
  have u : PowerBound U 1 U := ⟨s.large,s.pos.le,by rw [zpow_one]⟩
  have e : PowerBound U (-100) E := ⟨s.large,s.error.le,s.small.trans t.le⟩
  have a : PowerBound U 1 2 := .constant s.large (by norm_num) (by norm_num)
  have b : PowerBound U 1 4 := .constant s.large (by norm_num) (by norm_num)
  have h := (b.mul s.weight_cap).mul ((a.mul (u.pow 20)).add (e.div (by norm_num : (1:ℝ) ≤ 20)))
  have hp := s.bounds.cap_pos
  have := s.pos
  have := s.error
  refine Tiny.ratio h (by positivity) ?_ (j := -226) (by decide)
  rw [sq]
  exact lower_mul s.large s.error_div s.error_div

theorem missed : Tiny U 3 (miss U μ E) := by
  have a : PowerBound U 1 2 := .constant s.large (by norm_num) (by norm_num)
  have inv := lower_div s.large (show U^(0:ℤ) ≤ 1 by rw [zpow_zero])
    s.weight_cap s.bounds.cap_pos
  exact (Tiny.mul a s.base).add (Tiny.rejected s.large s.error_div inv (by decide))

end Scale
end
end CliqueFreePacking.Sharp
