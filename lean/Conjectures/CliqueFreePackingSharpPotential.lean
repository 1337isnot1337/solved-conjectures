import Conjectures.CliqueFreePackingSharpIteration

/-! Bounds on the three losses and skipped proposals in any prefix. -/

namespace CliqueFreePacking.Sharp
open Finset Real
noncomputable section

structure Margins (a : Rates) (η : ℝ) (T : ℕ) : Prop extends a.Valid where
  eta : 0 < η
  variance_nn : 0 ≤ a.variance
  energy : 2*(a.R₀ + T*a.E) ≤ 3*a.R
  multiplier : 3*a.α ≤ η/40
  error : T*a.E ≤ η/40
  count : 3*a.R/a.U + T*a.E ≤ a.K*(η/40)
  excess : 30*a.α*a.R^2 + T*a.variance + a.exposure*(a.K*a.R₀ + T*a.E) +
    T*a.E ≤ a.Z*(η/40)

variable {a : Rates} {η : ℝ} {s : History} {t T : ℕ}

theorem Margins.restrict (m : Margins a η T) (ht : t ≤ T) : Margins a η t := by
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) m.err
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) m.variance_nn
  refine {m with energy := ?_, error := he.trans m.error, count := ?_, excess := ?_}
  · linarith only [he,m.energy]
  · linarith only [he,m.count]
  linarith only [he,hv,m.excess,mul_le_mul_of_nonneg_left he m.coeff]

namespace Prefix

variable (h : Prefix a s t) (m : Margins a η t)
include h m

theorem loss_drop : (∑ i ∈ range t, s.D i) ≤ 3*a.R := by
  have hs := mul_nonneg m.gain.le (sum_nonneg (s:=range t)
    (fun i hi => mul_nonneg m.group.le (h.rounds i (mem_range.mp hi)).skip))
  linarith only [hs,h.total_energy,m.energy]

theorem skipped : (∑ i ∈ range t, a.β*s.A i) ≤ 3*a.R/a.U := by
  have hd := sum_nonneg (s:=range t) fun i hi => (h.rounds i (mem_range.mp hi)).drop
  rw [le_div_iff₀ m.gain,mul_comm]
  linarith only [hd,h.total_energy,m.energy]

theorem lost_counter : (∑ i ∈ range t, s.k i) ≤ η/40 := by
  apply le_of_mul_le_mul_left _ m.counter
  exact h.total_counter.trans ((add_le_add_left (h.skipped m) _).trans m.count)

theorem lost_excess : (∑ i ∈ range t, s.l i) ≤ η/40 := by
  apply le_of_mul_le_mul_left _ m.margin
  have c := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) m.alpha) m.load.le
  have hd := mul_le_mul_of_nonneg_left (h.loss_drop m) c
  have he := mul_le_mul_of_nonneg_left h.total_exposure m.coeff
  linarith only [h.total_pruning,hd,he,m.excess]

theorem retained : 1-η/10 ≤ s.W t ∧ s.W t ≤ 1+t*a.E := by
  refine ⟨?_,h.upper⟩
  have hd : (a.α/a.R)*(∑ i ∈ range t, s.D i) ≤ η/40 := by
    refine le_trans (mul_le_mul_of_nonneg_left (h.loss_drop m) (div_nonneg m.alpha m.load.le)) ?_
    rw [show a.α/a.R*(3*a.R) = 3*a.α by field_simp [m.load.ne']]
    exact m.multiplier
  linarith only [h.total_loss,hd,h.lost_counter m,h.lost_excess m,m.error]

end Prefix
end
end CliqueFreePacking.Sharp
