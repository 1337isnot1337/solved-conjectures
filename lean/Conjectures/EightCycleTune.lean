import Conjectures.EightCycleRatio

/-! Choose the integer scale so that enough copies fit, the edge
count is attainable and the saving survives the change of variable. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

open Real

theorem tune {v d : ℕ} {α : ℝ} (hd : 0 < d) (hα : 0 < α) (ratio : α*v < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ Y : ℕ, ∀ᶠ n : ℕ in atTop, ∃ y : ℕ,
      Y ≤ y ∧ 2*y^v ≤ n ∧ 0 < 2*y ∧
      2*(2*y)*⌈(n:ℝ)^((1:ℝ)+α)⌉₊ ≤ n*y^(d+2) ∧
      ((y:ℝ)^(2*d-1:ℕ)) ≤ (n:ℝ)^(2*α-η) := by
  let γ := α/d
  have pos : 0 < (d:ℝ) := by positivity
  have hg : 0 < γ := by unfold γ; positivity
  have fit : γ*v < 1 := by
    rw [show γ*(v:ℝ) = α*v/d by unfold γ; ring]
    exact (div_lt_iff₀ pos).mpr (by simpa using ratio)
  have size : γ*d = α := div_mul_cancel₀ _ pos.ne'
  have gain : γ*((2*d-1:ℕ):ℝ) < 2*α-γ/2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*d),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith only [hg,size]
  refine ⟨γ/2,by positivity,fun Y => ?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_power hg Y,eventually_power hg 8,
    rounded_cap hg fit 2,rounded_cap hg gain 1] with n hn low room cap loss
  let y := ⌈(n:ℝ)^γ⌉₊
  have hy : (n:ℝ)^γ ≤ y := Nat.le_ceil _
  have lo : 8 ≤ (y:ℝ) := room.trans hy
  have py : 8 ≤ y := by exact_mod_cast lo
  rw [rpow_one] at cap
  rw [Nat.cast_one,one_mul] at loss
  refine ⟨y,Nat.cast_le.mp (low.trans hy),by exact_mod_cast cap,by omega,?_,loss⟩
  apply rounded_edges hα (by exact_mod_cast hn) lo
  exact le_trans (le_of_eq (by rw [← rpow_mul_natCast (Nat.cast_nonneg n),size]))
    (pow_le_pow_left₀ (by positivity) hy d)

end
end EightCycle.Power
