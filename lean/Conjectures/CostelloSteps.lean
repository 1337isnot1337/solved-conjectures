import Conjectures.CostelloCoordinate
import Mathlib.Topology.Order.LiminfLimsup

namespace Costello
open Finset
noncomputable section

open Filter
open scoped Topology
variable {r s D k : ℕ}

theorem later (h : r < s) (N n : ℕ) (hn : N*(s-r) ≤ n) :
    ∃ t ≥ N, n ≤ nextN r s t ∧ nextN r s t ≤ n + s := by
  have hp : 0 < s-r := Nat.sub_pos_of_lt h
  have hm := Nat.mod_lt n hp
  have he := Nat.mod_add_div n (s-r)
  refine ⟨n/(s-r)+1,le_trans ((Nat.le_div_iff_mul_le hp).mpr hn) (Nat.le_succ _),?_⟩
  rw [nextN,add_mul,one_mul,mul_comm (n/(s-r))]
  omega

theorem next_top (h : r < s) : Tendsto (nextN r s) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => n) _ tendsto_id
  intro t
  exact (Nat.le_mul_of_pos_right t (Nat.sub_pos_of_lt h)).trans (Nat.le_add_left _ _)

theorem modulus_top (hD : 0 < D) :
    Tendsto (fun n : ℕ => (modulus D n:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono (f:=fun n : ℕ => n) _ tendsto_id
  intro n
  exact (Nat.le_mul_of_pos_left n hD).trans (Nat.le_succ _)

theorem ratio_tendsto (hD : 0 < D) (s k : ℕ) :
    Tendsto (fun n : ℕ => ((modulus D (n+s):ℝ)/(modulus D n:ℝ))^k) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(D:ℝ)*s)).div_atTop (modulus_top hD))).pow k
  rw [add_zero,one_pow] at h
  apply h.congr'
  filter_upwards with n
  have hp : (modulus D n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  congr 1
  field_simp
  simp only [modulus]
  push_cast
  ring

end
end Costello
