import Conjectures.PostageBounds
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

def ratio (pos : Bool) (h n : ℕ) : ℝ := (F pos h n : ℝ)^h/n

theorem ratio_nonneg (pos : Bool) (h n : ℕ) : 0 ≤ ratio pos h n := by
  unfold ratio
  positivity

theorem ratio_le (pos : Bool) (hh : 0 < h) (n : ℕ) : ratio pos h n ≤ (2*(h:ℝ))^h := by
  by_cases hn : n = 0
  · rw [hn,ratio,Nat.cast_zero,div_zero]
    positivity
  rw [ratio,div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
  exact_mod_cast power_bound pos hh n

def scale (D d u : ℕ) := D * u^d

theorem scale_pos (hD : 0 < D) (hu : 0 < u) (d : ℕ) : 0 < scale D d u :=
  mul_pos hD (pow_pos hu _)

theorem scale_mono (D d : ℕ) : Monotone (scale D d) := by
  intro i j h
  exact Nat.mul_le_mul_left D (Nat.pow_le_pow_left h _)

theorem next_point (hD : 0 < D) (hd : 0 < d) (hn : 0 < n) (hh : 0 < h)
    (hu : n*(scale D d u)^h ≤ m) :
    ∃ v, u ≤ v ∧ n*(scale D d v)^h ≤ m ∧ m < n*(scale D d (v+1))^h := by
  let f := fun v => n*(scale D d v)^h
  have unb : ∃ v, m < f v := by
    refine ⟨m+1,(Nat.lt_succ_self m).trans_le ?_⟩
    exact (Nat.le_self_pow hd.ne' _).trans ((Nat.le_mul_of_pos_left _ hD).trans
      ((Nat.le_self_pow hh.ne' (scale D d (m+1))).trans (Nat.le_mul_of_pos_left _ hn)))
  have hmin := Nat.find_spec unb
  have hv : u < Nat.find unb := by
    by_contra! h'
    exact hmin.not_ge (le_trans
      (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (scale_mono D d h') h)) hu)
  refine ⟨Nat.find unb - 1,by omega,le_of_not_gt (Nat.find_min unb (by omega)),?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ Nat.find unb by omega)]
  exact hmin

theorem small (C : ℝ) :
    Tendsto (fun u : ℕ => 1+C/u) atTop (𝓝 1) := by
  simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=C)).div_atTop tendsto_natCast_atTop_atTop)

theorem scale_ratio (hD : 0 < D) (d h : ℕ) :
    Tendsto (fun u : ℕ => ((scale D d (u+1):ℝ) / scale D d u)^h) atTop (𝓝 1) := by
  have hh := ((small 1).pow d).pow h
  rw [one_pow,one_pow] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hD' : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hu' : (u:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  simp [scale,div_eq_mul_inv]
  field_simp
  rw [div_pow]

end
end Postage
