import Conjectures.RohrbachLimit
import Conjectures.RohrbachInverse
import Conjectures.PostageConvergence

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem Limit.counted (hc : Limit C) :
    Tendsto (fun n : ℕ => (g n:ℝ)^2/n) atTop (𝓝 C) := by
  have hf : Tendsto (F true 2) atTop atTop :=
    tendsto_atTop.mpr (eventually_large true (by decide))
  have ht := (((small 1).comp hf).pow 2).mul hc
  rw [one_pow,one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_large true (by decide : 0 < 2) 1] with n hn
  have h : 0 < (F true 2 n:ℝ) := by exact_mod_cast hn
  rw [zero_counted,Nat.cast_add,Nat.cast_one]
  simp only [Function.comp_apply,ratio]
  rw [← mul_div_assoc,← mul_pow]
  congr 2
  field_simp

theorem Limit.one_le (hc : Limit C) : 1 ≤ C := by
  apply ge_of_tendsto hc.counted
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
  exact_mod_cast (Nat.le_succ n).trans (g_sq n)

theorem Limit.reverse (hc : Limit C) :
    Tendsto (fun n : ℕ => (n:ℝ)/(g n:ℝ)^2) atTop (𝓝 (1/C)) := by
  have hp : 0 < C := zero_lt_one.trans_le hc.one_le
  simpa [one_div] using hc.counted.inv₀ hp.ne'

theorem range_lower (hk : 0 < k) :
    ((reach k + 1 : ℕ):ℝ) / (g (reach k+1) : ℝ)^2 - 1/(k:ℝ)^2 ≤
      (reach k : ℝ) / (k:ℝ)^2 := by
  have hn : k < g (reach k+1) := lt_of_not_ge (by rw [inverse hk];omega)
  rw [sub_le_iff_le_add,← add_div,Nat.cast_add,Nat.cast_one]
  gcongr

theorem range_upper (hk : 0 < k) :
    (reach k : ℝ) / (k:ℝ)^2 ≤ (reach k:ℝ) / (g (reach k):ℝ)^2 := by
  have hu := mem_targets.mp (range_mem hk)
  have hp := g_pos (reach k)
  gcongr

theorem Limit.range_limit (hc : Limit C) :
    Tendsto (fun k : ℕ => (reach k:ℝ) / (k:ℝ)^2) atTop (𝓝 (1/C)) := by
  have ht : Tendsto (fun k : ℕ => reach k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ _) range_large
  have hz : Tendsto (fun k : ℕ => (1:ℝ)/(k:ℝ)^2) atTop (𝓝 0) := by
    simpa [div_pow] using
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop).pow 2
  have hl := (hc.reverse.comp ht).sub hz
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (hc.reverse.comp range_large)
    ((eventually_gt_atTop 0).mono fun _ hk => range_lower hk)
    ((eventually_gt_atTop 0).mono fun _ hk => range_upper hk)

end
end Rohrbach
