module

public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real

public section

open Filter Topology

namespace Prove2MeErdosReveszNewSite.Records

/-- A nondecreasing record process inherits its limit from the dyadic
subsequence if the normalization changes by a factor tending to one
between indices at most a factor of two apart. -/
theorem interpolate (f s : ℕ → ℝ) (C : ℝ) (hf : Monotone f) (hs : Tendsto s atTop atTop)
    (hscale : ∀ (u v : ℕ → ℕ), Tendsto u atTop atTop →
      (∀ᶠ k in atTop, u k ≤ v k ∧ v k ≤ 2 * u k) →
      Tendsto (fun k => s (v k) / s (u k)) atTop (𝓝 1))
    (h : Tendsto (fun k : ℕ => f (2 ^ k) / s (2 ^ k)) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => f n / s n) atTop (𝓝 C) := by
  let k := Nat.log 2
  let L := fun n : ℕ => 2 ^ k n
  let U := fun n : ℕ => 2 ^ (k n + 1)
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (2 ^ m : ℕ)] with n hn
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hk' : Tendsto (fun n => k n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (k n)) hk
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => (k n).lt_two_pow_self.le) hk
  have hU : Tendsto U atTop atTop :=
    tendsto_atTop_mono (fun n => (k n + 1).lt_two_pow_self.le) hk'
  have bracket : ∀ᶠ n in atTop, L n ≤ n ∧ n ≤ U n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨Nat.pow_log_le_self 2 hn.ne', (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le⟩
  have twice (n : ℕ) : U n = 2 * L n := pow_succ' 2 (k n)
  have lo : Tendsto (fun n => f (L n) / s n) atTop (𝓝 C) := by
    have scale := hscale L id hL <| bracket.mono fun n hn =>
      ⟨hn.1, hn.2.trans_eq (twice n)⟩
    have t := (h.comp hk).div scale one_ne_zero
    rw [div_one] at t
    refine t.congr' ?_
    filter_upwards [(hs.comp hL).eventually (eventually_gt_atTop 0)] with n hn
    exact div_div_div_cancel_right₀ hn.ne' _ _
  have hi : Tendsto (fun n => f (U n) / s n) atTop (𝓝 C) := by
    have scale := hscale id U tendsto_id <| bracket.mono fun n hn =>
      ⟨hn.2, (twice n).trans_le (Nat.mul_le_mul_left 2 hn.1)⟩
    have t := (h.comp hk').mul scale
    rw [mul_one] at t
    refine t.congr' ?_
    filter_upwards [(hs.comp hU).eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [bracket, hs.eventually (eventually_ge_atTop 0)] with n hn hsn
    exact div_le_div_of_nonneg_right (hf hn.1) hsn
  · filter_upwards [bracket, hs.eventually (eventually_ge_atTop 0)] with n hn hsn
    exact div_le_div_of_nonneg_right (hf hn.2) hsn

end Prove2MeErdosReveszNewSite.Records
