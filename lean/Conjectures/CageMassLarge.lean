import Conjectures.CageMassNear
import Conjectures.MooreRootsPower

/-! The principal eigenvalue lies outside all the selected clusters.
Its contribution divided by the graph order decays exponentially. -/

namespace MooreGap.Cage.Mass
open Finset Roots Real Filter Topology
noncomputable section

variable {t D r : ℝ}

theorem principal_abs (ht : 1 < t) (hD : t*D = t^2+1) (m : ℕ) :
    |p m D| ≤ ((m:ℝ)+1)*t^m := by
  have tp := zero_lt_one.trans ht
  have h := principal_bound (one_le_pow₀ ht.le : (1:ℝ) ≤ t^2) m
  rw [← hD,scale,abs_mul,abs_of_pos (pow_pos tp _),pow_right_comm,sq] at h
  apply le_of_mul_le_mul_left _ (pow_pos tp m)
  linarith only [h]

theorem principal (ht : 1 < t) (hd : 2 < D) (hD : t*D = t^2+1) (i : Fin 256)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 257 ∣ m+1 → ∀ n : ℝ, (t^2)^m ≤ n →
      |test D m i D| ≤ ε*n := by
  let c := w i/(D+alpha i)*(D+D)/(D-2)
  have tp := zero_lt_one.trans ht
  have dp : 0 < D := by linarith
  have t1 := tendsto_pow_const_div_const_pow_of_one_lt 1 ht
  have t0 := tendsto_pow_const_div_const_pow_of_one_lt 0 ht
  have small := (t1.add t0).const_mul c
  simp only [pow_one,pow_zero,← add_div,add_zero,mul_zero] at small
  filter_upwards [small.eventually (gt_mem_nhds hε)] with m hm
  intro dvd n bound
  have le : D-2 ≤ |D-alpha i| :=
    le_trans (by linarith [(abs_lt.mp (interior i)).2]) (le_abs_self _)
  have e : |(D+D)*p m D| ≤ (D+D)*(((m:ℝ)+1)*t^m) := by
    rw [abs_mul,abs_of_pos (add_pos dp dp)]
    exact mul_le_mul_of_nonneg_left (principal_abs ht hD m) (by positivity)
  apply (far hd dvd i (by linarith : 0 < D-2) le e).trans
  calc
    _ = c * (((m:ℝ)+1)/t^m) * (t^2)^m := by
      rw [pow_right_comm,sq]
      unfold c
      field_simp
    _ ≤ _ := mul_le_mul (le_of_lt hm) bound (by positivity) hε.le

theorem distant (hd : 2 < D) (hr : 0 ≤ r) (h1 : r < 1) (i : Fin 256) :
    ∀ᶠ m : ℕ in atTop, r^m < |D-alpha i| := by
  have pos : 0 < D-alpha i := by linarith [(abs_lt.mp (interior i)).2]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr h1).eventually
    (gt_mem_nhds (abs_pos.mpr pos.ne'))

end
end MooreGap.Cage.Mass
