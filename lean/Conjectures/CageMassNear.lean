import Conjectures.CageMassBound
import Mathlib.Analysis.SpecificLimits.Normed

namespace MooreGap.Cage.Mass
open Finset Roots Real Filter Topology
noncomputable section

variable {D r E : ℝ}

theorem neighbourhood {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 a, P x)
    (hr : 0 < r) (h1 : r < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ x, |x-a| ≤ r^m → P x := by
  obtain ⟨δ,hδ,s⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h1).eventually
    (gt_mem_nhds hδ)] with m hm
  exact fun x hx => s (by rw [Real.dist_eq]; exact hx.trans_lt hm)

theorem near (hd : 2 < D) (hr : 0 < r) (h1 : r < 1) (i : Fin 256)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 257 ∣ m+1 → ∀ x, |x-alpha i| ≤ r^m →
      |test D m i x - ((m:ℝ)+1)| ≤ ε := by
  obtain ⟨B,hB,b⟩ := interior_bound i
  have dp := denom hd i
  have ratio : ∀ᶠ x in 𝓝 (alpha i), |(D+x)/(D+alpha i)| ≤ 2 := by
    have ct : Continuous (fun x : ℝ => |(D+x)/(D+alpha i)|) := by fun_prop
    apply (ct.continuousAt.eventually (gt_mem_nhds
      (show |(D+alpha i)/(D+alpha i)| < 2 by rw [div_self dp.ne',abs_one];norm_num))).mono
    exact fun _ h => le_of_lt h
  have sq := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr.le h1
  have lin := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le h1
  have l := (sq.const_mul (2*w i*B^3)).add
    ((lin.add (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h1)).div_const (D+alpha i))
  simp only [pow_one,mul_zero,add_zero,zero_div] at l
  filter_upwards [l.eventually (gt_mem_nhds hε),neighbourhood (b.and ratio) hr h1]
    with m small loc
  intro hm x hx
  obtain ⟨bx,rt⟩ := loc x hx
  refine (pointwise hd hm i b.self_of_nhds bx rt).trans ?_
  have := w_pos i
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  apply le_trans _ (le_of_lt small)
  apply le_of_eq
  ring

theorem outside (hd : 2 < D) (hr : 0 < r)  {s : ℝ}
    (hs : 0 ≤ s) (lt : s < r) (i : Fin 256) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 257 ∣ m+1 → ∀ x, r^m ≤ |x-alpha i| →
      |(D+x)*p m x| ≤ E*s^m → |test D m i x| ≤ ε := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hr.le)
    ((div_lt_one hr).mpr lt)
  have b := (a.const_mul E).const_mul (w i/(D+alpha i))
  rw [mul_zero,mul_zero] at b
  filter_upwards [b.eventually (gt_mem_nhds hε)] with m hm
  intro div x hx he
  apply (far hd div i (pow_pos hr m) hx he).trans
  simpa only [div_pow,mul_div_assoc] using le_of_lt hm

end
end MooreGap.Cage.Mass
