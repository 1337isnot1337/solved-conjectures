import Conjectures.SumCurveFrequency

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
variable {U : ℕ → Finset ℤ}

theorem QuasiSidon.defect_limit (h : QuasiSidon U) :
    Tendsto (fun n => defect (U n)) atTop (𝓝 0) := by
  have he := ((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop h.grows)).sub (h.distinct.const_mul 2)
  rw [show (1:ℝ)+0-2*(1/2)=0 by norm_num] at he
  apply he.congr'
  filter_upwards [h.grows.eventually (eventually_gt_atTop 0)] with n hn
  have hp : 0 < ((U n).card:ℝ) := hn
  change 1 + 1/((U n).card:ℝ) - 2*distinctRatio (U n) = defect (U n)
  rw [distinctRatio,defect,collisions]
  field_simp

theorem QuasiSidon.eventual (h : QuasiSidon U) (ha : threshold < a) :
    ∀ᶠ n in atTop, freq (sizes U) n < a := by
  have hp := threshold_pos.trans ha
  have ht := pow_lt_pow_left₀ ha threshold_pos.le (by decide : 2 ≠ 0)
  rw [threshold_sq,div_lt_iff₀ height_pos,mul_comm] at ht
  have he := overhead_limit.mul_const (2/a^2)
  rw [one_mul] at he
  obtain ⟨Q,hq,hQ⟩ := ((eventually_gt_atTop 0).and
    (he.eventually (gt_mem_nhds ((div_lt_iff₀ (by positivity : 0 < a^2)).mpr ht)))).exists
  have hl := ((tendsto_const_nhds (x:=2/a^2)).add
    (h.defect_limit.const_mul (Q:ℝ))).const_mul (overhead Q)
  rw [mul_zero,add_zero] at hl
  filter_upwards [eventually_ge_atTop Q,hl.eventually (gt_mem_nhds hQ),
    h.grows.eventually (eventually_gt_atTop 0)] with n hn hh hk
  have hk' : 0 < (U n).card := by exact_mod_cast (show 0 < ((U n).card:ℝ) from hk)
  exact lt_of_not_ge fun hf => hh.not_ge ((h.contained n).upper hk' hn hq hp hf)

theorem QuasiSidon.upper (h : QuasiSidon U) :
    limsup (freq (sizes U)) atTop ≤ threshold := by
  apply (limsup_le_iff
    (isCoboundedUnder_le_of_le atTop (x:=(0:ℝ)) fun n => by unfold freq;positivity)
    (isBoundedUnder_of_eventually_le
      ((h.eventual (lt_add_one threshold)).mono fun _ hh => hh.le))).mpr
  exact fun _ => h.eventual

end
end SumCurve
