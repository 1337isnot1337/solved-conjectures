import Conjectures.SumCurveDensity

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

variable {k : ℕ → ℕ}

theorem Density.from_seq (h : Density k c) (hD : 0 < D) (hd : 0 < d)
    (hu : ∀ᶠ v in atTop, Built n Q w a (scale D d v))
    (hf : overhead Q*a < c * Real.sqrt (n+6:ℝ)) :
    kept n Q w / (n+6:ℝ) ≤ lower k := by
  apply le_of_not_gt
  intro hlt
  obtain ⟨r,hr',hr⟩ := exists_between hlt
  apply hr'.not_ge
  by_cases hp : r ≤ 0
  · exact hp.trans (lower_bound k)
  have hh : ∀ᶠ N in atTop, overhead Q*a < freq k N * Real.sqrt (n+6:ℝ) :=
    (h.tends.mul_const _).eventually (lt_mem_nhds hf)
  have hv := (tendsto_const_nhds (x:=r*(n+6:ℝ))).mul (scale_ratio hD d 2)
  rw [mul_one] at hv
  obtain ⟨u,h0⟩ := eventually_atTop.mp
    ((hu.and (eventually_gt_atTop 0)).and
      (hv.eventually (gt_mem_nhds ((lt_div_iff₀ (by positivity : 0 < (n+6:ℝ))).mp hr))))
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop
    (x:=(2:ℝ)) (fun N => ratio_upper N (k N))) ?_
  filter_upwards [eventually_ge_atTop ((n+6)*scale D d u^2),h.fits,hh,
    eventually_gt_atTop 0] with N hn hk h₁ hN
  obtain ⟨v,hv,hl,ht⟩ := next_point hD hd (by omega : 0 < n+6) (by decide : 0 < 2) hn
  obtain ⟨⟨hb,hv'⟩,he⟩ := h0 v hv
  have hx := scale_pos hD hv' d
  have he' : r*(n+6:ℝ)*((scale D d (v+1):ℝ)/scale D d v)^2 < kept n Q w := he
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at he'
  have ht' : (N:ℝ) ≤ (n+6:ℝ)*(scale D d (v+1):ℝ)^2 := by exact_mod_cast ht.le
  rw [ratio,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
  apply (mul_le_mul_of_nonneg_left ht' (le_of_not_ge hp)).trans
  rw [← mul_assoc]
  exact he'.le.trans (hb.below hx hl hk h₁)

end
end SumCurve
