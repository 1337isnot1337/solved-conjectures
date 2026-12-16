import Conjectures.Asides.Xkcd2529Scale
import Conjectures.Asides.Xkcd2529Excess
import Conjectures.Asides.Xkcd2529Frequency
import Conjectures.Asides.Xkcd2529Subballistic

/-! # Exponentially unlikely scores at wide spacing -/

namespace MarbleWalk
open Filter Slots Blocks
noncomputable section

theorem walk_excess : WalkExcess := sub_ballistic.walkExcess

private theorem defect_decay {N h : ℕ} {D α b δ : ℝ}
    (hs : Scale N h D) (ex : Excess N (δ*h))
    (small : δ ≤ b/12) (large : 4 * Real.log 3 ≤ b*h)
    (hp : ∀ f, chance (margin N) (fun w => scan w f 0 (margin N) < α*margin N)
      ≤ Real.exp (-b*h))
    (hd : chance (4*h) (fun w => (h:ℝ) < D * diameter w) ≤ Real.exp (-b*h)) :
    chance N (fun w => ¬Good N h D α 0 w) ≤ Real.exp (-(b/2)*h) := by
  apply (one_bad hs ex hp hd).trans
  conv => lhs; arg 1; rw [← Real.exp_log (by norm_num : (0:ℝ)<3)]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg h)]

private theorem control {h : ℕ} {D d b : ℝ} (hD : 0 < D) (hd : 0 < d) (hb : b ≤ d)
    (ht : chance (4*h) (fun w => (1/(4*D)) * (↑(4*h:ℕ):ℝ) < diameter w) ≤
      Real.exp (-d * (↑(4*h:ℕ):ℝ))) :
    chance (4*h) (fun w => (h:ℝ) < D * diameter w) ≤ Real.exp (-b*h) := by
  apply le_trans (chance_mono ?_) (ht.trans ?_)
  · intro w _ hw
    push_cast
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  · rw [Real.exp_le_exp]
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith : -d*4 ≤ -b) (Nat.cast_nonneg h)

/-- At any positive linear threshold above two, the exponential rate in k
can be made arbitrarily large by taking N sufficiently large. -/
theorem wide_bound
    {B ρ : ℝ} (hB : 0 < B) (hr : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0 < k →
      chance (N*k) (fun w => 2+2*ρ*k ≤ (maximum N k w : ℝ)) ≤
        (1+(k:ℝ)^2) * 2^k * Real.exp (-B*(ρ*k)) := by
  obtain ⟨α,c,ha,hc,hp⟩ := pattern_frequency
  let D := max 1 (1003 / (α^2 * Real.exp (-B)))
  have hD : 1 ≤ D := le_max_left _ _
  have hd : 0 < D := by linarith
  have he : 1003 ≤ D * α^2 * Real.exp (-B) := by
    rw [mul_assoc, ← div_le_iff₀ (by positivity)]
    exact le_max_right _ _
  obtain ⟨d,hd',ht⟩ := sub_ballistic.diam (show 0 < 1/(4*D) by positivity)
  let b := min c d
  have hb : 0 < b := lt_min hc hd'
  let δ := min (b/12) (ρ*b/8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have rad : Tendsto (fun n => 4 * radius D n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide)) (radius_top hd)
  have hh : Tendsto (fun n => b * radius D n) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (radius_top hd)).const_mul_atTop hb
  filter_upwards [scale_eventual hD,excess_radius walk_excess hd hδ,
    margin_top.eventually hp, rad.eventually ht,
    hh.eventually (eventually_ge_atTop (4*Real.log 3)),
    hh.eventually (eventually_ge_atTop (4*B))] with N hs ex freq diam lg lg'
  let h := radius D N
  have h₁ (f : Bool) : chance (margin N) (fun w => scan w f 0 (margin N) < α*margin N)
      ≤ Real.exp (-b*h) := by
    apply (freq f).trans
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    have hle : h ≤ margin N := by have := hs.small; unfold h; omega
    exact mul_le_mul (min_le_left _ _) (Nat.cast_le.mpr hle) (Nat.cast_nonneg _) hc.le
  have h₂ := control hd hd' (show b ≤ d from min_le_right _ _) diam
  have h₃ := defect_decay hs ex (show δ ≤ b/12 from min_le_left _ _) lg h₁ h₂
  intro k hk
  apply upper_reduction hs hk ha hB hr he ex h₃ (by positivity)
    (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  have h₄ : δ ≤ ρ*b/8 := min_le_right _ _
  linarith [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (radius D N)),
    mul_le_mul_of_nonneg_right lg' hr.le]

end
end MarbleWalk
