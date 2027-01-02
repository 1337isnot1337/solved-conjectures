import Conjectures.ErdosBarrierHeights.Upper

/-!
# The number of chances at the scale `T`

With `N = ⌊ξ T⌋` shifts and `t = ⌈log (2 N) / log b⌉`, the expected number of successes
`N e^{-λ} λ^t / t!` is at least a constant times `ξ^(1 - r)`, and the constant does not depend on
`ξ`. This is Section 4 of the divisor proof.
-/

namespace ErdosBarrierHeights

open Filter
open HallTenenbaumMinimum (factorial_le_stirling)
open scoped Topology

variable {b : ℝ}

theorem log_divisorScale {L : ℝ} (hL : 0 < L) :
    Real.log (divisorScale b L) = kappa b * L - betaExp b * Real.log L := by
  unfold divisorScale
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_rpow hL]; ring

theorem divisorScale_tendsto (hb : 1 < b) : Tendsto (divisorScale b) atTop atTop := by
  have hκ := kappa_pos hb
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (betaExp b)
  rw [mul_zero] at h1
  have h2 : Tendsto (fun L : ℝ => kappa b * L - betaExp b * Real.log L) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop (half_pos hκ))
    filter_upwards [h1.eventually_le_const (half_pos hκ), eventually_gt_atTop 0] with L h3 h0
    rw [pow_one, one_mul, add_zero, ← mul_div_assoc, div_le_iff₀ h0] at h3
    simp only [id]
    linarith
  refine (Real.tendsto_exp_atTop.comp h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L h0
  rw [Function.comp, ← log_divisorScale h0, Real.exp_log (divisorScale_pos h0)]

theorem pmass_ge_exp {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {t : ℕ} (ht : 0 < t) :
    Real.exp ((α - 1) * lam - t * Real.log α - (t - α * lam) ^ 2 / (α * lam)) /
      (Real.exp 1 * √t) ≤ Real.exp (-lam) * lam ^ t / t.factorial := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hst := factorial_le_stirling ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht0
  have h1 : Real.exp (-lam) * lam ^ t / (Real.exp 1 * √t * (t / Real.exp 1) ^ t) ≤
      Real.exp (-lam) * lam ^ t / t.factorial := by gcongr
  refine le_trans ?_ h1
  have h2 : Real.exp (-lam) * lam ^ t / (Real.exp 1 * √t * (t / Real.exp 1) ^ t) =
      Real.exp (-lam + t * (Real.log lam - Real.log t + 1)) / (Real.exp 1 * √t) := by
    have h3 : lam ^ t = Real.exp (t * Real.log lam) := by
      rw [Real.exp_nat_mul, Real.exp_log hlam]
    have h4 : (t / Real.exp 1 : ℝ) ^ t = Real.exp (t * (Real.log t - 1)) := by
      rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log ht0]
    have h5 : Real.exp (-lam + t * (Real.log lam - Real.log t + 1)) =
        Real.exp (-lam) * Real.exp (t * Real.log lam) / Real.exp (t * (Real.log t - 1)) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [h3, h4, h5]
    field_simp
  rw [h2]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  set u := t / (α * lam) with hu
  have hu0 : 0 < u := by positivity
  have h6 : Real.log t = Real.log α + Real.log lam + Real.log u := by
    rw [← Real.log_mul hα.ne' hlam.ne', ← Real.log_mul (by positivity) hu0.ne', hu]
    congr 1; field_simp
  have h7 := Real.log_le_sub_one_of_pos hu0
  have h8 : (t : ℝ) * (u - 1) = (t - α * lam) ^ 2 / (α * lam) + (t - α * lam) := by
    rw [hu]; field_simp; ring
  have h9 := mul_le_mul_of_nonneg_left h7 ht0.le
  rw [h6]
  nlinarith

theorem threshold_deviation {lb α C₀ L lam a₁ x T M t ℓ l₂ : ℝ} (hlb : 0 < lb) (hα : 0 < α)
    (hC₀ : 0 ≤ C₀) (hℓ : 0 ≤ ℓ) (hlam : |lam - L| ≤ C₀) (e : T / lb = α * L - a₁ * ℓ)
    (h1 : x / lb + T / lb ≤ M / lb) (h2 : M / lb ≤ l₂ / lb + (x / lb + T / lb)) (ht1 : M / lb ≤ t)
    (ht2 : t < M / lb + 1) (ha₁ : 0 < a₁) (hl₂ : 0 ≤ l₂) :
    |t - α * lam| ≤ a₁ * ℓ + ((|x| + l₂) / lb + 1 + α * C₀) := by
  obtain ⟨hlam1, hlam2⟩ := abs_le.1 hlam
  have h3 : |x| / lb = |x / lb| := by rw [abs_div, abs_of_pos hlb]
  have h5 := abs_le.1 (le_refl |x / lb|)
  have h6 : α * lam ≤ α * (L + C₀) := by gcongr; linarith
  have h7 : α * (L - C₀) ≤ α * lam := by gcongr; linarith
  rw [mul_add] at h6
  rw [mul_sub] at h7
  have h9 : 0 ≤ a₁ * ℓ := by positivity
  have h10 : 0 ≤ l₂ / lb := by positivity
  have h11 : 0 ≤ α * C₀ := by positivity
  rw [add_div, h3, abs_le]
  constructor <;> linarith [h5.1, h5.2]

theorem deviation_lt {α L D : ℝ} (hα : 1 < α) (hL : 3 ≤ L) (hD : D ^ 2 ≤ α / 2 * L) :
    D < α * L / 2 := by
  by_contra hnot
  have h0 : 3 < α * L := by nlinarith
  have h1 : (α * L / 2) ^ 2 ≤ D ^ 2 := by
    have := not_lt.1 hnot
    gcongr
  have h2 : α * L * 3 ≤ α * L * (α * L) := by gcongr
  linarith [show (α * L / 2) ^ 2 = α * L * (α * L) / 4 by ring]

theorem chance_estimate {α r C₀ L lam ξ T N t q : ℝ} (hα : 1 < α) (hξ : 0 < ξ)
    (hT : 0 < T) (hL0 : 0 < L) (ht0 : 0 < t) (ht4 : t ≤ 4 * α * L)
    (hN2 : ξ * T / 2 ≤ N) (hdev3 : (t - α * lam) ^ 2 / (α * lam) ≤ 1)
    (htα : t * Real.log α ≤ r * Real.log (2 * (ξ * T)) + Real.log α) (hlam : L - C₀ ≤ lam)
    (hTr : T ^ (1 - r) = Real.exp (-((α - 1) * L)) * √L)
    (hq : Real.exp ((α - 1) * lam - t * Real.log α - (t - α * lam) ^ 2 / (α * lam)) /
      (Real.exp 1 * √t) ≤ q) :
    1 / 2 * (2 : ℝ) ^ (-r) * Real.exp (-((α - 1) * C₀) - Real.log α - 1) /
      (Real.exp 1 * √(4 * α)) * ξ ^ (1 - r) ≤ N * q := by
  have hα0 : 0 < α := by linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) hN2
  have hexp : Real.exp ((α - 1) * L) * (2 * (ξ * T)) ^ (-r) *
      Real.exp (-((α - 1) * C₀) - Real.log α - 1) ≤
      Real.exp ((α - 1) * lam - t * Real.log α - (t - α * lam) ^ 2 / (α * lam)) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (α - 1) * (L - C₀) ≤ (α - 1) * lam := by gcongr
    linarith
  have hsqrt : √t ≤ √(4 * α) * √L := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  have hs4 : 0 < √(4 * α) := Real.sqrt_pos.2 (by positivity)
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  set κ₀ := Real.exp (-((α - 1) * C₀) - Real.log α - 1)
  have hκ₀ : 0 < κ₀ := Real.exp_pos _
  have hpow : ξ * T * (2 * (ξ * T)) ^ (-r) = (2 : ℝ) ^ (-r) * (ξ ^ (1 - r) *
      (Real.exp (-((α - 1) * L)) * √L)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← hTr, ← Real.mul_rpow hξ.le hT.le,
      show (1 : ℝ) - r = 1 + -r by ring, Real.rpow_add (by positivity), Real.rpow_one]
    ring
  calc 1 / 2 * (2 : ℝ) ^ (-r) * κ₀ / (Real.exp 1 * √(4 * α)) * ξ ^ (1 - r)
      = (ξ * T * (2 * (ξ * T)) ^ (-r)) / 2 * (Real.exp ((α - 1) * L) * κ₀) /
          (Real.exp 1 * (√(4 * α) * √L)) := by
        rw [hpow, Real.exp_neg]
        field_simp
    _ = ξ * T / 2 * ((Real.exp ((α - 1) * L) * (2 * (ξ * T)) ^ (-r) * κ₀) /
          (Real.exp 1 * (√(4 * α) * √L))) := by ring
    _ ≤ N * (Real.exp ((α - 1) * lam - t * Real.log α - (t - α * lam) ^ 2 / (α * lam)) /
          (Real.exp 1 * √t)) := by gcongr
    _ ≤ _ := by gcongr

theorem log_sq_div_tendsto (a₁ a₂ : ℝ) :
    Tendsto (fun L : ℝ => (a₁ * Real.log L + a₂) ^ 2 / L) atTop (𝓝 0) := by
  have h := (((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul
    (a₁ ^ 2)).add ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul
    (2 * a₁ * a₂))).add ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero).const_mul
    (a₂ ^ 2))
  simp only [mul_zero, add_zero] at h
  exact h.congr fun L => by ring

theorem chances_at {α r C₀ L lam ξ T D : ℝ} {N t : ℕ} (hα : 1 < α) (hb : 0 < b) (hlb : 0 < Real.log b)
    (hrα : r * Real.log b = Real.log α) (hr : 1 < r) (hξ : 0 < ξ)
    (hT : 0 < T) (hL3 : 3 ≤ L) (hLC : 2 * C₀ ≤ L) (hN2 : ξ * T / 2 ≤ N) (hN0 : (1 : ℝ) ≤ N)
    (hN1 : (N : ℝ) ≤ ξ * T) (ht1 : Real.log (2 * N) / Real.log b ≤ t)
    (ht2 : (t : ℝ) < Real.log (2 * N) / Real.log b + 1) (hlam : |lam - L| ≤ C₀)
    (hdev : |(t : ℝ) - α * lam| ≤ D) (hDsq : D ^ 2 ≤ α / 2 * L)
    (hTr : T ^ (1 - r) = Real.exp (-((α - 1) * L)) * √L) :
    1 / 2 * (2 : ℝ) ^ (-r) * Real.exp (-((α - 1) * C₀) - Real.log α - 1) /
      (Real.exp 1 * √(4 * α)) * ξ ^ (1 - r) ≤ N * (Real.exp (-lam) * lam ^ t / t.factorial) ∧
      1 ≤ t ∧ (t : ℝ) ≤ 2 * α * lam ∧ 1 ≤ lam ∧ ξ * T / 2 ≤ N ∧ (2 * N : ℝ) ≤ b ^ t := by
  have hα0 : 0 < α := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨hlam1, hlam2⟩ := abs_le.1 hlam
  have hlamL : L / 2 ≤ lam := by linarith
  have hlamL2 : lam ≤ 2 * L := by linarith
  have hlam0 : 0 < lam := by linarith
  have hαlam : α * L / 2 ≤ α * lam := by
    rw [mul_div_assoc]; gcongr
  have hαlam2 : α * lam ≤ α * (2 * L) := by gcongr
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hdev
  have hDlt : D < α * L / 2 := deviation_lt hα hL3 hDsq
  obtain ⟨hdev1, hdev2⟩ := abs_le.1 hdev
  have ht0 : (0 : ℝ) < t := by linarith
  have ht0' : 0 < t := by exact_mod_cast ht0
  have ht4 : (t : ℝ) ≤ 2 * α * lam := by linarith
  have hq := pmass_ge_exp hα0 hlam0 ht0'
  have hdev3 : ((t : ℝ) - α * lam) ^ 2 / (α * lam) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : ((t : ℝ) - α * lam) ^ 2 ≤ D ^ 2 := by rw [← sq_abs]; gcongr
    linarith
  have hlα : 0 < Real.log α := Real.log_pos hα
  have htα : (t : ℝ) * Real.log α ≤ r * Real.log (2 * (ξ * T)) + Real.log α := by
    have h1 : (t : ℝ) * Real.log α ≤ (Real.log (2 * N) / Real.log b + 1) * Real.log α := by gcongr
    have h2 : (Real.log (2 * N) / Real.log b + 1) * Real.log α =
        r * Real.log (2 * N) + Real.log α := by rw [← hrα]; field_simp
    have h3 : r * Real.log (2 * N) ≤ r * Real.log (2 * (ξ * T)) := by gcongr
    linarith
  refine ⟨chance_estimate hα hξ hT hL0 ht0 (by linarith) hN2 hdev3 htα (by linarith) hTr hq,
    ht0', ht4, by linarith, hN2, ?_⟩
  rw [div_le_iff₀ hlb] at ht1
  have h1 := Real.exp_le_exp.2 ht1
  rwa [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log hb] at h1

/-- The expected number of successes, with a constant independent of `ξ`. -/
theorem chances_ge (hb : 1 < b) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ ξ : ℝ, 0 < ξ → ∀ᶠ L : ℝ in atTop, ∀ lam : ℝ, |lam - L| ≤ C₀ →
      let N := ⌊ξ * divisorScale b L⌋₊
      let t := ⌈Real.log (2 * N) / Real.log b⌉₊
      c₀ * ξ ^ (1 - tailExp b) ≤ N * (Real.exp (-lam) * lam ^ t / t.factorial) ∧
        1 ≤ t ∧ (t : ℝ) ≤ 2 * alphaRoot b * lam ∧ 1 ≤ lam ∧
        ξ * divisorScale b L / 2 ≤ N ∧ (2 * N : ℝ) ≤ b ^ t := by
  have hα : 1 < alphaRoot b := hb.trans (alphaRoot_spec hb).1
  have hr := one_lt_tailExp hb
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hscale := fun L => divisorScale_rpow (L := L) hb
  have hκα : kappa b = alphaRoot b * Real.log b := rfl
  have hrα : tailExp b * Real.log b = Real.log (alphaRoot b) := by
    unfold tailExp; field_simp
  have hβ := betaExp_pos hb
  set α := alphaRoot b
  set r := tailExp b
  have hα0 : 0 < α := by linarith
  have hlα : 0 < Real.log α := Real.log_pos hα
  refine ⟨1 / 2 * (2 : ℝ) ^ (-r) * Real.exp (-((α - 1) * C₀) - Real.log α - 1) /
    (Real.exp 1 * √(4 * α)), by positivity, fun ξ hξ => ?_⟩
  set a₁ := betaExp b / Real.log b with ha₁
  set a₂ := (|Real.log ξ| + Real.log 2) / Real.log b + 1 + α * C₀ with ha₂
  have ha1 : 0 < a₁ := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha2 : 0 ≤ a₂ := by positivity
  have hD := log_sq_div_tendsto a₁ a₂
  filter_upwards [hD.eventually_le_const (show 0 < α / 2 by positivity),
    eventually_ge_atTop (max 3 (2 * C₀)),
    (divisorScale_tendsto hb).eventually_ge_atTop (2 / ξ)] with L hDL hL hTξ lam hlam
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL
  have hLC : 2 * C₀ ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  intro N t
  obtain ⟨hlam1, hlam2⟩ := abs_le.1 hlam
  have hT := divisorScale_pos (b := b) hL0
  have hlogT := log_divisorScale (b := b) hL0
  have hTr := hscale L hL0
  set T := divisorScale b L
  have hξT : 2 ≤ ξ * T := by rw [div_le_iff₀ hξ] at hTξ; linarith
  have hN1 : (N : ℝ) ≤ ξ * T := Nat.floor_le (by positivity)
  have hN2 : ξ * T / 2 ≤ N := by
    have := Nat.lt_floor_add_one (ξ * T)
    change ξ * T < (N : ℝ) + 1 at this
    linarith
  have hN0 : (1 : ℝ) ≤ N := by linarith
  have hlog0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hlog1 : Real.log ξ + Real.log T ≤ Real.log (2 * N) := by
    rw [← Real.log_mul hξ.ne' hT.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog2 : Real.log (2 * N) ≤ Real.log (2 * (ξ * T)) := Real.log_le_log (by linarith) (by linarith)
  have hlog3 : Real.log (2 * (ξ * T)) = Real.log 2 + (Real.log ξ + Real.log T) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hξ.ne' hT.ne']
  have ht1 : Real.log (2 * N) / Real.log b ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < Real.log (2 * N) / Real.log b + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdev : |(t : ℝ) - α * lam| ≤ a₁ * Real.log L + a₂ := by
    have e : Real.log T / Real.log b = α * L - a₁ * Real.log L := by
      rw [hlogT, hκα, ha₁]; field_simp
    refine threshold_deviation hlb hα0 hC₀ (Real.log_nonneg (by linarith)) hlam e ?_ ?_ ht1 ht2 ha1 hl2.le
    · rw [← add_div]; gcongr
    · rw [← add_div, ← add_div]; gcongr; linarith
  exact chances_at hα (by linarith) hlb hrα hr hξ hT hL3 hLC hN2 hN0 hN1 ht1 ht2 hlam hdev
    ((div_le_iff₀ hL0).1 hDL) hTr

end ErdosBarrierHeights
