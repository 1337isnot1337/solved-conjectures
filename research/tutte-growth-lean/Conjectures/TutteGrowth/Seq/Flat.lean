import Conjectures.TutteGrowth.Seq.Rate
import Conjectures.TutteGrowth.Seq.Facts

/-!
# The rate near `y = 1`

With `u = B(r) / A(r)` the rate at `y = 1 + w` is a function of `u` alone, and its derivative vanishes at
`u = 1`.  So the rate has a limit as `w` tends to `0`, and the difference is `o(w)`.
-/

namespace TutteGrowth

open Filter Topology Asymptotics

variable {w c x r u : ℝ} {d k : ℕ}

/-- The logarithm of the rate for `0 ≤ y ≤ 1`. -/
noncomputable def lowLog (k : ℕ) (x : ℝ) : ℝ :=
  if x < k then (k + 1) / 2 * Real.log k - (k - 1) / 2 * Real.log ((k ^ 2 - x) / k)
  else (k + 1) / 2 * Real.log x - (k - 1) / 2 * Real.log (x - 1)

/-- The numerator of `w` as a function of `u`. -/
def gU (k : ℕ) (x u : ℝ) : ℝ := geo k u - 1 - (x - 1) * u ^ k

/-- The function `H` with `J = w ^ 2 * S * H`. -/
noncomputable def hU (k : ℕ) (x u : ℝ) : ℝ :=
  (geo k u + u ^ k) * gU k x u / geo k u + (x - 1) * u ^ (k + 1)

/-- The logarithm of the rate as a function of `u`. -/
noncomputable def lam (k : ℕ) (x u : ℝ) : ℝ :=
  (k + 1) / 2 * Real.log (geo k u) - (k - 1) / 2 * Real.log (hU k x u)

theorem geo_mul (k : ℕ) (u : ℝ) : (1 - u) * geo k u = 1 - u ^ k := by
  rw [mul_comm]; exact geom_sum_mul_neg u k

theorem geo_one (k : ℕ) : geo k 1 = k := by simp [geo]

theorem hasDerivAt_geo (k : ℕ) : HasDerivAt (geo k) ((k : ℝ) * (k - 1) / 2) 1 := by
  have h : HasDerivAt (fun u : ℝ => ∑ i ∈ Finset.range k, u ^ i)
      (∑ i ∈ Finset.range k, (i : ℝ) * 1 ^ (i - 1)) 1 :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_pow i 1
  refine h.congr_deriv ?_
  simp only [one_pow, mul_one]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (HasDerivAt.fun_sum fun i _ => hasDerivAt_pow i 1)]
    push_cast; ring

theorem hU_one (hk : 1 ≤ k) : hU k x 1 = (k ^ 2 - x) / k := by
  have : (k : ℝ) ≠ 0 := by positivity
  rw [hU, gU, geo_one]
  simp only [one_pow, mul_one]
  field_simp
  ring

theorem hasDerivAt_lam (hk : 1 ≤ k) (hx : x < k) : HasDerivAt (lam k x) 0 1 := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg := hasDerivAt_geo k
  have hp : ∀ m : ℕ, HasDerivAt (fun u : ℝ => u ^ m) m 1 := fun m => by
    simpa using hasDerivAt_pow m (1 : ℝ)
  have hG : HasDerivAt (gU k x) ((k : ℝ) * (k - 1) / 2 - (x - 1) * k) 1 :=
    (hg.sub_const 1).sub ((hp k).const_mul (x - 1))
  have hH : HasDerivAt (hU k x) ((k + 1) / 2 * ((k ^ 2 - x) / k)) 1 := by
    have h := (((hg.add (hp k)).mul hG).div hg (by rw [geo_one]; exact hk0.ne')).add
      ((hp (k + 1)).const_mul (x - 1))
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, geo_one, gU, one_pow, mul_one]
    field_simp
    push_cast
    ring
  have h1 : hU k x 1 = (k ^ 2 - x) / k := hU_one hk
  have hpos : 0 < ((k : ℝ) ^ 2 - x) / k := div_pos (by nlinarith) hk0
  have h := ((hg.log (by rw [geo_one]; exact hk0.ne')).const_mul (((k : ℝ) + 1) / 2)).sub
    ((hH.log (by rw [h1]; exact hpos.ne')).const_mul (((k : ℝ) - 1) / 2))
  refine h.congr_deriv ?_
  have h2 : (k : ℝ) ^ 2 - x ≠ 0 := by nlinarith
  rw [h1, geo_one]
  field_simp
  ring

theorem lam_one (hk : 1 ≤ k) (hx : x < k) : lam k x 1 = lowLog k x := by
  rw [lam, geo_one, hU_one hk, lowLog, ite_eq_left hx]

/-- The facts about a root in terms of `u`. -/
theorem IsRoot.param (h : IsRoot w ((x - 1) * w - 1) k r) (hw : 0 < w) (hx : 0 < x)
    (hu : ff w ((x - 1) * w - 1) r ≠ 1) :
    let u := ff w ((x - 1) * w - 1) r
    0 < u ∧ u < 1 ∧ (1 - u) * geo k u = w * gU k x u ∧
      fA w ((x - 1) * w - 1) r = w * geo k u := by
  have hc : -1 - w < (x - 1) * w - 1 := by nlinarith [mul_pos hx hw]
  have hA := fA_pos hw hc h.pos.le h.le_one
  have h₀ := ff_pos hw hc h.pos.le h.le_one
  have h₁ := ff_le_one hw hc h.pos.le h.le_one
  have hr := h.eq
  have hB : ff w ((x - 1) * w - 1) r * fA w ((x - 1) * w - 1) r = fB w ((x - 1) * w - 1) r := by
    rw [ff]; field_simp
  intro u
  have hu1 : u < 1 := lt_of_le_of_ne h₁ hu
  have hg := geo_mul k u
  have hAeq : fA w ((x - 1) * w - 1) r = w * geo k u := by
    have h₂ : (1 - u) * fA w ((x - 1) * w - 1) r = (1 - u) * (w * geo k u) := by
      calc _ = fA w ((x - 1) * w - 1) r - u * fA w ((x - 1) * w - 1) r := by ring
        _ = fA w ((x - 1) * w - 1) r - fB w ((x - 1) * w - 1) r := by rw [hB]
        _ = w * (1 - r) := by simp only [fA, fB]; ring
        _ = w * (1 - u ^ k) := by rw [hr]
        _ = _ := by rw [← hg]; ring
    exact mul_left_cancel₀ (by linarith : 1 - u ≠ 0) h₂
  refine ⟨h₀, hu1, ?_, hAeq⟩
  have h₃ : fA w ((x - 1) * w - 1) r = 1 + w + ((x - 1) * w - 1) * u ^ k := by rw [hr, fA]
  rw [hg, gU]
  linarith [h₃.symm.trans hAeq]

theorem IsRoot.log_rate (h : IsRoot w c k r) (hw : 0 < w) (hc : -1 - w < c) (hJ : 0 < fJ w c r) :
    Real.log (rate (k + 1) w c r) =
      k * Real.log (fA w c r) - (k - 1) / 2 * Real.log (fJ w c r) - Real.log w := by
  rw [← h.exp_phi hw hc hJ, Real.log_exp, phi]

theorem IsRoot.log_rate_lam (h : IsRoot w ((x - 1) * w - 1) k r) (hw : 0 < w) (hx : 0 < x)
    (hq : (x - 1) * w ≤ 2) (hk : 2 ≤ k) (hu : ff w ((x - 1) * w - 1) r ≠ 1) :
    Real.log (rate (k + 1) w ((x - 1) * w - 1) r) = lam k x (ff w ((x - 1) * w - 1) r) := by
  have hc : -1 - w < (x - 1) * w - 1 := by nlinarith [mul_pos hx hw]
  have hJ := h.fJ_pos hw hc (by linarith) hk
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.param hw hx hu
  have hA := fA_pos hw hc h.pos.le h.le_one
  have hB : ff w ((x - 1) * w - 1) r * fA w ((x - 1) * w - 1) r = fB w ((x - 1) * w - 1) r := by
    rw [ff]; field_simp
  rw [h.log_rate hw hc hJ]
  set u := ff w ((x - 1) * w - 1) r with hudef
  have hS : 0 < geo k u := by
    rw [h₃] at hA; exact pos_of_mul_pos_right hA hw.le
  have hJ' : fJ w ((x - 1) * w - 1) r = w ^ 2 * geo k u * hU k x u := by
    have e₁ : fJ w ((x - 1) * w - 1) r =
        fA w ((x - 1) * w - 1) r * (1 + ((x - 1) * w - 1) * (u ^ k * u)) := by
      rw [h.eq, fJ, ← hB]; ring
    have e₂ : 1 - u ^ k * u = w * ((geo k u + u ^ k) * gU k x u / geo k u) := by
      have : 1 - u ^ k * u = (1 - u) * geo k u * (geo k u + u ^ k) / geo k u := by
        have hg := geo_mul k u
        field_simp
        linear_combination (-1 : ℝ) * hg
      rw [this, h₂]; ring
    have e₃ : 1 + ((x - 1) * w - 1) * (u ^ k * u) = w * hU k x u := by
      rw [hU, pow_succ]; linear_combination e₂
    rw [e₁, e₃, h₃]; ring
  have hH : 0 < hU k x u := by
    rw [hJ'] at hJ; exact pos_of_mul_pos_right hJ (by positivity)
  rw [h₃, hJ', lam, Real.log_mul hw.ne' hS.ne', Real.log_mul (by positivity) hH.ne',
    Real.log_mul (by positivity) hS.ne', Real.log_pow]
  push_cast
  ring

theorem geo_le_card (h0 : 0 ≤ u) (h1 : u ≤ 1) (k : ℕ) : geo k u ≤ k := by
  have := geo_mono h0 h1 k
  rwa [geo_one] at this

/-- **The rate is flat at `y = 1`.** -/
theorem flat (hx : 0 < x) (hk : 2 ≤ k) {R : ℝ → ℝ}
    (hR : ∀ w, 0 < w → IsRoot w ((x - 1) * w - 1) k (R w)) :
    Tendsto (fun w => (Real.log (rate (k + 1) w ((x - 1) * w - 1) (R w)) - lowLog k x) / w)
      (𝓝[>] 0) (𝓝 0) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : ∀ᶠ w in 𝓝[>] (0 : ℝ), (x - 1) * w ≤ 2 := by
    have : Tendsto (fun w : ℝ => (x - 1) * w) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_const_mul (x - 1)).tendsto (0 : ℝ)
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (this.eventually (gt_mem_nhds two_pos)).mono fun _ h => h.le
  have hw₀ : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w := self_mem_nhdsWithin
  by_cases hxk : x < k
  · -- a nontrivial root
    let U : ℝ → ℝ := fun w => ff w ((x - 1) * w - 1) (R w)
    have hU : ∀ᶠ w in 𝓝[>] (0 : ℝ), U w ≠ 1 ∧ (x - 1) * w ≤ 2 := by
      filter_upwards [hq, hw₀] with w hq hw
      refine ⟨fun hu => ?_, hq⟩
      have h := hR w hw
      have hc : -1 - w < (x - 1) * w - 1 := by nlinarith [mul_pos hx hw]
      have hr : R w = 1 := by
        have := h.eq
        simp only [U] at hu
        rw [hu, one_pow] at this
        exact this.symm
      have hQ := h.fQ_nonneg hw hc (by linarith) (by omega)
      rw [hr] at hQ
      have : fQ w ((x - 1) * w - 1) k 1 = x * w ^ 2 * (x - k) := by simp only [fQ, fA, fB]; ring
      rw [this] at hQ
      exact absurd hQ (not_le.2 (mul_neg_of_pos_of_neg (by positivity) (by linarith)))
    have hbound : ∀ᶠ w in 𝓝[>] (0 : ℝ), ‖U w - 1‖ ≤ k * ‖w‖ := by
      filter_upwards [hU, hw₀] with w hU hw
      obtain ⟨h₀, h₁, h₂, -⟩ := (hR w hw).param hw hx hU.1
      change 0 < U w at h₀
      change U w < 1 at h₁
      change (1 - U w) * geo k (U w) = w * gU k x (U w) at h₂
      have h₃ := one_le_geo h₀.le (show 1 ≤ k by omega)
      have h₄ := geo_le_card h₀.le h₁.le k
      have h₅ : gU k x (U w) ≤ k := by
        have := pow_le_one₀ (n := k) h₀.le h₁.le
        have := mul_nonneg hx.le (pow_nonneg h₀.le k)
        rw [gU]; linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw, abs_of_neg (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h₅ hw.le]
    have hO : (fun w => U w - 1) =O[𝓝[>] 0] fun w : ℝ => w := IsBigO.of_bound _ hbound
    have hid : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hU1 : Tendsto U (𝓝[>] 0) (𝓝 1) := by
      have := hO.trans_tendsto hid
      simpa using this.add_const 1
    have hlo := (hasDerivAt_iff_isLittleO.1 (hasDerivAt_lam (by omega : 1 ≤ k) hxk)).comp_tendsto hU1
    have hlo' := hlo.trans_isBigO hO
    refine ((isLittleO_iff_tendsto' (hw₀.mono fun w hw h => absurd h hw.ne')).1 hlo').congr' ?_
    filter_upwards [hU, hw₀] with w hU hw
    simp only [Function.comp_apply, smul_zero, sub_zero]
    rw [(hR w hw).log_rate_lam hw hx hU.2 hk hU.1, lam_one (by omega) hxk]
  · -- the root is one
    push Not at hxk
    have hw₁ : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ), w < 1 / (k : ℝ) :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hq, hw₀, hw₁] with w hq hw hw₁
    have h := hR w hw
    have hc : -1 - w < (x - 1) * w - 1 := by nlinarith [mul_pos hx hw]
    have hu : ff w ((x - 1) * w - 1) (R w) = 1 := by
      by_contra hu
      obtain ⟨h₀, h₁, h₂, -⟩ := h.param hw hx hu
      set u := ff w ((x - 1) * w - 1) (R w)
      have h₃ := one_le_geo h₀.le (show 1 ≤ k by omega)
      have h₄ := geo_le_card h₀.le h₁.le k
      have h₅ := geo_mul k u
      have h₆ : gU k x u ≤ k * ((1 - u) * geo k u) := by
        have := pow_pos h₀ k
        rw [h₅, gU]
        nlinarith
      have h₇ : 0 < (1 - u) * geo k u := mul_pos (by linarith) (by linarith)
      rw [lt_div_iff₀ hk0] at hw₁
      have h₈ := mul_le_mul_of_nonneg_left h₆ hw.le
      nlinarith
    have hr : R w = 1 := by
      have := h.eq
      rw [hu, one_pow] at this
      exact this.symm
    have hJ := h.fJ_pos hw hc (by linarith) hk
    have hx1 : 0 < x - 1 := by linarith
    rw [h.log_rate hw hc hJ, hr, lowLog, ite_eq_right (not_lt.2 hxk)]
    have e₁ : fA w ((x - 1) * w - 1) 1 = x * w := by rw [fA]; ring
    have e₂ : fJ w ((x - 1) * w - 1) 1 = x * (x - 1) * w ^ 2 := by simp only [fJ, fA, fB]; ring
    rw [e₁, e₂, Real.log_mul hx.ne' hw.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul hx.ne' hx1.ne', Real.log_pow]
    symm
    rw [div_eq_zero_iff]
    left
    push_cast
    ring

end TutteGrowth
