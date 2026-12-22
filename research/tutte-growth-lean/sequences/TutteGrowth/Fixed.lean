import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# The fixed-point equation

For `ff t = (1 + (w + c) t) / (1 + w + c t)`, the solutions of `t = z * ff t ^ k` are the points where
`zf t = t / ff t ^ k` equals `z`.  If `zf t < 1` for some `t` in `(0, 1)`, then `zf` is smaller than
`zf t` before `t` and larger after `t`.  So `t` is the only solution for `z = zf t`.
-/

namespace TutteGrowth

open Filter Topology Set

variable {w c s t x y : ℝ} {k : ℕ}

/-- The denominator `1 + w + c t`. -/
def fA (w c t : ℝ) : ℝ := 1 + w + c * t

/-- The numerator `1 + (w + c) t`. -/
def fB (w c t : ℝ) : ℝ := 1 + (w + c) * t

/-- The factor that one child contributes to the ratio at its parent. -/
noncomputable def ff (w c t : ℝ) : ℝ := fB w c t / fA w c t

/-- The root weight for which `t` solves the fixed-point equation. -/
noncomputable def zf (w c : ℝ) (k : ℕ) (t : ℝ) : ℝ := t / ff w c t ^ k

theorem fA_pos (hw : 0 < w) (hc : -1 - w < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < fA w c t := by
  rw [fA]
  rcases le_total 0 c with h | h <;> nlinarith

theorem fB_pos (hc : -1 - w < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < fB w c t := by
  rw [fB]
  rcases le_total 0 (w + c) with h | h <;> nlinarith

theorem ff_pos (hw : 0 < w) (hc : -1 - w < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < ff w c t :=
  div_pos (fB_pos hc h0 h1) (fA_pos hw hc h0 h1)

/-- `ff` is increasing where the denominator is positive. -/
theorem ff_mono (hw : 0 < w) (hc : -1 - w < c) (hs : 0 < fA w c s) (ht : 0 < fA w c t)
    (hst : s ≤ t) : ff w c s ≤ ff w c t := by
  rw [ff, ff, div_le_div_iff₀ hs ht, fA, fB, fA, fB]
  have h₁ : 0 < w * (1 + w + c) := by have : 0 < 1 + w + c := by linarith
                                      positivity
  nlinarith [mul_nonneg h₁.le (sub_nonneg.2 hst)]

@[simp] theorem ff_one (hc : -1 - w < c) : ff w c 1 = 1 := by
  rw [ff, fA, fB, div_eq_one_iff_eq] <;> [ring; exact ne_of_gt (by linarith)]

theorem ff_le_one (hw : 0 < w) (hc : -1 - w < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ff w c t ≤ 1 :=
  (ff_mono hw hc (fA_pos hw hc h0 h1) (fA_pos hw hc zero_le_one le_rfl) h1).trans_eq (ff_one hc)

@[simp] theorem zf_one (hc : -1 - w < c) : zf w c k 1 = 1 := by rw [zf, ff_one hc]; simp

@[simp] theorem zf_zero : zf w c k 0 = 0 := by simp [zf]

theorem zf_mul (hw : 0 < w) (hc : -1 - w < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    zf w c k t * ff w c t ^ k = t :=
  div_mul_cancel₀ _ (pow_ne_zero _ (ff_pos hw hc h0 h1).ne')

/-- The numerator of the derivative of `zf`. -/
def fQ (w c : ℝ) (k : ℕ) (t : ℝ) : ℝ := fA w c t * fB w c t - k * (w * (1 + w + c)) * t

theorem hasDerivAt_fA : HasDerivAt (fA w c) c t := by
  have : HasDerivAt (fun t => 1 + w + c * t) (c * 1) t :=
    ((hasDerivAt_id' t).const_mul c).const_add (1 + w)
  rwa [mul_one] at this

theorem hasDerivAt_fB : HasDerivAt (fB w c) (w + c) t := by
  have : HasDerivAt (fun t => 1 + (w + c) * t) ((w + c) * 1) t :=
    ((hasDerivAt_id' t).const_mul (w + c)).const_add 1
  rwa [mul_one] at this

theorem hasDerivAt_zf (hw : 0 < w) (hc : -1 - w < c) (hk : 1 ≤ k) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    HasDerivAt (zf w c k) (fQ w c k t * fA w c t ^ (k - 1) / fB w c t ^ (k + 1)) t := by
  have hA := fA_pos hw hc h0 h1
  have hB := fB_pos hc h0 h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := ((hasDerivAt_id t).mul ((hasDerivAt_fA (w := w) (c := c)).pow (k + 1))).div
    ((hasDerivAt_fB (w := w) (c := c)).pow (k + 1)) (pow_ne_zero _ hB.ne')
  have he : zf w c (k + 1) = (id * fA w c ^ (k + 1)) / fB w c ^ (k + 1) := by
    funext x
    simp only [zf, ff, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, id, div_pow, div_div_eq_mul_div]
  rw [he]
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, id, Nat.add_sub_cancel, one_mul]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have key : fA w c t * fB w c t + (k + 1) * t * (c * fB w c t - (w + c) * fA w c t) =
      fQ w c (k + 1) t := by
    rw [fQ, fA, fB]; push_cast; ring
  rw [← key]
  push_cast
  ring

/-- `fQ` changes sign at most once in `(0, 1)`. -/
theorem fQ_sign (hw : 0 < w) (hc : -1 - w < c) (hc1 : c ≤ 1) (h0 : 0 < s) (hst : s < t) (h1 : t < 1)
    (hs : fQ w c k s ≤ 0) : fQ w c k t < 0 := by
  have ht : 0 < t := h0.trans hst
  have hg : c * (w + c) ≤ 1 + w := by
    rcases le_total 0 c with h | h
    · nlinarith
    · rcases le_total 0 (w + c) with h' | h'
      · nlinarith
      · nlinarith
  have h₁ : t * fQ w c k s - s * fQ w c k t = (t - s) * ((1 + w) - c * (w + c) * (s * t)) := by
    simp only [fQ, fA, fB]; ring
  have h₂ : 0 < s * t := mul_pos h0 ht
  have h₃ : s * t < 1 := by nlinarith
  have h₄ : 0 < (1 + w) - c * (w + c) * (s * t) := by nlinarith
  have h₅ : 0 < (t - s) * ((1 + w) - c * (w + c) * (s * t)) := mul_pos (by linarith) h₄
  have h₆ : t * fQ w c k s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hs
  by_contra h
  push Not at h
  nlinarith [mul_nonneg h0.le h]

theorem continuousOn_zf (hw : 0 < w) (hc : -1 - w < c) (hk : 1 ≤ k) :
    ContinuousOn (zf w c k) (Icc 0 1) := fun _ ht =>
  (hasDerivAt_zf hw hc hk ht.1 ht.2).continuousAt.continuousWithinAt

theorem exists_fQ (hw : 0 < w) (hc : -1 - w < c) (hk : 1 ≤ k) (h0 : 0 ≤ s) (hst : s < t)
    (h1 : t ≤ 1) : ∃ u ∈ Ioo s t, ∃ C : ℝ, 0 < C ∧ zf w c k t - zf w c k s = fQ w c k u * C := by
  obtain ⟨u, hu, h⟩ := exists_hasDerivAt_eq_slope (zf w c k)
    (fun t => fQ w c k t * fA w c t ^ (k - 1) / fB w c t ^ (k + 1)) hst
    ((continuousOn_zf hw hc hk).mono (Icc_subset_Icc h0 h1))
    fun x hx => hasDerivAt_zf hw hc hk (h0.trans hx.1.le) (hx.2.le.trans h1)
  have hA := fA_pos hw hc (h0.trans hu.1.le) (hu.2.le.trans h1)
  have hB := fB_pos (w := w) hc (h0.trans hu.1.le) (hu.2.le.trans h1)
  refine ⟨u, hu, fA w c u ^ (k - 1) / fB w c u ^ (k + 1) * (t - s),
    mul_pos (by positivity) (sub_pos.2 hst), ?_⟩
  have h2 : t - s ≠ 0 := (sub_pos.2 hst).ne'
  rw [eq_div_iff h2] at h
  rw [← h]
  ring

theorem zf_lt_of_lt (hw : 0 < w) (hc : -1 - w < c) (hc1 : c ≤ 1) (hk : 1 ≤ k) (h0 : 0 ≤ s)
    (hst : s < t) (h1 : t < 1) (hz : zf w c k t < 1) : zf w c k s < zf w c k t := by
  by_contra h
  push Not at h
  obtain ⟨u, hu, C, hC, he⟩ := exists_fQ hw hc hk h0 hst h1.le
  obtain ⟨u', hu', C', hC', he'⟩ := exists_fQ hw hc hk (h0.trans hst.le) h1 le_rfl
  rw [zf_one hc] at he'
  have h₁ : fQ w c k u ≤ 0 := by
    by_contra h'
    push Not at h'
    nlinarith [mul_pos h' hC]
  have h₂ := fQ_sign hw hc hc1 (h0.trans_lt hu.1) (hu.2.trans hu'.1) hu'.2 h₁
  nlinarith [mul_pos_of_neg_of_neg h₂ (neg_neg_of_pos hC')]

theorem lt_zf_of_lt (hw : 0 < w) (hc : -1 - w < c) (hc1 : c ≤ 1) (hk : 1 ≤ k) (h0 : 0 ≤ t)
    (hst : t < s) (h1 : s ≤ 1) (hz : zf w c k t < 1) : zf w c k t < zf w c k s := by
  rcases h1.eq_or_lt with rfl | h1
  · rwa [zf_one hc]
  by_contra h
  push Not at h
  obtain ⟨u, hu, C, hC, he⟩ := exists_fQ hw hc hk h0 hst h1.le
  obtain ⟨u', hu', C', hC', he'⟩ := exists_fQ hw hc hk (h0.trans hst.le) h1 le_rfl
  rw [zf_one hc] at he'
  have h₁ : fQ w c k u ≤ 0 := by
    by_contra h'
    push Not at h'
    nlinarith [mul_pos h' hC]
  have h₂ := fQ_sign hw hc hc1 (h0.trans_lt hu.1) (hu.2.trans hu'.1) hu'.2 h₁
  nlinarith [mul_pos_of_neg_of_neg h₂ (neg_neg_of_pos hC')]

/-! ### One step of the recursion -/

theorem continuousAt_ff (hw : 0 < w) (hc : -1 - w < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ContinuousAt (ff w c) t :=
  hasDerivAt_fB.continuousAt.div hasDerivAt_fA.continuousAt (fA_pos hw hc h0 h1).ne'

theorem eventually_pos (hw : 0 < w) (hc : -1 - w < c) : ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ y, -δ ≤ y → y ≤ 1 + δ → μ ≤ fA w c y ∧ μ ≤ fB w c y := by
  refine ⟨min 1 (1 + w + c) / 2, half_pos (lt_min one_pos (by linarith)), ?_⟩
  set m := min 1 (1 + w + c) with hm
  have hm0 : 0 < m := lt_min one_pos (by linarith)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m ≤ 1 + w + c := min_le_right _ _
  have hK : 0 < w + |c| + 1 := by positivity
  have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < m / (2 * (w + |c| + 1)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [this, self_mem_nhdsWithin] with δ hδ hδ0 y hy hy'
  have hδ0' : 0 < δ := hδ0
  rw [lt_div_iff₀ (by positivity)] at hδ
  have h₁ : |c| * δ ≤ m / 2 := by nlinarith [abs_nonneg c]
  have h₂ : |w + c| * δ ≤ m / 2 := by
    have : |w + c| ≤ w + |c| := (abs_add_le _ _).trans_eq (by rw [abs_of_pos hw])
    nlinarith [abs_nonneg c]
  have key : ∀ e : ℝ, ∀ b, |e| * δ ≤ m / 2 → m ≤ b → m ≤ b + e → m / 2 ≤ b + e * y := by
    intro e b h h₀ h₁
    rcases abs_cases e with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rw [h₃] at h
    · nlinarith
    · nlinarith
  exact ⟨key c (1 + w) h₁ (by linarith) (by linarith),
    key (w + c) 1 h₂ (by linarith) (by linarith)⟩

theorem step_upper (hw : 0 < w) (hc : -1 - w < c) {X K ε : ℝ} (hX : 0 ≤ X) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y e, x ≤ X + δ → -δ ≤ y → y ≤ t + δ →
      |e| ≤ δ → x * ff w c y + K * e / fA w c y ≤ X * ff w c t + ε := by
  obtain ⟨μ, hμ, hev⟩ := eventually_pos hw hc
  have hcont : Tendsto (fun δ : ℝ => (X + δ) * ff w c (t + δ) + |K| * δ / μ) (𝓝[>] 0)
      (𝓝 (X * ff w c t)) := by
    have h₁ : ContinuousAt (fun δ : ℝ => (X + δ) * ff w c (t + δ) + |K| * δ / μ) 0 := by
      refine ((continuousAt_const.add continuousAt_id).mul ?_).add
        ((continuousAt_const.mul continuousAt_id).div_const _)
      refine ContinuousAt.comp (g := ff w c) ?_ (continuousAt_const.add continuousAt_id)
      simpa using continuousAt_ff hw hc h0 h1
    have h₂ := h₁.tendsto
    simp only [add_zero, mul_zero, zero_div] at h₂
    exact h₂.mono_left nhdsWithin_le_nhds
  filter_upwards [hev, hcont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
    self_mem_nhdsWithin] with δ h₁ h₂ h₃ x y e hx hy hy' he
  have h₃' : 0 < δ := h₃
  obtain ⟨hA, hB⟩ := h₁ y hy (by linarith)
  obtain ⟨hA', -⟩ := h₁ (t + δ) (by linarith) (by linarith)
  have hA0 := hμ.trans_le hA
  have hf : 0 ≤ ff w c y := div_nonneg (hμ.trans_le hB).le hA0.le
  have h₄ : x * ff w c y ≤ (X + δ) * ff w c (t + δ) :=
    (mul_le_mul_of_nonneg_right hx hf).trans
      (mul_le_mul_of_nonneg_left (ff_mono hw hc hA0 (hμ.trans_le hA') hy') (by linarith))
  have h₅ : K * e / fA w c y ≤ |K| * δ / μ := by
    refine (le_abs_self _).trans ?_
    rw [abs_div, abs_mul, abs_of_pos hA0]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hμ hA
  linarith

theorem step_lower (hw : 0 < w) (hc : -1 - w < c) {X K ε : ℝ} (hX : 0 < X) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y e, X - δ ≤ x → t - δ ≤ y → y ≤ 1 + δ →
      |e| ≤ δ → X * ff w c t - ε ≤ x * ff w c y + K * e / fA w c y := by
  obtain ⟨μ, hμ, hev⟩ := eventually_pos hw hc
  have hcont : Tendsto (fun δ : ℝ => (X - δ) * ff w c (t - δ) - |K| * δ / μ) (𝓝[>] 0)
      (𝓝 (X * ff w c t)) := by
    have h₁ : ContinuousAt (fun δ : ℝ => (X - δ) * ff w c (t - δ) - |K| * δ / μ) 0 := by
      refine ((continuousAt_const.sub continuousAt_id).mul ?_).sub
        ((continuousAt_const.mul continuousAt_id).div_const _)
      refine ContinuousAt.comp (g := ff w c) ?_ (continuousAt_const.sub continuousAt_id)
      simpa using continuousAt_ff hw hc h0 h1
    have h₂ := h₁.tendsto
    simp only [sub_zero, mul_zero, zero_div] at h₂
    exact h₂.mono_left nhdsWithin_le_nhds
  filter_upwards [hev, hcont.eventually (lt_mem_nhds (sub_lt_self _ hε)),
    nhdsWithin_le_nhds (gt_mem_nhds hX), self_mem_nhdsWithin] with δ h₁ h₂ hδX h₃ x y e hx hy hy' he
  have h₃' : 0 < δ := h₃
  obtain ⟨hA, hB⟩ := h₁ y (by linarith) hy'
  obtain ⟨hA', hB'⟩ := h₁ (t - δ) (by linarith) (by linarith)
  have hA0 := hμ.trans_le hA
  have hf : 0 ≤ ff w c y := div_nonneg (hμ.trans_le hB).le hA0.le
  have h₄ : (X - δ) * ff w c (t - δ) ≤ x * ff w c y :=
    (mul_le_mul_of_nonneg_left (ff_mono hw hc (hμ.trans_le hA') hA0 hy) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hx hf)
  have h₅ : -(|K| * δ / μ) ≤ K * e / fA w c y := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_div, abs_mul, abs_of_pos hA0]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hμ hA
  linarith

end TutteGrowth
