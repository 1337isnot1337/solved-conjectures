import Conjectures.TutteGrowth.TreeMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A single crossing for the tree response

At a positive fixed point the function log t − k log f(t) is log z. Its derivative
has the sign of a quadratic Q. For 0 < x < y ≤ 1, the difference y Q(x) − x Q(y)
is strictly positive, so the derivative cannot rise from zero to a positive value.
Rolle's theorem then precludes two fixed points below any upper barrier.
-/

namespace TutteGrowth

variable {w c x y z b : ℝ} {k : ℕ}

theorem rootMap_pos (hw : 0 < w) (hc : -1 - w < c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < rootMap w c x :=
  lt_of_lt_of_le (by positivity) (rootMap_interval hw hc hx).1

theorem rootMap_deriv (hx : rootDen w c x ≠ 0) :
    HasDerivAt (rootMap w c) (w * (1 + w + c) / rootDen w c x ^ 2) x := by
  have hn := ((hasDerivAt_id' x).const_mul (c + w)).const_add 1
  have hd := ((hasDerivAt_id' x).const_mul c).const_add (1 + w)
  convert hn.div hd hx using 1
  · rfl
  unfold rootDen
  ring

theorem response_continuous (hw : 0 < w) (hc : -1 - w < c) (z : ℝ) (k : ℕ) :
    ContinuousOn (response w c z k) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have hf := (rootMap_deriv (rootDen_pos hw hc ht).ne').continuousAt
  exact (continuousAt_const.mul (hf.pow k)).continuousWithinAt

private noncomputable def level (w c : ℝ) (k : ℕ) (x : ℝ) :=
  Real.log x - (k : ℝ) * Real.log (rootMap w c x)

private noncomputable def q (w c : ℝ) (k : ℕ) (x : ℝ) :=
  rootDen w c x * (1 + (c + w) * x) - (k : ℝ) * w * (1 + w + c) * x

private noncomputable def rate (w c : ℝ) (k : ℕ) (x : ℝ) :=
  q w c k x / (x * rootDen w c x * (1 + (c + w) * x))

private theorem num_pos (hw : 0 < w) (hc : -1 - w < c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + (c + w) * x := by
  have h := rootMap_pos hw hc hx
  unfold rootMap at h
  exact (div_pos_iff_of_pos_right (rootDen_pos hw hc hx)).mp h

private theorem level_deriv (hw : 0 < w) (hc : -1 - w < c) (k : ℕ)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (level w c k) (rate w c k x) x := by
  have hi : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have h := (hasDerivAt_id' x).log hx.1.ne'
  have hd := rootDen_pos hw hc hi
  have hn := num_pos hw hc hi
  have hg := (rootMap_deriv hd.ne').log (rootMap_pos hw hc hi).ne'
  convert h.sub (hg.const_mul (k : ℝ)) using 1
  · rfl
  have ht := hx.1
  unfold rate q rootMap
  field_simp

private theorem rate_positive (hw : 0 < w) (hc : -1 - w < c)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 < rate w c k x ↔ 0 < q w c k x := by
  have hi : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  exact div_pos_iff_of_pos_right
    (mul_pos (mul_pos hx.1 (rootDen_pos hw hc hi)) (num_pos hw hc hi))

private theorem rate_before (hw : 0 < w) (hc : -1 - w < c) (hc₁ : c ≤ 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) (h : 0 < rate w c k y) :
    0 < rate w c k x := by
  have hy₀ := hx.trans hxy
  have hp := (rate_positive hw hc ⟨hy₀, hy⟩).mp h
  have hxy₁ : x * y < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hx.le hy) (hxy.trans_le hy)
  have hk : 0 < 1 + w - c * (c + w) * x * y := by
    rw [show 1 + w - c * (c + w) * x * y =
      (1 + w) * (1 - x * y) + (1 - c) * (1 + w + c) * (x * y) by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sub_pos.mpr hxy₁))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc₁) (by linarith)) (mul_pos hx hy₀).le)
  have hid : y * q w c k x - x * q w c k y =
      (y - x) * (1 + w - c * (c + w) * x * y) := by
    unfold q rootDen
    ring
  apply (rate_positive hw hc ⟨hx, hxy.le.trans hy⟩).mpr
  have hpos : 0 < y * q w c k x :=
    lt_trans (mul_pos hx hp) (sub_pos.mp (hid.symm ▸ mul_pos (sub_pos.mpr hxy) hk))
  exact pos_of_mul_pos_right hpos hy₀.le

private theorem level_fixed (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (h : response w c z k x = x) :
    level w c k x = Real.log z := by
  have hf := rootMap_pos hw hc hx
  have he := congrArg Real.log h
  unfold response at he
  rw [Real.log_mul hz.ne' (pow_pos hf k).ne', Real.log_pow] at he
  exact sub_eq_of_eq_add he.symm

private theorem level_barrier (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : response w c z k b < b) :
    Real.log z < level w c k b := by
  have ht := Real.log_lt_log (response_range hw hc hz k hb).1 h
  unfold response at ht
  rw [Real.log_mul hz.ne' (pow_pos (rootMap_pos hw hc hb) k).ne', Real.log_pow] at ht
  exact lt_sub_iff_add_lt.mpr ht

private theorem exists_rate_pos (hw : 0 < w) (hc : -1 - w < c)
    (hx : 0 < x) (hxb : x < b) (hb : b ≤ 1) (h : level w c k x < level w c k b) :
    ∃ t ∈ Set.Ioo x b, 0 < rate w c k t := by
  have hd : ∀ t ∈ Set.Icc x b, HasDerivAt (level w c k) (rate w c k t) t :=
    fun _ ht => level_deriv hw hc k ⟨hx.trans_le ht.1, ht.2.trans hb⟩
  obtain ⟨t, ht, hr⟩ := exists_hasDerivAt_eq_slope _ _ hxb
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  exact ⟨t, ht, hr.symm ▸ div_pos (sub_pos.mpr h) (sub_pos.mpr hxb)⟩

private theorem no_second_fixed (hw : 0 < w) (hc : -1 - w < c) (hc₁ : c ≤ 1)
    (hz : 0 < z) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hu : response w c z k b < b)
    (hx : x ∈ Set.Icc (0 : ℝ) b) (hy : y ∈ Set.Icc (0 : ℝ) b)
    (h₁ : response w c z k x = x) (h₂ : response w c z k y = y) (hxy : x < y) : False := by
  have ix : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hb.2⟩
  have iy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hb.2⟩
  have hxp : 0 < x := h₁ ▸ (response_range hw hc hz k ix).1
  have hyb : y < b := lt_of_le_of_ne hy.2 (by rintro rfl; exact hu.ne h₂)
  have hl := level_fixed hw hc hz iy h₂
  obtain ⟨t, ht, hr⟩ := exists_rate_pos hw hc (hxp.trans hxy) hyb hb.2
    (hl.trans_lt (level_barrier hw hc hz hb hu))
  have hd : ∀ u ∈ Set.Icc x y, HasDerivAt (level w c k) (rate w c k u) u :=
    fun _ h => level_deriv hw hc k ⟨hxp.trans_le h.1, h.2.trans iy.2⟩
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_zero hxy
    (fun u h => (hd u h).continuousAt.continuousWithinAt) ((level_fixed hw hc hz ix h₁).trans hl.symm)
    (fun u h => hd u (Set.Ioo_subset_Icc_self h))
  exact (rate_before hw hc hc₁ (hxp.trans hs.1) (hs.2.trans ht.1) (ht.2.le.trans hb.2) hr).ne' he

/-- A strict upper barrier excludes multiple fixed points to its left. -/
theorem fixed_unique_below (hw : 0 < w) (hc : -1 - w < c) (hc₁ : c ≤ 1)
    (hz : 0 < z) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hu : response w c z k b < b)
    (hx : x ∈ Set.Icc (0 : ℝ) b) (hy : y ∈ Set.Icc (0 : ℝ) b)
    (h₁ : response w c z k x = x) (h₂ : response w c z k y = y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (no_second_fixed hw hc hc₁ hz hb hu hx hy h₁ h₂ h).elim
  · exact h
  · exact (no_second_fixed hw hc hc₁ hz hb hu hy hx h₂ h₁ h).elim

theorem fixed_unique (hw : 0 < w) (hc : -1 - w < c) (hc₁ : c ≤ 1)
    (hz : 0 < z) (hz₁ : z < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : response w c z k x = x) (h₂ : response w c z k y = y) : x = y := by
  apply fixed_unique_below hw hc hc₁ hz ⟨zero_le_one, le_rfl⟩ _ hx hy h₁ h₂
  simpa [response, rootMap_one hc] using hz₁

end TutteGrowth
