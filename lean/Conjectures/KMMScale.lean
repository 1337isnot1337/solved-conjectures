import Conjectures.KMMBounded

/-!
# The bounded theorem in the original units

For a spectral gap `d` choose a scale slightly smaller than `d` that still
exceeds twice the norm of the perturbation. The spectrum then stays within
half that scale of the original spectrum, and the angle bound depends only on
the ratio.
-/

namespace KMM

open ContinuousLinearMap Set
open scoped InnerProductSpace Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A V : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {d l : ℝ}

/-- A bounded operator whose spectrum lies in two closed sets at distance `d`. -/
structure Gap (A : H →L[ℂ] H) (S₀ S₁ : Set ℝ) (d : ℝ) : Prop where
  selfAdjoint : IsSelfAdjoint A
  closed₀ : IsClosed S₀
  closed₁ : IsClosed S₁
  cover : spectrum ℝ A ⊆ S₀ ∪ S₁
  gap : ∀ s ∈ S₀, ∀ t ∈ S₁, d ≤ |s-t|

omit [CompleteSpace H] in
theorem spectrum_smul_real {l : ℝ} (hl : l ≠ 0) (A : H →L[ℂ] H) :
    spectrum ℝ (l • A) = l • spectrum ℝ A :=
  spectrum.unit_smul_eq_smul A (Units.mk0 l hl)

theorem Gap.scale (hS : Gap A S₀ S₁ d) (hl : 0 < l) (hd : l < d) :
    Split (l⁻¹ • A) (l⁻¹ • S₀) (l⁻¹ • S₁) (d/l) where
  selfAdjoint := (IsSelfAdjoint.all _).smul hS.selfAdjoint
  closed₀ := hS.closed₀.smul₀ _
  closed₁ := hS.closed₁.smul₀ _
  cover := by
    rw [spectrum_smul_real (inv_ne_zero hl.ne'), ← smul_set_union]
    exact smul_set_mono hS.cover
  gap := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    simp only [smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hl), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hS.gap s hs t ht) (inv_pos.mpr hl).le
  one_lt := (one_lt_div hl).mpr hd

theorem mem_scale (hl : 0 < l) {s : ℝ} {S : Set ℝ} : l⁻¹*s ∈ l⁻¹ • S ↔ s ∈ S := by
  rw [← smul_eq_mul, smul_mem_smul_set_iff₀ (inv_ne_zero hl.ne')]

theorem part_scale (hS : Gap A S₀ S₁ d) (hl : 0 < l) (hd : l < d) :
    part (l⁻¹ • A) (l⁻¹ • S₁) = part A S₁ := by
  have hc : ContinuousOn (glue (l⁻¹ • S₁) (fun _ => 1) (fun _ => 0))
      ((fun s : ℝ => l⁻¹*s) '' spectrum ℝ A) := by
    have h := (hS.scale hl hd).glue_continuous (f := fun _ => 1) (g := fun _ => 0)
      continuous_const continuous_const
    rwa [spectrum_smul_real (inv_ne_zero hl.ne')] at h
  rw [part, ← cfc_comp_const_mul l⁻¹ _ A hc hS.selfAdjoint, part]
  refine cfc_congr fun s _ => ?_
  by_cases h : s ∈ S₁
  · rw [glue_mem h]; exact glue_mem ((mem_scale hl).mpr h)
  · rw [glue_not_mem h]; exact glue_not_mem (mt (mem_scale hl).mp h)

/-- The two conclusions at scale `l`: the perturbed spectrum stays within `l/2`
of the original one, and the projections differ by at most a fixed bound. -/
structure Close (A V : H →L[ℂ] H) (S₀ S₁ : Set ℝ) (d l : ℝ) : Prop where
  near : ∀ z ∈ spectrum ℝ (A+V), ∃ s ∈ spectrum ℝ A, |s-z| < l/2
  angle : ∀ q : ℝ → ℝ, ContinuousOn q (spectrum ℝ (A+V)) →
    (∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₁, |s-z| < l/2) → q z = 1) →
    (∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₀, |s-z| < l/2) → q z = 0) →
    ‖part A S₁-cfc q (A+V)‖ ≤ √(1-margin (d/l)^2)

theorem close_of_scaled (hS : Gap A S₀ S₁ d) (hVa : IsSelfAdjoint V) (hl : 0 < l) (hd : l < d)
    (hi : Inclusion (l⁻¹ • A) (l⁻¹ • V))
    (hb : ∀ q : ℝ → ℝ,
      (∀ z ∈ spectrum ℝ (l⁻¹ • A+l⁻¹ • V), (∃ s ∈ l⁻¹ • S₁, |s-z| < 1/2) → q z = 1) →
      (∀ z ∈ spectrum ℝ (l⁻¹ • A+l⁻¹ • V), (∃ s ∈ l⁻¹ • S₀, |s-z| < 1/2) → q z = 0) →
      ContinuousOn q (spectrum ℝ (l⁻¹ • A+l⁻¹ • V)) →
      ‖part (l⁻¹ • A) (l⁻¹ • S₁)-cfc q (l⁻¹ • A+l⁻¹ • V)‖ ≤ √(1-margin (d/l)^2)) :
    Close A V S₀ S₁ d l := by
  have hl0 := inv_ne_zero hl.ne'
  have hs : spectrum ℝ (l⁻¹ • A+l⁻¹ • V) = l⁻¹ • spectrum ℝ (A+V) := by
    rw [← smul_add, spectrum_smul_real hl0]
  have hdist (s z : ℝ) : |l⁻¹*s-l⁻¹*z| < 1/2 ↔ |s-z| < l/2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hl), inv_mul_lt_iff₀ hl]
    ring_nf
  refine ⟨fun z hz => ?_, fun q hq h1 h0 => ?_⟩
  · obtain ⟨_, hs', h⟩ := hi 1 (by simp) (l⁻¹*z) (by
      rw [one_smul, hs]; exact smul_mem_smul_set hz)
    rw [spectrum_smul_real hl0] at hs'
    obtain ⟨s, hs', rfl⟩ := hs'
    exact ⟨s, hs', (hdist s z).mp h⟩
  · have back (z : ℝ) : l*(l⁻¹*z) = z := mul_inv_cancel_left₀ hl.ne' z
    have hq' : ContinuousOn (fun z => q (l*z)) (spectrum ℝ (l⁻¹ • A+l⁻¹ • V)) := by
      refine hq.comp (by fun_prop) ?_
      rw [hs]
      rintro _ ⟨z, hz, rfl⟩
      simpa only [smul_eq_mul, back] using hz
    have h := hb (fun z => q (l*z)) ?_ ?_ hq'
    · rw [part_scale hS hl hd] at h
      convert h using 3
      rw [← smul_add, ← cfc_comp_const_mul l⁻¹ (fun z => q (l*z)) (A+V) ?_
        (hS.selfAdjoint.add hVa)]
      · simp only [back]
      · rw [hs] at hq'; exact hq'
    all_goals
      rw [hs]
      rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨s, hs', rfl⟩, h⟩
      simp only [smul_eq_mul, back] at h ⊢
    · exact h1 z hz ⟨s, hs', (hdist s z).mp h⟩
    · exact h0 z hz ⟨s, hs', (hdist s z).mp h⟩

omit [CompleteSpace H] in
theorem norm_scale (hl : 0 < l) (V : H →L[ℂ] H) : ‖l⁻¹ • V‖ = ‖V‖/l := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, div_eq_inv_mul]

theorem close_generic (hS : Gap A S₀ S₁ d) (hVa : IsSelfAdjoint V) (hd : l < d)
    (hV : ‖V‖ < l/2) : Close A V S₀ S₁ d l := by
  have hl : 0 < l := by linarith [norm_nonneg V]
  have hVs : ‖l⁻¹ • V‖ < 1/2 := by rw [norm_scale hl, div_lt_iff₀ hl]; linarith
  have hVa' : IsSelfAdjoint (l⁻¹ • V) := (IsSelfAdjoint.all _).smul hVa
  have hR := hS.scale hl hd
  exact close_of_scaled hS hVa hl hd (inclusion_generic hR.selfAdjoint hVs (l⁻¹ • V).le_opNorm)
    fun q h1 h0 hq => bounded_generic hR hVa' hVs h1 h0 hq

/-- One identity is enough to recognize an off-diagonal perturbation. -/
theorem offDiagonal_of {D : ℝ} (hS : Split A S₀ S₁ D)
    (h : ∀ x, part A S₁ (V x) = V (x-part A S₁ x)) : OffDiagonal A V S₁ := by
  have e (x : H) : copart A S₁ x = x-part A S₁ x :=
    eq_sub_of_add_eq' (part_add_copart hS x)
  exact ⟨fun x => by rw [e, h, map_sub, sub_sub_cancel], fun x => by rw [e, h]⟩

theorem close_off (hS : Gap A S₀ S₁ d) (hVa : IsSelfAdjoint V)
    (ho : ∀ x, part A S₁ (V x) = V (x-part A S₁ x)) (hl : 0 < l) (hd : l < d)
    (hV : ‖V‖ < √3/2*l) : Close A V S₀ S₁ d l := by
  have hVs : ‖l⁻¹ • V‖ < √3/2 := by rwa [norm_scale hl, div_lt_iff₀ hl]
  have hVa' : IsSelfAdjoint (l⁻¹ • V) := (IsSelfAdjoint.all _).smul hVa
  have hR := hS.scale hl hd
  have ho' : OffDiagonal (l⁻¹ • A) (l⁻¹ • V) (l⁻¹ • S₁) := by
    refine offDiagonal_of hR fun x => ?_
    rw [part_scale hS hl hd, smul_apply, smul_apply, ← ho x]
    exact map_smul_of_tower _ _ _
  have hv : ‖l⁻¹ • V‖^2 < 3/4 := by
    calc
      ‖l⁻¹ • V‖^2 < (√3/2)^2 := pow_lt_pow_left₀ hVs (norm_nonneg _) two_ne_zero
      _ = 3/4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact close_of_scaled hS hVa hl hd
    (inclusion_off hR (norm_nonneg _) hv (l⁻¹ • V).le_opNorm hVa' ho'.1 ho'.2)
    fun q h1 h0 hq => bounded_off hR hVa' ho' hVs h1 h0 hq

end KMM
