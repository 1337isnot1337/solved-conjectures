import Conjectures.ErdosTuranConjugacyClassOrders.ZetaLower
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The Dirichlet series of `Λ - 1` near the line `Re s = 1`
-/

open Filter Topology Metric
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosTuranConjugacyClassOrders

/-- The continuation of `-ζ'/ζ - ζ`; the poles at `s = 1` cancel. -/
noncomputable def zetaH (s : ℂ) : ℂ := -dslope zetaE 1 s - deriv zetaE s / zetaE s

/-- The open set on which `zetaH` is known to be holomorphic. -/
def zetaO : Set ℂ := {s | 1 / 2 < s.re ∧ zetaE s ≠ 0}

lemma isOpen_half : IsOpen {s : ℂ | 1 / 2 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

lemma zetaE_diffOn : DifferentiableOn ℂ zetaE {s : ℂ | 1 / 2 < s.re} :=
  fun _ hs => (zetaE_differentiableAt hs).differentiableWithinAt

lemma isOpen_zetaO : IsOpen zetaO :=
  zetaE_diffOn.continuousOn.isOpen_inter_preimage isOpen_half isOpen_compl_singleton

lemma zetaH_differentiableAt {s : ℂ} (hs : s ∈ zetaO) : DifferentiableAt ℂ zetaH s := by
  have h1 : {s : ℂ | 1 / 2 < s.re} ∈ 𝓝 s := isOpen_half.mem_nhds hs.1
  have h2 : DifferentiableAt ℂ (dslope zetaE 1) s :=
    ((Complex.differentiableOn_dslope (isOpen_half.mem_nhds (by norm_num))).2
      zetaE_diffOn).differentiableAt h1
  exact h2.neg.sub (((zetaE_diffOn.deriv isOpen_half).differentiableAt h1).div
    (zetaE_differentiableAt hs.1) hs.2)

lemma zetaH_far : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 320 ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
    1 - c / wt s.im ^ 5 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      s ∈ zetaO ∧ ‖zetaH s‖ ≤ C * wt s.im ^ 5 := by
  obtain ⟨κ, h0, h1, c, hc, hl⟩ := zetaE_lower
  obtain ⟨C₁, hC₁, hE⟩ := zetaE_le
  obtain ⟨C₂, hC₂, hD⟩ := zetaE_deriv_le
  refine ⟨κ, h0, h1, 2 * C₁ + 1 + C₂ / c, by positivity, fun s hs h2 h3 => ?_⟩
  have hw := one_le_wt s.im
  have hw0 : 0 < wt s.im := by linarith
  have hx1 : κ / wt s.im ^ 5 ≤ 1 / 320 := (div_le_self h0.le (one_le_pow₀ hw)).trans h1
  have h4 := hl s hs h2 h3
  have hpos : 0 < c * (1 + |s.im|) / wt s.im ^ 4 := by positivity
  have hEp : 0 < ‖zetaE s‖ := hpos.trans_le h4
  have hne : s ≠ 1 := by rintro rfl; norm_num at h3
  have h5 : |s.im| ≤ ‖s - 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm (s - 1)); simp
  refine ⟨⟨by linarith, norm_pos_iff.1 hEp⟩, ?_⟩
  have h6 : ‖dslope zetaE 1 s‖ ≤ (2 * C₁ + 1) * wt s.im := by
    rw [dslope_of_ne _ hne, slope_def_field, norm_div, zetaE_one, div_le_iff₀ (by linarith)]
    have h7 := hE s (by linarith) (by linarith)
    have h8 : ‖zetaE s - 1‖ ≤ ‖zetaE s‖ + 1 := (norm_sub_le _ _).trans (by simp)
    calc ‖zetaE s - 1‖ ≤ C₁ * ((1 + |s.im|) * wt s.im) + 1 := by linarith
      _ ≤ C₁ * (2 * |s.im| * wt s.im) + 1 * (wt s.im * |s.im|) := by
          gcongr
          · linarith
          · nlinarith
      _ = (2 * C₁ + 1) * wt s.im * |s.im| := by ring
      _ ≤ _ := by gcongr
  have h7 : ‖deriv zetaE s / zetaE s‖ ≤ C₂ / c * wt s.im ^ 5 := by
    rw [norm_div]
    calc ‖deriv zetaE s‖ / ‖zetaE s‖ ≤
          (C₂ * ((1 + |s.im|) * wt s.im)) / (c * (1 + |s.im|) / wt s.im ^ 4) :=
          div_le_div₀ (by positivity) (hD s (by linarith) h2) hpos h4
      _ = _ := by field_simp
  calc ‖zetaH s‖ ≤ ‖dslope zetaE 1 s‖ + ‖deriv zetaE s / zetaE s‖ := by
        rw [zetaH]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
    _ ≤ (2 * C₁ + 1) * wt s.im ^ 5 + C₂ / c * wt s.im ^ 5 := by
        refine add_le_add (h6.trans ?_) h7
        gcongr
        exact le_self_pow₀ hw (by norm_num)
    _ = _ := by ring

lemma zetaH_near : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
    1 - δ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 → s ∈ zetaO ∧ ‖zetaH s‖ ≤ C := by
  let K : Set ℂ := Set.Icc 1 2 ×ℂ Set.Icc (-1) 1
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKO : K ⊆ zetaO := fun s hs => by
    have h1 : 1 ≤ s.re := hs.1.1
    exact ⟨by linarith, zetaE_ne_zero h1⟩
  obtain ⟨δ, hδ, h⟩ := hK.exists_cthickening_subset_open isOpen_zetaO hKO
  obtain ⟨C, hC⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn (f := zetaH)
    fun s hs => (zetaH_differentiableAt (h hs)).continuousAt.continuousWithinAt
  refine ⟨δ, hδ, max C 1, by positivity, fun s h1 h2 h3 => ?_⟩
  have hs : s ∈ cthickening δ K := by
    refine mem_cthickening_of_dist_le s ⟨max s.re 1, s.im⟩ δ K
      ⟨⟨le_max_right _ _, max_le h2 (by norm_num)⟩, abs_le.1 h3⟩ ?_
    have : s - ⟨max s.re 1, s.im⟩ = ((s.re - max s.re 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith [le_max_left s.re 1])]
    rcases max_cases s.re 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  exact ⟨h hs, (hC s hs).trans (le_max_left _ _)⟩

/-- `zetaH` is holomorphic and small in a region to the left of `Re s = 1`. -/
lemma zetaH_region : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 320 ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
    1 - c / wt s.im ^ 5 ≤ s.re → s.re ≤ 2 → s ∈ zetaO ∧ ‖zetaH s‖ ≤ C * wt s.im ^ 5 := by
  obtain ⟨c, hc, hc1, C, hC, h⟩ := zetaH_far
  obtain ⟨δ, hδ, C', hC', h'⟩ := zetaH_near
  refine ⟨min c δ, lt_min hc hδ, (min_le_left _ _).trans hc1, C + C', by positivity,
    fun s h1 h2 => ?_⟩
  have hw := one_le_pow₀ (n := 5) (one_le_wt s.im)
  rcases le_total 1 |s.im| with h3 | h3
  · have h4 : min c δ / wt s.im ^ 5 ≤ c / wt s.im ^ 5 := by gcongr; exact min_le_left _ _
    obtain ⟨h5, h6⟩ := h s (by linarith) h2 h3
    refine ⟨h5, h6.trans ?_⟩
    gcongr
    linarith
  · have h4 : min c δ / wt s.im ^ 5 ≤ δ :=
      (div_le_self (lt_min hc hδ).le hw).trans (min_le_right _ _)
    obtain ⟨h5, h6⟩ := h' s (by linarith) h2 h3
    refine ⟨h5, h6.trans ?_⟩
    nlinarith

/-- For `Re s > 1`, `zetaH` is the Dirichlet series with coefficients `Λ(n) - 1`. -/
lemma zetaH_eq {s : ℂ} (hs : 1 < s.re) :
    zetaH s = LSeries (fun n => (Λ n : ℂ)) s - riemannZeta s := by
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have h2 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hd : deriv zetaE s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    have he : zetaE =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
      exact zetaE_eq hz
    rw [he.deriv_eq]
    have h3 := ((hasDerivAt_id s).sub_const 1).fun_mul (differentiableAt_riemannZeta h1).hasDerivAt
    simpa using h3.deriv
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, zetaH,
    dslope_of_ne _ h1, slope_def_field, hd, zetaE_one, zetaE_eq hs]
  field_simp
  ring

end ErdosTuranConjugacyClassOrders
