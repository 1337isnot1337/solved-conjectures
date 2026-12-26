import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Disk covers of inverse images under power maps (partial results on Erdős 509)

A *disk cover* of a plane set is a finite list of closed disks containing it; its cost is the
sum of the radii. We prove:

* if a set `E` has a disk cover of cost at most `S`, then `{z | z ^ m ∈ E}`, `m ≥ 2`, has a disk
  cover of cost at most `(m * S) ^ (1 / m)`;
* every composition `P` of monic quadratic polynomials has a disk cover of `{z | ‖P z‖ ≤ 1}` of
  cost at most `2 ^ (1 - 1 / deg P)`, and for every number of factors some composition admits
  no cheaper cover.

The Erdős–Herzog–Piranian conjecture itself (cost at most `2` for every monic polynomial) is
not addressed here.
-/

open Set Metric MeasureTheory Polynomial
open scoped Real Topology

namespace Erdos509QuadraticPowerMaps

/-- `HasDiskCover E s`: finitely many closed disks (given as centre and radius, with
nonnegative radii) cover `E`, and the sum of their radii is at most `s`. -/
def HasDiskCover (E : Set ℂ) (s : ℝ) : Prop :=
  ∃ L : List (ℂ × ℝ), (∀ d ∈ L, 0 ≤ d.2) ∧ (∀ z ∈ E, ∃ d ∈ L, ‖z - d.1‖ ≤ d.2) ∧
    (L.map Prod.snd).sum ≤ s

/-- The disk-cover cost of `E`: the infimum of the costs of its finite disk covers. -/
noncomputable def diskCost (E : Set ℂ) : ℝ := sInf {s | HasDiskCover E s}

/-! ## The principal power of a disk -/

/-- A point lies in the disk with diameter `[a, b]` iff `(w - a) * conj (w - b)` has
nonpositive real part. -/
theorem mem_diameterDisk_iff {a b : ℝ} (hab : a ≤ b) (w : ℂ) :
    ‖w - (((a + b) / 2 : ℝ) : ℂ)‖ ≤ (b - a) / 2 ↔
      (w.re - a) * (w.re - b) + w.im * w.im ≤ 0 := by
  have h0 : (0 : ℝ) ≤ (b - a) / 2 := by linarith
  rw [← sq_le_sq₀ (norm_nonneg _) h0, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  constructor <;> intro h <;> linarith

/-- The Möbius map `w ↦ w / (t + w)`, `t > 0`, respects disks with a nonnegative diameter. -/
theorem moebius_mem_diameterDisk {A B t : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (ht : 0 < t) {w : ℂ}
    (hw : ‖w - (((A + B) / 2 : ℝ) : ℂ)‖ ≤ (B - A) / 2) :
    ‖w / (t + w) - (((A / (t + A) + B / (t + B)) / 2 : ℝ) : ℂ)‖ ≤
      (B / (t + B) - A / (t + A)) / 2 := by
  have hB : 0 ≤ B := hA.trans hAB
  have htA : 0 < t + A := by linarith
  have htB : 0 < t + B := by linarith
  have hle : A / (t + A) ≤ B / (t + B) := by
    rw [div_le_div_iff₀ htA htB]
    nlinarith
  rw [mem_diameterDisk_iff hAB] at hw
  rw [mem_diameterDisk_iff hle]
  have hre : 0 ≤ w.re := by
    by_contra h
    push Not at h
    nlinarith [mul_self_nonneg w.im, mul_pos (show 0 < A - w.re by linarith)
      (show 0 < B - w.re by linarith)]
  have hN : 0 < (t + w.re) * (t + w.re) + w.im * w.im := by
    have : 0 < t + w.re := by linarith
    nlinarith [mul_self_nonneg w.im]
  have hre' : (w / (t + w)).re
      = (w.re * (t + w.re) + w.im * w.im) / ((t + w.re) * (t + w.re) + w.im * w.im) := by
    simp [Complex.div_re, Complex.normSq_apply, add_div]
  have him' : (w / (t + w)).im
      = t * w.im / ((t + w.re) * (t + w.re) + w.im * w.im) := by
    simp only [Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add]
    ring
  have key : ((w / (t + w)).re - A / (t + A)) * ((w / (t + w)).re - B / (t + B))
      + (w / (t + w)).im * (w / (t + w)).im
      = t ^ 2 / ((t + A) * (t + B) * ((t + w.re) * (t + w.re) + w.im * w.im))
        * ((w.re - A) * (w.re - B) + w.im * w.im) := by
    rw [hre', him']
    field_simp
    ring
  rw [key]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hw

/-- The integrand of the representation of `w ^ p`. -/
noncomputable def kernel (p : ℝ) (w : ℂ) (t : ℝ) : ℂ := (t ^ (p - 1) : ℝ) * (w / (t + w))

theorem kernel_ofReal {p x t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    kernel p x t = (Real.rpowIntegrand₀₁ p t x : ℂ) := by
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht hx, kernel]
  push_cast
  ring

theorem aestronglyMeasurable_kernel (p : ℝ) (w : ℂ) :
    AEStronglyMeasurable (kernel p w) (volume.restrict (Ioi 0)) := by
  refine Measurable.aestronglyMeasurable ?_
  unfold kernel
  fun_prop

theorem integrableOn_kernel {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : 0 ≤ w.re) :
    IntegrableOn (kernel p w) (Ioi 0) := by
  refine Integrable.mono'
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi hp (norm_nonneg w)).const_mul 2)
    (aestronglyMeasurable_kernel p w) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht.le (norm_nonneg w), kernel, norm_mul, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : (t + ‖w‖) / 2 ≤ ‖(t : ℂ) + w‖ := by
    have h2 : t ≤ ‖(t : ℂ) + w‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp [hw]
    have h3 : ‖w‖ ≤ ‖(t : ℂ) + w‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
      nlinarith
    linarith
  have h4 : 0 < (t + ‖w‖) / 2 := by positivity
  calc t ^ (p - 1) * (‖w‖ / ‖(t : ℂ) + w‖)
      ≤ t ^ (p - 1) * (‖w‖ / ((t + ‖w‖) / 2)) := by gcongr
    _ = 2 * (t ^ (p - 1) * ‖w‖ / (t + ‖w‖)) := by
        have : t + ‖w‖ ≠ 0 := by positivity
        field_simp

theorem differentiableAt_integral_kernel {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {w₀ : ℂ}
    (hw₀ : 0 < w₀.re) : DifferentiableAt ℂ (fun w => ∫ t in Ioi (0 : ℝ), kernel p w t) w₀ := by
  set δ := w₀.re / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hre : ∀ w ∈ ball w₀ δ, δ ≤ w.re := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have := (Complex.abs_re_le_norm (w - w₀)).trans_lt hw
    rw [Complex.sub_re, abs_lt] at this
    linarith [this.1]
  have hne : ∀ w ∈ ball w₀ δ, ∀ t : ℝ, 0 < t → t + δ ≤ ‖(t : ℂ) + w‖ := by
    intro w hw t _
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [hre w hw]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := kernel p)
    (F' := fun w t => (t ^ (p - 1) : ℝ) * ((t : ℂ) / (t + w) ^ 2))
    (x₀ := w₀) (bound := fun t => Real.rpowIntegrand₀₁ p t δ / δ)
    (ball_mem_nhds w₀ hδ0)
    (Filter.Eventually.of_forall fun w => aestronglyMeasurable_kernel p w)
    (integrableOn_kernel hp hw₀.le)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) w hw => by
      have h1 := hne w hw t ht
      have h2 : 0 < t + δ := by positivity
      rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht.le hδ0.le, norm_mul, norm_div, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg ht.le]
      calc t ^ (p - 1) * (t / ‖(t : ℂ) + w‖ ^ 2)
          ≤ t ^ (p - 1) * (t / (t + δ) ^ 2) := by gcongr
        _ ≤ t ^ (p - 1) * (1 / (t + δ)) := by
            gcongr t ^ (p - 1) * ?_
            rw [div_le_div_iff₀ (by positivity) h2]
            nlinarith
        _ = t ^ (p - 1) * δ / (t + δ) / δ := by field_simp)
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi hp hδ0.le).div_const δ)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) w hw => by
      have h0 : (t : ℂ) + w ≠ 0 := by
        have := hne w hw t ht
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) this)
      have hd := ((hasDerivAt_id w).div ((hasDerivAt_id w).const_add (t : ℂ)) h0).const_mul
        ((t ^ (p - 1) : ℝ) : ℂ)
      refine hd.congr_deriv ?_
      simp only [id_eq]
      ring)
  exact h.2.differentiableAt

/-- `∫ t ^ (p - 1) * w / (t + w)` is a constant multiple of the principal power `w ^ p` on the
open right half-plane. -/
theorem integral_kernel_eq_cpow {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), kernel p w t
      = w ^ (p : ℂ) * (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p t 1 : ℝ) := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (fun w => ∫ t in Ioi (0 : ℝ), kernel p w t) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_integral_kernel hp hz).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ
      (fun w : ℂ => w ^ (p : ℂ) * (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p t 1 : ℝ)) U :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) =>
      ((differentiableAt_id.cpow_const (Or.inl hz)).mul_const _).differentiableWithinAt) hUo
  have h1 : (1 : ℂ) ∈ U := by simp [hU]
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    h1 ?_ hw
  have hreal : ∀ x : ℝ, 0 < x → (∫ t in Ioi (0 : ℝ), kernel p x t)
      = (x : ℂ) ^ (p : ℂ) * (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p t 1 : ℝ) := by
    intro x hx
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t => (Real.rpowIntegrand₀₁ p t x : ℂ))
      (fun t ht => kernel_ofReal hp hx.le (le_of_lt ht)), integral_complex_ofReal,
      Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hp hx.le, ← Complex.ofReal_cpow hx.le,
      Complex.ofReal_mul]
  have htend : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun x hx => ?_
      simpa using hx
  refine htend.frequently (Filter.Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one' ℝ))] with x hx
  exact hreal x hx

/-- For `0 < p < 1` the principal power `w ↦ w ^ p` sends the closed disk with diameter
`[A, B]`, `0 ≤ A ≤ B`, into the closed disk with diameter `[A ^ p, B ^ p]`. -/
theorem cpow_mem_diameterDisk {p A B : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hA : 0 ≤ A) (hAB : A ≤ B)
    {w : ℂ} (hw : ‖w - (((A + B) / 2 : ℝ) : ℂ)‖ ≤ (B - A) / 2) :
    ‖w ^ (p : ℂ) - (((A ^ p + B ^ p) / 2 : ℝ) : ℂ)‖ ≤ (B ^ p - A ^ p) / 2 := by
  have hB : 0 ≤ B := hA.trans hAB
  have hABp : A ^ p ≤ B ^ p := Real.rpow_le_rpow hA hAB hp.1.le
  have hw' := (mem_diameterDisk_iff hAB w).1 hw
  by_cases hre : 0 < w.re
  swap
  · have hre0 : w.re = 0 := by
      refine le_antisymm (not_lt.1 hre) ?_
      by_contra h
      push Not at h
      nlinarith [mul_self_nonneg w.im, mul_pos (show 0 < A - w.re by linarith)
        (show 0 < B - w.re by linarith)]
    rw [hre0] at hw'
    have him : w.im = 0 := by
      have : w.im * w.im ≤ 0 := by nlinarith [mul_nonneg hA hB]
      exact mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg _))
    have hw0 : w = 0 := Complex.ext hre0 him
    have hA0 : A = 0 := by
      rw [him] at hw'
      have h1 : A * B = 0 := le_antisymm (by nlinarith) (mul_nonneg hA hB)
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · linarith
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne'
    rw [hw0, hA0, Complex.zero_cpow hpC, Real.zero_rpow hp.1.ne', zero_add, zero_sub, norm_neg,
      sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set I : ℝ := ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p t 1 with hI
  have hI0 : 0 < I := Real.integral_rpowIntegrand₀₁_one_pos hp
  have hreal : ∀ x : ℝ, 0 ≤ x → ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p t x = x ^ p * I :=
    fun x hx => Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hp hx
  have hiA := Real.integrableOn_rpowIntegrand₀₁_Ioi hp hA
  have hiB := Real.integrableOn_rpowIntegrand₀₁_Ioi hp hB
  have hiw := integrableOn_kernel hp hre.le
  have hmid : IntegrableOn (fun t => (((Real.rpowIntegrand₀₁ p t A
      + Real.rpowIntegrand₀₁ p t B) / 2 : ℝ) : ℂ)) (Ioi 0) :=
    ((hiA.add hiB).div_const 2).ofReal
  have hbound : ‖(∫ t in Ioi (0 : ℝ), kernel p w t) - (((A ^ p + B ^ p) / 2 * I : ℝ) : ℂ)‖
      ≤ (B ^ p - A ^ p) / 2 * I := by
    have h1 : (((A ^ p + B ^ p) / 2 * I : ℝ) : ℂ) = ∫ t in Ioi (0 : ℝ),
        (((Real.rpowIntegrand₀₁ p t A + Real.rpowIntegrand₀₁ p t B) / 2 : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, integral_div, integral_add hiA hiB, hreal A hA, hreal B hB]
      congr 1
      ring
    have h2 : (B ^ p - A ^ p) / 2 * I = ∫ t in Ioi (0 : ℝ),
        (Real.rpowIntegrand₀₁ p t B - Real.rpowIntegrand₀₁ p t A) / 2 := by
      rw [integral_div, integral_sub hiB hiA, hreal A hA, hreal B hB]
      ring
    rw [h1, h2, ← integral_sub hiw hmid]
    refine norm_integral_le_of_norm_le ((hiB.sub hiA).div_const 2) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hm := moebius_mem_diameterDisk hA hAB ht hw
    have htp : 0 ≤ t ^ (p - 1) := by positivity
    have hval : ∀ x : ℝ, 0 ≤ x → Real.rpowIntegrand₀₁ p t x = t ^ (p - 1) * (x / (t + x)) := by
      intro x hx
      rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht.le hx, mul_div_assoc]
    have e1 : kernel p w t - (((Real.rpowIntegrand₀₁ p t A
          + Real.rpowIntegrand₀₁ p t B) / 2 : ℝ) : ℂ)
        = ((t ^ (p - 1) : ℝ) : ℂ)
          * (w / (t + w) - (((A / (t + A) + B / (t + B)) / 2 : ℝ) : ℂ)) := by
      rw [hval A hA, hval B hB, kernel]
      push_cast
      ring
    rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg htp, hval A hA, hval B hB]
    calc _ ≤ t ^ (p - 1) * ((B / (t + B) - A / (t + A)) / 2) := by gcongr
      _ = _ := by ring
  rw [integral_kernel_eq_cpow hp hre, ← hI] at hbound
  have e2 : w ^ (p : ℂ) * (I : ℂ) - (((A ^ p + B ^ p) / 2 * I : ℝ) : ℂ)
      = (w ^ (p : ℂ) - (((A ^ p + B ^ p) / 2 : ℝ) : ℂ)) * (I : ℂ) := by
    push_cast
    ring
  rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hI0.le] at hbound
  exact le_of_mul_le_mul_right hbound hI0

/-! ## Inverse images of one disk and of a finite family -/

/-- The inverse image of a disk which does not reach past the origin, under `z ↦ z ^ m`, is
covered by `m` disks of radius `(b - a) / 2`, where `a, b` are the `m`-th roots of
`‖c‖ - ρ` and `‖c‖ + ρ`. -/
theorem branches_cover {m : ℕ} (hm : 2 ≤ m) {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : ρ ≤ ‖c‖) :
    HasDiskCover {z | ‖z ^ m - c‖ ≤ ρ}
      ((m : ℝ) * (((‖c‖ + ρ) ^ (m : ℝ)⁻¹ - (‖c‖ - ρ) ^ (m : ℝ)⁻¹) / 2)) := by
  set a := (‖c‖ - ρ) ^ (m : ℝ)⁻¹ with ha
  set b := (‖c‖ + ρ) ^ (m : ℝ)⁻¹ with hb
  have hm0 : m ≠ 0 := by omega
  have hA : 0 ≤ ‖c‖ - ρ := by linarith
  have hp : (m : ℝ)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, inv_lt_one_of_one_lt₀ (by exact_mod_cast hm)⟩
  have hab : a ≤ b := Real.rpow_le_rpow hA (by linarith) hp.1.le
  set ω : ℂ := Complex.exp ((c.arg / m : ℝ) * Complex.I) with hω
  have hωn : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hωm : (‖c‖ : ℂ) * ω ^ m = c := by
    have e : ω ^ m = Complex.exp (c.arg * Complex.I) := by
      rw [hω, ← Complex.exp_nat_mul]
      congr 1
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
      push_cast
      field_simp
    rw [e, Complex.norm_mul_exp_arg_mul_I]
  have hζ := Complex.isPrimitiveRoot_exp m hm0
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / m)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm0
  refine ⟨(List.range m).map fun k => (ζ ^ k * ω * (((a + b) / 2 : ℝ) : ℂ), (b - a) / 2),
    ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hd
    simp only
    linarith
  · intro z (hz : ‖z ^ m - c‖ ≤ ρ)
    set w : ℂ := z ^ m / ω ^ m with hw
    have hwd : ‖w - ((((‖c‖ - ρ) + (‖c‖ + ρ)) / 2 : ℝ) : ℂ)‖
        ≤ ((‖c‖ + ρ) - (‖c‖ - ρ)) / 2 := by
      have e1 : (((‖c‖ - ρ) + (‖c‖ + ρ)) / 2 : ℝ) = ‖c‖ := by ring
      have e2 : ((‖c‖ + ρ) - (‖c‖ - ρ)) / 2 = ρ := by ring
      have e3 : w - (‖c‖ : ℂ) = (z ^ m - c) / ω ^ m := by
        rw [eq_div_iff (pow_ne_zero _ hω0), hw, sub_mul,
          div_mul_cancel₀ _ (pow_ne_zero _ hω0), hωm]
      rw [e1, e2, e3, norm_div, norm_pow, hωn, one_pow, div_one]
      exact hz
    have hv := cpow_mem_diameterDisk hp hA (by linarith : ‖c‖ - ρ ≤ ‖c‖ + ρ) hwd
    rw [← ha, ← hb] at hv
    set v : ℂ := w ^ (((m : ℝ)⁻¹ : ℝ) : ℂ) with hvdef
    have hvm : v ^ m = w := by
      rw [hvdef]
      push_cast
      exact Complex.cpow_nat_inv_pow w hm0
    have hq : (z / (ω * v)) ^ m = 1 ∨ z = 0 := by
      by_cases hz0 : z = 0
      · exact Or.inr hz0
      refine Or.inl ?_
      rw [div_pow, mul_pow, hvm, hw, mul_div_cancel₀ _ (pow_ne_zero _ hω0),
        div_self (pow_ne_zero _ hz0)]
    have hex : ∃ k < m, z = ζ ^ k * ω * v := by
      rcases hq with hq | hz0
      · have : NeZero m := ⟨hm0⟩
        obtain ⟨k, hk, hkq⟩ := hζ.eq_pow_of_pow_eq_one hq
        have hv0 : ω * v ≠ 0 := by
          intro h
          rw [h, div_zero, zero_pow hm0] at hq
          exact zero_ne_one hq
        refine ⟨k, hk, ?_⟩
        rw [hkq, mul_assoc, div_mul_cancel₀ _ hv0]
      · have hw0 : w = 0 := by rw [hw, hz0, zero_pow hm0, zero_div]
        have hv0 : v = 0 := by
          rw [← pow_eq_zero_iff hm0, hvm, hw0]
        exact ⟨0, by omega, by rw [hz0, hv0, mul_zero]⟩
    obtain ⟨k, hk, hzk⟩ := hex
    refine ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, ?_⟩
    have e : z - ζ ^ k * ω * (((a + b) / 2 : ℝ) : ℂ)
        = ζ ^ k * ω * (v - (((a + b) / 2 : ℝ) : ℂ)) := by
      rw [hzk]
      ring
    simp only
    rw [e, norm_mul, norm_mul, norm_pow, hζn, hωn, one_pow, one_mul, one_mul]
    exact hv
  · rw [List.map_map]
    refine le_of_eq ?_
    rw [show (Prod.snd ∘ fun k => (ζ ^ k * ω * (((a + b) / 2 : ℝ) : ℂ), (b - a) / 2))
      = fun _ : ℕ => (b - a) / 2 from rfl, List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]

/-- The convexity estimate behind the telescoping step. -/
theorem pow_sub_pow_le {m : ℕ} (hm : 2 ≤ m) {x y a b : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hxb : x ≤ b) (ha : 0 ≤ a) (hstep : x ≤ y + m * ((b - a) / 2)) :
    x ^ m - y ^ m ≤ m * ((b ^ m - a ^ m) / 2) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set l : ℝ := 2 / m with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hm0]; exact hm2
  set δ := l * (x - y) with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg hl0 (by linarith)
  have hδx : δ ≤ x := by
    have : l * (x - y) ≤ 1 * (x - y) := mul_le_mul_of_nonneg_right hl1 (by linarith)
    linarith
  have haδ : a ≤ b - δ := by
    have h : l * (x - y) ≤ l * (m * ((b - a) / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hl0
    have e : l * (m * ((b - a) / 2)) = b - a := by
      rw [hl]; field_simp
    linarith
  have hmono : x ^ m - (x - δ) ^ m ≤ b ^ m - (b - δ) ^ m := by
    have e : ∀ t : ℝ, t ^ m - (t - δ) ^ m
        = (∑ i ∈ Finset.range m, t ^ i * (t - δ) ^ (m - 1 - i)) * δ := by
      intro t
      rw [← geom_sum₂_mul t (t - δ) m, sub_sub_cancel]
    rw [e x, e b]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hδ0
    have hx0 : 0 ≤ x := hy.trans hyx
    have h1 : 0 ≤ x - δ := by linarith
    exact mul_le_mul (pow_le_pow_left₀ hx0 hxb i)
      (pow_le_pow_left₀ h1 (by linarith) _) (pow_nonneg h1 _) (pow_nonneg (hx0.trans hxb) _)
  have hconv : (x - δ) ^ m ≤ (1 - l) * x ^ m + l * y ^ m := by
    have h := (convexOn_pow m).2 (show x ∈ Ici (0 : ℝ) from hy.trans hyx)
      (show y ∈ Ici (0 : ℝ) from hy) (show 0 ≤ 1 - l by linarith) hl0 (by ring)
    simp only [smul_eq_mul] at h
    have e : x - δ = (1 - l) * x + l * y := by rw [hδ]; ring
    rw [e]
    exact h
  have hab : (b - δ) ^ m ≥ a ^ m := pow_le_pow_left₀ ha haδ m
  have h1 : l * (x ^ m - y ^ m) ≤ b ^ m - a ^ m := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ m / 2 by positivity)
  have e : (m : ℝ) / 2 * (l * (x ^ m - y ^ m)) = x ^ m - y ^ m := by
    rw [hl]; field_simp
  linarith

/-- The finite-family form of the inverse-image theorem. -/
theorem preimage_family {m : ℕ} (hm : 2 ≤ m) {ι : Type*} [DecidableEq ι] (c : ι → ℂ)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (F : Finset ι) :
    ∃ s : ℝ, 0 ≤ s ∧ HasDiskCover {z | ∃ i ∈ F, ‖z ^ m - c i‖ ≤ ρ i} s ∧
      s ^ m ≤ m * ∑ i ∈ F, ρ i ∧
      ∀ B : ℝ, 0 ≤ B → (∀ i ∈ F, (‖c i‖ + ρ i) ^ (m : ℝ)⁻¹ ≤ B) → s ≤ B := by
  have hm0 : m ≠ 0 := by omega
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  induction F using Finset.induction_on_max_value (fun i => (‖c i‖ + ρ i) ^ (m : ℝ)⁻¹) with
  | empty =>
    refine ⟨0, le_rfl, ⟨[], by simp, by simp, by simp⟩, by simp [zero_pow hm0], ?_⟩
    intro B hB _
    exact hB
  | insert j F hj hmax ih =>
    obtain ⟨y, hy0, hcov, hym, hyB⟩ := ih
    obtain ⟨L, hL0, hLc, hLs⟩ := hcov
    set b := (‖c j‖ + ρ j) ^ (m : ℝ)⁻¹ with hbdef
    have hsum0 : 0 ≤ ‖c j‖ + ρ j := add_nonneg (norm_nonneg _) (hρ j)
    have hb0 : 0 ≤ b := Real.rpow_nonneg hsum0 _
    have hbm : b ^ m = ‖c j‖ + ρ j := Real.rpow_inv_natCast_pow hsum0 hm0
    have hyb : y ≤ b := hyB b hb0 hmax
    have hbig : ∀ z : ℂ, ‖z ^ m - c j‖ ≤ ρ j → ‖z‖ ≤ b := by
      intro z hz
      refine le_of_pow_le_pow_left₀ hm0 hb0 ?_
      rw [← norm_pow, hbm]
      have := norm_le_norm_add_norm_sub' (z ^ m) (c j)
      linarith
    have hsmall : ∀ z : ℂ, (∃ i ∈ insert j F, ‖z ^ m - c i‖ ≤ ρ i) → ‖z‖ ≤ b := by
      rintro z ⟨i, hi, hz⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hbig z hz
      have h0 : 0 ≤ ‖c i‖ + ρ i := add_nonneg (norm_nonneg _) (hρ i)
      refine le_trans ?_ (hmax i hi)
      refine le_of_pow_le_pow_left₀ hm0 (Real.rpow_nonneg h0 _) ?_
      rw [← norm_pow, Real.rpow_inv_natCast_pow h0 hm0]
      have := norm_le_norm_add_norm_sub' (z ^ m) (c i)
      linarith
    have hone : HasDiskCover {z | ∃ i ∈ insert j F, ‖z ^ m - c i‖ ≤ ρ i} b := by
      refine ⟨[(0, b)], by simpa using hb0, fun z hz => ⟨(0, b), by simp, ?_⟩, by simp⟩
      simpa using hsmall z hz
    have hρj := hρ j
    have hsumF : ∑ i ∈ insert j F, ρ i = ρ j + ∑ i ∈ F, ρ i := Finset.sum_insert hj
    have hFnn : 0 ≤ ∑ i ∈ F, ρ i := Finset.sum_nonneg fun i _ => hρ i
    by_cases hcase : ρ j ≤ ‖c j‖
    swap
    · -- the disk reaches past the origin: use the central disk
      refine ⟨b, hb0, hone, ?_, fun B _ h => h j (Finset.mem_insert_self _ _)⟩
      rw [hbm, hsumF]
      have h1 : ‖c j‖ + ρ j ≤ 2 * ρ j := by linarith [not_le.1 hcase]
      have h2 : 2 * ρ j ≤ m * ρ j := mul_le_mul_of_nonneg_right hm2 hρj
      have h3 : 0 ≤ (m : ℝ) * ∑ i ∈ F, ρ i := mul_nonneg (by positivity) hFnn
      rw [mul_add]
      linarith
    set a := (‖c j‖ - ρ j) ^ (m : ℝ)⁻¹ with hadef
    have hdiff : 0 ≤ ‖c j‖ - ρ j := by linarith
    have ha0 : 0 ≤ a := Real.rpow_nonneg hdiff _
    have ham : a ^ m = ‖c j‖ - ρ j := Real.rpow_inv_natCast_pow hdiff hm0
    have hab : a ≤ b := Real.rpow_le_rpow hdiff (by linarith) (by positivity)
    set l := (m : ℝ) * ((b - a) / 2) with hldef
    have hl0 : 0 ≤ l := mul_nonneg (by positivity) (by linarith)
    set x := min b (y + l) with hxdef
    have hxb : x ≤ b := min_le_left _ _
    have hyx : y ≤ x := le_min hyb (by linarith)
    have hx0 : 0 ≤ x := hy0.trans hyx
    refine ⟨x, hx0, ?_, ?_, fun B _ h => hxb.trans (h j (Finset.mem_insert_self _ _))⟩
    swap
    · have h := pow_sub_pow_le hm hy0 hyx hxb ha0 (min_le_right _ _)
      have e : (b ^ m - a ^ m) / 2 = ρ j := by rw [hbm, ham]; ring
      rw [e] at h
      rw [hsumF, mul_add]
      linarith
    rcases le_total b (y + l) with h | h
    · rw [hxdef, min_eq_left h]
      exact hone
    rw [hxdef, min_eq_right h]
    obtain ⟨M, hM0, hMc, hMs⟩ := branches_cover hm hρj hcase
    rw [← hbdef, ← hadef, ← hldef] at hMs
    refine ⟨L ++ M, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_append.1 hd with hd | hd
      exacts [hL0 d hd, hM0 d hd]
    · rintro z ⟨i, hi, hz⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · obtain ⟨d, hd, hzd⟩ := hMc z hz
        exact ⟨d, List.mem_append_right _ hd, hzd⟩
      · obtain ⟨d, hd, hzd⟩ := hLc z ⟨i, hi, hz⟩
        exact ⟨d, List.mem_append_left _ hd, hzd⟩
    · rw [List.map_append, List.sum_append]
      exact add_le_add hLs hMs

/-! ## The inverse-image theorem -/

theorem HasDiskCover.mono {E F : Set ℂ} {s t : ℝ} (h : HasDiskCover E s) (hEF : F ⊆ E)
    (hst : s ≤ t) : HasDiskCover F t := by
  obtain ⟨L, h0, hc, hs⟩ := h
  exact ⟨L, h0, fun z hz => hc z (hEF hz), hs.trans hst⟩

theorem HasDiskCover.nonneg {E : Set ℂ} {s : ℝ} (h : HasDiskCover E s) : 0 ≤ s := by
  obtain ⟨L, h0, _, hs⟩ := h
  refine le_trans (List.sum_nonneg fun x hx => ?_) hs
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  exact h0 d hd

/-- **Inverse images under power maps.** A disk cover of `E` of cost `S` gives a disk cover of
`{z | z ^ m ∈ E}` of cost at most `(m * S) ^ (1 / m)`. -/
theorem HasDiskCover.preimage_pow {E : Set ℂ} {S : ℝ} (h : HasDiskCover E S) {m : ℕ}
    (hm : 2 ≤ m) : HasDiskCover {z | z ^ m ∈ E} (((m : ℝ) * S) ^ (m : ℝ)⁻¹) := by
  have hm0 : m ≠ 0 := by omega
  have hS := h.nonneg
  obtain ⟨L, h0, hc, hs⟩ := h
  obtain ⟨s, hs0, hcov, hsm, -⟩ := preimage_family hm (fun i : Fin L.length => (L[i]).1)
    (fun i => (L[i]).2) (fun i => h0 _ (List.getElem_mem _)) Finset.univ
  refine hcov.mono ?_ ?_
  · intro z hz
    obtain ⟨d, hd, hzd⟩ := hc _ hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, hzd⟩
  · have hsum : ∑ i : Fin L.length, (L[i]).2 = (L.map Prod.snd).sum :=
      Fin.sum_univ_fun_getElem L Prod.snd
    rw [hsum] at hsm
    have h1 : s ^ m ≤ (m : ℝ) * S :=
      hsm.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    have h2 := Real.rpow_le_rpow (pow_nonneg hs0 m) h1 (show (0 : ℝ) ≤ (m : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast hs0 hm0] at h2

theorem exists_hasDiskCover {E : Set ℂ} (hE : Bornology.IsBounded E) : ∃ s, HasDiskCover E s := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall 0
  refine ⟨max R 0, [(0, max R 0)], by simp, fun z hz => ⟨(0, max R 0), by simp, ?_⟩, by simp⟩
  have := hR hz
  rw [mem_closedBall, dist_eq_norm] at this
  exact this.trans (le_max_left _ _)

/-- **The inverse-image inequality** `H {z | z ^ m ∈ E} ^ m ≤ m * H E` for bounded `E`. -/
theorem diskCost_preimage_pow_le {E : Set ℂ} (hE : Bornology.IsBounded E) {m : ℕ}
    (hm : 2 ≤ m) : diskCost {z | z ^ m ∈ E} ^ m ≤ m * diskCost E := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hbdd : ∀ F : Set ℂ, BddBelow {s | HasDiskCover F s} :=
    fun F => ⟨0, fun s hs => HasDiskCover.nonneg hs⟩
  set x := diskCost {z | z ^ m ∈ E} with hx
  have hx0 : 0 ≤ x := Real.sInf_nonneg fun s hs => HasDiskCover.nonneg hs
  have h : x ^ m / m ≤ diskCost E := by
    refine le_csInf (exists_hasDiskCover hE) fun S (hS : HasDiskCover E S) => ?_
    have h1 : x ≤ ((m : ℝ) * S) ^ (m : ℝ)⁻¹ := csInf_le (hbdd _) (hS.preimage_pow hm)
    have h2 := pow_le_pow_left₀ hx0 h1 m
    rw [Real.rpow_inv_natCast_pow (mul_nonneg hmR.le hS.nonneg) hm0] at h2
    rw [div_le_iff₀ hmR, mul_comm]
    exact h2
  rw [div_le_iff₀ hmR, mul_comm] at h
  exact h

/-! ## Compositions of monic quadratics -/

/-- The filled unit lemniscate of a polynomial. -/
def lemniscate (P : ℂ[X]) : Set ℂ := {z | ‖P.eval z‖ ≤ 1}

theorem monic_natDegree_two_eq {q : ℂ[X]} (hq : q.Monic) (h2 : q.natDegree = 2) :
    ∃ a b : ℂ, q = (X - C a) ^ 2 + C b := by
  have h : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    have hc : q.coeff 2 = 1 := by rw [← h2]; exact hq.coeff_natDegree
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, h2]
    simp [Finset.sum_range_succ, hc]
    ring
  refine ⟨-(q.coeff 1) / 2, q.coeff 0 - (q.coeff 1) ^ 2 / 4, ?_⟩
  have e : X - C (-(q.coeff 1) / 2) = X + C (q.coeff 1 / 2) := by
    rw [neg_div, map_neg, sub_neg_eq_add]
  have e1 : (2 : ℂ[X]) * C (q.coeff 1 / 2) = C (q.coeff 1) := by
    rw [show (2 : ℂ[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    congr 1
    ring
  have e2 : C (q.coeff 1 / 2) ^ 2 + C (q.coeff 0 - q.coeff 1 ^ 2 / 4) = C (q.coeff 0) := by
    rw [← map_pow, ← map_add]
    congr 1
    ring
  rw [e, add_sq]
  conv_lhs => rw [h]
  linear_combination (-X) * e1 - e2

theorem HasDiskCover.translate {E : Set ℂ} {s : ℝ} (h : HasDiskCover E s) (a : ℂ) :
    HasDiskCover {z | z - a ∈ E} s := by
  obtain ⟨L, h0, hc, hs⟩ := h
  refine ⟨L.map fun d => (d.1 + a, d.2), ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    exact h0 e he
  · intro z hz
    obtain ⟨d, hd, hzd⟩ := hc _ hz
    refine ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, ?_⟩
    simpa [sub_add_eq_sub_sub, sub_right_comm] using hzd
  · rwa [List.map_map]

/-- One monic quadratic precomposition turns a cover of cost `S` into one of cost `√(2 S)`. -/
theorem hasDiskCover_comp_quadratic {Q q : ℂ[X]} {S : ℝ} (h : HasDiskCover (lemniscate Q) S)
    (hq : q.Monic) (h2 : q.natDegree = 2) :
    HasDiskCover (lemniscate (Q.comp q)) (Real.sqrt (2 * S)) := by
  obtain ⟨a, b, rfl⟩ := monic_natDegree_two_eq hq h2
  have h1 := ((h.translate (-b)).preimage_pow (le_refl 2)).translate a
  refine h1.mono (fun z hz => ?_) (le_of_eq ?_)
  · simpa [lemniscate, eval_comp] using hz
  · rw [Real.sqrt_eq_rpow]
    norm_num

/-- The composition `q₁ ∘ q₂ ∘ ⋯ ∘ q_k` of a list of polynomials; `X` for the empty list. -/
noncomputable def compList (qs : List ℂ[X]) : ℂ[X] := qs.foldr Polynomial.comp X

/-- **Transfer through quadratic precompositions.** A cover of cost `S` of the lemniscate of
`Q` gives one of cost `2 (S / 2) ^ (1 / 2 ^ k)` for `Q ∘ q₁ ∘ ⋯ ∘ q_k`. -/
theorem hasDiskCover_comp_compList {qs : List ℂ[X]}
    (hqs : ∀ q ∈ qs, q.Monic ∧ q.natDegree = 2) {Q : ℂ[X]} {S : ℝ}
    (h : HasDiskCover (lemniscate Q) S) :
    HasDiskCover (lemniscate (Q.comp (compList qs)))
      (2 * (S / 2) ^ ((2 : ℝ) ^ qs.length)⁻¹) := by
  induction qs generalizing Q S with
  | nil =>
    have e : 2 * (S / 2) ^ ((2 : ℝ) ^ ([] : List ℂ[X]).length)⁻¹ = S := by
      simp
      ring
    rw [e]
    simpa [compList] using h
  | cons q qs ih =>
    have hq := hqs q (by simp)
    have h1 := hasDiskCover_comp_quadratic h hq.1 hq.2
    have h2 := ih (fun r hr => hqs r (List.mem_cons_of_mem _ hr)) h1
    have e : Q.comp (compList (q :: qs)) = (Q.comp q).comp (compList qs) := by
      rw [comp_assoc]
      rfl
    have hS := h.nonneg
    have e' : (Real.sqrt (2 * S) / 2) = (S / 2) ^ (2 : ℝ)⁻¹ := by
      rw [show (2 : ℝ) * S = 2 ^ 2 * (S / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, one_div]
      ring
    rw [e]
    refine h2.mono (le_refl _) (le_of_eq ?_)
    rw [e', ← Real.rpow_mul (by positivity), ← mul_inv, List.length_cons, pow_succ']

theorem natDegree_compList {qs : List ℂ[X]} (hqs : ∀ q ∈ qs, q.natDegree = 2) :
    (compList qs).natDegree = 2 ^ qs.length := by
  induction qs with
  | nil => simp [compList]
  | cons q qs ih =>
    have e : compList (q :: qs) = q.comp (compList qs) := rfl
    rw [e, natDegree_comp, hqs q (by simp), ih fun r hr => hqs r (List.mem_cons_of_mem _ hr),
      List.length_cons, pow_succ']

/-- **The sharp bound for compositions of monic quadratics**: if `P` has degree `n`, its filled
unit lemniscate has a disk cover of cost at most `2 ^ (1 - 1 / n)`. -/
theorem hasDiskCover_quadratic_composition {qs : List ℂ[X]}
    (hqs : ∀ q ∈ qs, q.Monic ∧ q.natDegree = 2) :
    HasDiskCover (lemniscate (compList qs))
      ((2 : ℝ) ^ (1 - ((compList qs).natDegree : ℝ)⁻¹)) := by
  have hX : HasDiskCover (lemniscate X) 1 :=
    ⟨[(0, 1)], by simp, fun z hz => ⟨(0, 1), by simp, by simpa [lemniscate] using hz⟩, by simp⟩
  have h := hasDiskCover_comp_compList hqs hX
  rw [X_comp] at h
  refine h.mono (le_refl _) (le_of_eq ?_)
  rw [natDegree_compList fun q hq => (hqs q hq).2, Real.rpow_sub two_pos, Real.rpow_one,
    one_div, Real.inv_rpow two_pos.le, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]

/-! ## Sharpness within the class -/

/-- The radii `r_h = 2 ^ (1 - 1 / 2 ^ h)`. -/
noncomputable def radius (h : ℕ) : ℝ := 2 ^ (1 - ((2 : ℝ) ^ h)⁻¹)

theorem radius_succ_sq (h : ℕ) : radius (h + 1) ^ 2 = 2 * radius h := by
  have e : (1 - ((2 : ℝ) ^ (h + 1))⁻¹) * (2 : ℕ) = 1 + (1 - ((2 : ℝ) ^ h)⁻¹) := by
    rw [pow_succ, mul_inv]
    push_cast
    ring
  rw [radius, radius, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, e,
    Real.rpow_add two_pos, Real.rpow_one]

/-- The quadratics `x² - r₀, x² - r₁, …, x² - r_{k-1}`, outermost first. -/
noncomputable def extremal (k : ℕ) : List ℂ[X] :=
  (List.range k).map fun h => X ^ 2 - C (radius h : ℂ)

theorem extremal_spec (k : ℕ) : ∀ q ∈ extremal k, q.Monic ∧ q.natDegree = 2 := by
  intro q hq
  obtain ⟨h, _, rfl⟩ := List.mem_map.1 hq
  exact ⟨monic_X_pow_sub_C _ two_ne_zero, natDegree_X_pow_sub_C⟩

theorem compList_extremal_succ (k : ℕ) :
    compList (extremal (k + 1))
      = (compList (extremal k)).comp (X ^ 2 - C (radius k : ℂ)) := by
  have happ : ∀ (l : List ℂ[X]) (q : ℂ[X]), compList (l ++ [q]) = (compList l).comp q := by
    intro l q
    induction l with
    | nil => simp [compList]
    | cons p l ih =>
      change p.comp (compList (l ++ [q])) = (p.comp (compList l)).comp q
      rw [ih, comp_assoc]
  rw [extremal, List.range_succ, List.map_append, List.map_singleton, happ]
  rfl

theorem abs_eval_extremal (k : ℕ) (x : ℝ) (hx : |x| ≤ radius k) :
    ‖(compList (extremal k)).eval (x : ℂ)‖ ≤ 1 := by
  induction k generalizing x with
  | zero =>
    have e : radius 0 = 1 := by norm_num [radius]
    simpa [compList, extremal, e] using hx
  | succ k ih =>
    rw [compList_extremal_succ, eval_comp]
    have e : (X ^ 2 - C (radius k : ℂ)).eval (x : ℂ) = ((x ^ 2 - radius k : ℝ) : ℂ) := by
      simp
    rw [e]
    apply ih
    have h1 : x ^ 2 ≤ radius (k + 1) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [radius_succ_sq] at h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]

/-- A disk cover of the real segment `[-R, R]` costs at least `R`. -/
theorem le_of_hasDiskCover_segment {E : Set ℂ} {R s : ℝ}
    (hE : ∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ E) (h : HasDiskCover E s) : R ≤ s := by
  obtain ⟨L, h0, hc, hs⟩ := h
  have hcov : Icc (-R) R ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin L.length)),
      Icc ((L[i]).1.re - (L[i]).2) ((L[i]).1.re + (L[i]).2) := by
    intro x hx
    obtain ⟨d, hd, hxd⟩ := hc _ (hE x (abs_le.2 hx))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
    refine mem_iUnion₂.2 ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
    have := (Complex.abs_re_le_norm _).trans hxd
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this
    simp only [Fin.getElem_fin, mem_Icc]
    constructor <;> linarith [this.1, this.2]
  have h1 := (measure_mono (μ := volume) hcov).trans (measure_biUnion_finset_le _ _)
  have hr : ∀ i : Fin L.length, 0 ≤ (L[i]).2 := fun i => h0 _ (List.getElem_mem _)
  simp only [Real.volume_Icc] at h1
  have e : ∀ i : Fin L.length,
      (L[i]).1.re + (L[i]).2 - ((L[i]).1.re - (L[i]).2) = 2 * (L[i]).2 := fun i => by ring
  simp only [e] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := hr i; positivity),
    ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun i _ => by have := hr i; positivity), ← Finset.mul_sum] at h1
  have hsum : ∑ i : Fin L.length, (L[i]).2 = (L.map Prod.snd).sum :=
    Fin.sum_univ_fun_getElem L Prod.snd
  rw [hsum] at h1
  linarith

/-- **Sharpness.** For every `k` there is a composition of `k` monic quadratics, of degree
`2 ^ k`, all of whose disk covers cost at least `2 ^ (1 - 1 / 2 ^ k)`. -/
theorem exists_quadratic_composition_sharp (k : ℕ) :
    ∃ qs : List ℂ[X], qs.length = k ∧ (∀ q ∈ qs, q.Monic ∧ q.natDegree = 2) ∧
      (compList qs).natDegree = 2 ^ k ∧
      ∀ s, HasDiskCover (lemniscate (compList qs)) s →
        (2 : ℝ) ^ (1 - ((2 : ℝ) ^ k)⁻¹) ≤ s := by
  have hlen : (extremal k).length = k := by simp [extremal]
  refine ⟨extremal k, hlen, extremal_spec k, ?_, fun s hs => ?_⟩
  · rw [natDegree_compList fun q hq => (extremal_spec k q hq).2, hlen]
  · exact le_of_hasDiskCover_segment (R := radius k)
      (fun x hx => abs_eval_extremal k x hx) hs

/-- The largest disk-cover cost over compositions of `k` monic quadratics is exactly
`2 ^ (1 - 1 / 2 ^ k)`. -/
theorem isGreatest_diskCost_quadratic_composition (k : ℕ) :
    IsGreatest {c | ∃ qs : List ℂ[X], qs.length = k ∧ (∀ q ∈ qs, q.Monic ∧ q.natDegree = 2) ∧
      c = diskCost (lemniscate (compList qs))} ((2 : ℝ) ^ (1 - ((2 : ℝ) ^ k)⁻¹)) := by
  have hbdd : ∀ F : Set ℂ, BddBelow {s | HasDiskCover F s} :=
    fun F => ⟨0, fun s hs => HasDiskCover.nonneg hs⟩
  have hup : ∀ qs : List ℂ[X], qs.length = k → (∀ q ∈ qs, q.Monic ∧ q.natDegree = 2) →
      HasDiskCover (lemniscate (compList qs)) ((2 : ℝ) ^ (1 - ((2 : ℝ) ^ k)⁻¹)) := by
    intro qs hl hqs
    have h := hasDiskCover_quadratic_composition hqs
    rwa [natDegree_compList fun q hq => (hqs q hq).2, hl, Nat.cast_pow, Nat.cast_ofNat] at h
  constructor
  · obtain ⟨qs, hl, hqs, _, hlow⟩ := exists_quadratic_composition_sharp k
    exact ⟨qs, hl, hqs, le_antisymm (le_csInf ⟨_, hup qs hl hqs⟩ hlow)
      (csInf_le (hbdd _) (hup qs hl hqs))⟩
  · rintro c ⟨qs, hl, hqs, rfl⟩
    exact csInf_le (hbdd _) (hup qs hl hqs)

end Erdos509QuadraticPowerMaps
