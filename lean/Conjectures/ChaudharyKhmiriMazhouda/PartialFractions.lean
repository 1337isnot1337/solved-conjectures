import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Partial fractions of a logarithmic derivative

Let `F` be entire with `F 0 ≠ 0` and `log⁺ |F z| = o(|z|²)`. Dividing out the zeros in a disk and
using the Borel–Carathéodory inequality for the quotient shows that `F'/F (z) - F'/F (0)` is the
limit, as `R → ∞`, of the sums of `m(ρ) (1/(z-ρ) + 1/ρ)` over the zeros with `|ρ| ≤ R`, and that
`(F'/F)'(z)` is the limit of the sums of `-m(ρ)/(z-ρ)²`. This replaces the genus one Hadamard
product in the written proof.
-/

namespace ChaudharyKhmiriMazhouda

open Complex Metric Set Filter Topology

/-- Multiplicity of `ρ` as a zero of `F` (it is `0` when `F ρ ≠ 0`). -/
noncomputable abbrev mult (F : ℂ → ℂ) (ρ : ℂ) : ℕ := analyticOrderNatAt F ρ

lemma order_ne_top {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a : ℂ} (ha : F a ≠ 0) (ρ : ℂ) :
    analyticOrderAt F ρ ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ a)
    (mem_univ ρ) ?_
  rw [(hF.analyticAt a).analyticOrderAt_eq_zero.2 ha]; simp

/-- One linear factor of an entire function. -/
lemma exists_linear_factor {F : ℂ → ℂ} (hF : Differentiable ℂ F) {ρ : ℂ} (hρ : F ρ = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (z - ρ) * G z := by
  refine ⟨dslope F ρ, ?_, fun z => ?_⟩
  · rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
    exact hF.differentiableOn
  · have := sub_smul_dslope F ρ z
    rw [hρ, sub_zero, smul_eq_mul] at this
    exact this.symm

lemma exists_factor_at (n : ℕ) : ∀ {F : ℂ → ℂ}, Differentiable ℂ F → ∀ {ρ : ℂ},
    analyticOrderAt F ρ = n → ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G ρ ≠ 0 ∧
      ∀ z, F z = (z - ρ) ^ n * G z := by
  induction n with
  | zero =>
    intro F hF ρ h
    exact ⟨F, hF, (hF.analyticAt ρ).analyticOrderAt_eq_zero.1 (by simpa using h), by simp⟩
  | succ n ih =>
    intro F hF ρ h
    have h0 : F ρ = 0 := (hF.analyticAt ρ).analyticOrderAt_ne_zero.1 (by rw [h]; simp)
    obtain ⟨G, hG, hFG⟩ := exists_linear_factor hF h0
    have hid : AnalyticAt ℂ (fun z : ℂ => z - ρ) ρ := by fun_prop
    have h1 : analyticOrderAt (fun z : ℂ => z - ρ) ρ = 1 := analyticOrderAt_id_sub_const_self
    have h2 : analyticOrderAt F ρ = 1 + analyticOrderAt G ρ := by
      rw [← h1, ← analyticOrderAt_mul hid (hG.analyticAt ρ)]
      congr 1; funext z; exact hFG z
    have h3 : analyticOrderAt G ρ = n := by
      rw [h] at h2
      have : (1 : ℕ∞) + analyticOrderAt G ρ = 1 + n := by rw [← h2]; push_cast; ring
      exact WithTop.add_left_cancel ENat.one_ne_top this
    obtain ⟨K, hK, hK0, hGK⟩ := ih hG h3
    exact ⟨K, hK, hK0, fun z => by rw [hFG, hGK]; ring⟩

/-- All zeros in a finite set can be divided out. -/
lemma exists_factor {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a : ℂ} (ha : F a ≠ 0)
    (S : Finset ℂ) : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ ρ ∈ S, G ρ ≠ 0) ∧
      ∀ z, F z = (∏ ρ ∈ S, (z - ρ) ^ mult F ρ) * G z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨F, hF, by simp, by simp⟩
  | insert ρ S hρ ih =>
    obtain ⟨G, hG, hG0, hFG⟩ := ih
    have hP : AnalyticAt ℂ (fun z : ℂ => ∏ σ ∈ S, (z - σ) ^ mult F σ) ρ :=
      (Differentiable.fun_finsetProd (fun σ _ => by fun_prop)).analyticAt ρ
    have hP0 : ∏ σ ∈ S, (ρ - σ) ^ mult F σ ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun σ hσ =>
        pow_ne_zero _ (sub_ne_zero.2 fun h => hρ (h ▸ hσ))
    have h1 : analyticOrderAt F ρ = analyticOrderAt G ρ := by
      have : analyticOrderAt F ρ = analyticOrderAt
          ((fun z : ℂ => ∏ σ ∈ S, (z - σ) ^ mult F σ) * G) ρ := by
        congr 1; funext z; exact hFG z
      rw [this, analyticOrderAt_mul hP (hG.analyticAt ρ),
        hP.analyticOrderAt_eq_zero.2 hP0, zero_add]
    have h2 : analyticOrderAt G ρ = (mult F ρ : ℕ) := by
      rw [← h1, Nat.cast_analyticOrderNatAt (order_ne_top hF ha ρ)]
    obtain ⟨K, hK, hK0, hGK⟩ := exists_factor_at _ hG h2
    refine ⟨K, hK, ?_, fun z => ?_⟩
    · intro σ hσ
      rcases Finset.mem_insert.1 hσ with rfl | h
      · exact hK0
      · intro h0
        exact hG0 σ h (by rw [hGK, h0, mul_zero])
    · rw [Finset.prod_insert hρ, hFG, hGK]; ring

/-- A zero-free function on a disk has a logarithm there. -/
lemma exists_log_on_ball {G : ℂ → ℂ} (hG : Differentiable ℂ G) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ z ∈ ball (0 : ℂ) R, G z ≠ 0) :
    ∃ h : ℂ → ℂ, h 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) R, HasDerivAt h (logDeriv G z) z) ∧
      ∀ z ∈ ball (0 : ℂ) R, G z = G 0 * exp (h z) := by
  have hd : DifferentiableOn ℂ (logDeriv G) (ball 0 R) := by
    have h1 : Differentiable ℂ (deriv G) := by
      intro z; exact ((hG.analyticAt z).deriv).differentiableAt
    exact h1.differentiableOn.div hG.differentiableOn h0
  obtain ⟨h, hh0, hh⟩ := hd.isExactOn_ball.with_val_at 0 0
  refine ⟨h, hh0, hh, ?_⟩
  have hc : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt (fun z => G z * exp (-h z)) 0 z := by
    intro z hz
    have := (hG z).hasDerivAt.mul ((hh z hz).neg.cexp)
    refine this.congr_deriv ?_
    rw [logDeriv_apply]; field_simp [h0 z hz]; ring
  intro z hz
  have := (convex_ball (0 : ℂ) R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (f := fun z => G z * exp (-h z))
    (fun w hw => (hc w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hw) (hc w hw).differentiableAt]
      simpa using (hc w hw).hasFDerivAt.fderiv) hz (mem_ball_self hR)
  simp only [hh0, neg_zero, exp_zero, mul_one] at this
  rw [← this, mul_assoc, ← exp_add]; simp

/-- The quantitative form at one radius. -/
lemma logDeriv_near {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) {R A : ℝ} (hR : 0 < R)
    (hA : 0 < A) (hb : ∀ z : ℂ, ‖z‖ = 3 * R → ‖F z‖ ≤ ‖F 0‖ * Real.exp A) (S : Finset ℂ)
    (hS : ∀ ρ, ρ ∈ S ↔ F ρ = 0 ∧ ‖ρ‖ ≤ R) :
    ∃ u : ℂ → ℂ, (∀ z, ‖z‖ < R → F z ≠ 0 →
        logDeriv F z = ∑ ρ ∈ S, (mult F ρ : ℂ) / (z - ρ) + u z) ∧
      (∀ z, ‖z‖ < R → DifferentiableAt ℂ u z) ∧
      ∀ z, ‖z‖ ≤ R / 4 → ‖deriv u z‖ ≤ 64 * A / R ^ 2 := by
  obtain ⟨G, hG, hGS, hFG⟩ := exists_factor hF h0 S
  have hGne : ∀ z ∈ ball (0 : ℂ) R, G z ≠ 0 := by
    intro z hz h
    have hz' : ‖z‖ < R := by simpa using hz
    exact hGS z ((hS z).2 ⟨by rw [hFG, h, mul_zero], hz'.le⟩) h
  have hG0 : G 0 ≠ 0 := hGne 0 (mem_ball_self hR)
  -- the quotient is bounded on the large circle, hence in the disk
  have hsph : ∀ z ∈ frontier (ball (0 : ℂ) (3 * R)), ‖G z‖ ≤ ‖G 0‖ * Real.exp A := by
    intro z hz
    rw [frontier_ball _ (by positivity)] at hz
    have hz' : ‖z‖ = 3 * R := by simpa using hz
    have h1 := hb z hz'
    have h2 : ‖∏ ρ ∈ S, ((0 : ℂ) - ρ) ^ mult F ρ‖ ≤ ‖∏ ρ ∈ S, (z - ρ) ^ mult F ρ‖ := by
      rw [norm_prod, norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ρ hρ => ?_
      rw [norm_pow, norm_pow]
      have h3 := ((hS ρ).1 hρ).2
      have h4 := norm_sub_norm_le z ρ
      gcongr
      rw [zero_sub, norm_neg]; linarith
    have hP : 0 < ‖∏ ρ ∈ S, ((0 : ℂ) - ρ) ^ mult F ρ‖ := by
      rw [norm_pos_iff]; intro h; apply h0; rw [hFG, h, zero_mul]
    rw [hFG z, hFG 0, norm_mul, norm_mul] at h1
    have h5 : ‖∏ ρ ∈ S, ((0 : ℂ) - ρ) ^ mult F ρ‖ * ‖G z‖ ≤
        ‖∏ ρ ∈ S, ((0 : ℂ) - ρ) ^ mult F ρ‖ * (‖G 0‖ * Real.exp A) := by
      calc _ ≤ ‖∏ ρ ∈ S, (z - ρ) ^ mult F ρ‖ * ‖G z‖ := by gcongr
        _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 hP
  have hGb : ∀ z ∈ ball (0 : ℂ) R, ‖G z‖ ≤ ‖G 0‖ * Real.exp A := by
    intro z hz
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG.diffContOnCl hsph ?_
    exact subset_closure (ball_subset_ball (by linarith) hz)
  obtain ⟨h, hh0, hh, hGh⟩ := exists_log_on_ball hG hR hGne
  have hre : MapsTo h (ball 0 R) {z | z.re ≤ A} := by
    intro z hz
    have h1 := hGb z hz
    rw [hGh z hz, norm_mul, norm_exp] at h1
    exact Real.exp_le_exp.1 (le_of_mul_le_mul_left h1 (norm_pos_iff.2 hG0))
  have hhd : DifferentiableOn ℂ h (ball 0 R) := fun z hz =>
    (hh z hz).differentiableAt.differentiableWithinAt
  have hhb : ∀ z : ℂ, ‖z‖ ≤ R / 2 → ‖h z‖ ≤ 2 * A := by
    intro z hz
    have h1 := borelCaratheodory_zero hA hhd hre hR (z := z) (by simp; linarith) hh0
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hud : DifferentiableOn ℂ (logDeriv G) (ball 0 R) := by
    have h1 : Differentiable ℂ (deriv G) := fun z =>
      ((hG.analyticAt z).deriv).differentiableAt
    exact h1.differentiableOn.div hG.differentiableOn hGne
  refine ⟨logDeriv G, ?_, ?_, ?_⟩
  · intro z hz hFz
    have hz' : z ∈ ball (0 : ℂ) R := by simpa using hz
    have hne : ∀ ρ ∈ S, (z - ρ) ^ mult F ρ ≠ 0 := by
      intro ρ hρ
      refine pow_ne_zero _ (sub_ne_zero.2 ?_)
      rintro rfl; exact hFz ((hS _).1 hρ).1
    have e : F = fun z => (∏ ρ ∈ S, (z - ρ) ^ mult F ρ) * G z := funext hFG
    have hPd : Differentiable ℂ (fun z : ℂ => ∏ σ ∈ S, (z - σ) ^ mult F σ) :=
      Differentiable.fun_finsetProd (fun σ _ => by fun_prop)
    have e1 : logDeriv F z = logDeriv (fun z => (∏ ρ ∈ S, (z - ρ) ^ mult F ρ) * G z) z :=
      congrArg (fun f => logDeriv f z) e
    rw [e1, logDeriv_fun_mul z (Finset.prod_ne_zero_iff.2 hne) (hGne z hz') (hPd z) (hG z)]
    congr 1
    rw [logDeriv_fun_prod (f := fun ρ (z : ℂ) => (z - ρ) ^ mult F ρ) hne (fun i _ => by fun_prop)]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply]
    simp [div_eq_mul_inv]
  · intro z hz
    exact hud.differentiableAt (isOpen_ball.mem_nhds (by simpa using hz))
  · intro z hz
    have hsub : closedBall z (R / 4) ⊆ closedBall (0 : ℂ) (R / 2) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_closedBall_zero_iff]
      have := norm_sub_norm_le w z
      linarith
    have hsub2 : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
    have hdc : DiffContOnCl ℂ h (ball z (R / 4)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by positivity)]
      exact hhd.mono (hsub.trans hsub2)
    have h1 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity) hdc
      (fun w hw => hhb w (by simpa using hsub (sphere_subset_closedBall hw)))
    have h2 : iteratedDeriv 2 h z = deriv (logDeriv G) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      apply Filter.EventuallyEq.deriv_eq
      have : z ∈ ball (0 : ℂ) R := by simp; linarith
      filter_upwards [isOpen_ball.mem_nhds this] with w hw using (hh w hw).deriv
    rw [h2] at h1
    refine h1.trans (le_of_eq ?_)
    simp; field_simp; norm_num

/-- The zeros in a closed disk form a finite set. -/
lemma finite_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a : ℂ} (ha : F a ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) : {ρ | F ρ = 0 ∧ ρ ∈ K}.Finite := by
  have han : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  have h1 : F ⁻¹' {0}ᶜ ∈ codiscrete ℂ := han.preimage_zero_mem_codiscrete ha
  have h2 : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF.continuous
  have h3 : IsDiscrete (F ⁻¹' {0}) := by
    have := mem_codiscrete'.1 h1
    simpa [preimage_compl] using this.2
  have h4 : (K ∩ F ⁻¹' {0}).Finite :=
    (hK.inter_right h2).finite (h3.mono inter_subset_right)
  refine h4.subset fun ρ hρ => ⟨hρ.2, hρ.1⟩

/-- Growth hypothesis: `log⁺ |F z| = o(|z|²)`. -/
def SubGaussian (F : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖F z‖ ≤ Real.exp (ε * ‖z‖ ^ 2)

/-- The zeros of `F` of modulus at most `R`. -/
noncomputable def diskZeros (F : ℂ → ℂ) (R : ℝ) : Finset ℂ :=
  open scoped Classical in
  if h : {ρ | F ρ = 0 ∧ ρ ∈ closedBall (0 : ℂ) R}.Finite then h.toFinset else ∅

lemma mem_diskZeros {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a : ℂ} (ha : F a ≠ 0) {R : ℝ} {ρ : ℂ} :
    ρ ∈ diskZeros F R ↔ F ρ = 0 ∧ ‖ρ‖ ≤ R := by
  rw [diskZeros, dite_eq_left (finite_zeros hF ha (isCompact_closedBall 0 R))]; simp

lemma eventually_near {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (hg : SubGaussian F)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ R : ℝ in atTop,
    ∃ u : ℂ → ℂ, (∀ z, ‖z‖ < R → F z ≠ 0 →
        logDeriv F z = ∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) / (z - ρ) + u z) ∧
      (∀ z, ‖z‖ < R → DifferentiableAt ℂ u z) ∧
      ∀ z, ‖z‖ ≤ R / 4 → ‖deriv u z‖ ≤ ε := by
  have hε' : 0 < ε / 1200 := by positivity
  obtain ⟨R₀, hR₀⟩ := hg (ε / 1200) hε'
  set c : ℝ := |Real.log ‖F 0‖| with hc
  have hc0 : 0 ≤ c := abs_nonneg _
  have h1 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
  have h2 : ∀ᶠ R : ℝ in atTop, R₀ ≤ R := eventually_ge_atTop R₀
  have h3 : ∀ᶠ R : ℝ in atTop, 1200 * c / ε ≤ R := eventually_ge_atTop _
  filter_upwards [h1, h2, h3] with R hR1 hR2 hR3
  have hRp : 0 < R := by linarith
  rw [div_le_iff₀ hε] at hR3
  set A := ε / 1200 * (3 * R) ^ 2 + c with hAdef
  have hA : 0 < A := by positivity
  obtain ⟨u, hu1, hu2, hu3⟩ := logDeriv_near hF h0 hRp hA (fun z hz => by
    refine (hR₀ z (by rw [hz]; linarith)).trans ?_
    have hp : 0 < ‖F 0‖ := norm_pos_iff.2 h0
    rw [show ‖F 0‖ * Real.exp A = Real.exp (Real.log ‖F 0‖ + A) from by
      rw [Real.exp_add (Real.log ‖F 0‖), Real.exp_log hp], hz]
    apply Real.exp_le_exp.2
    have := neg_abs_le (Real.log ‖F 0‖)
    rw [hAdef]; linarith) (diskZeros F R) (fun ρ => mem_diskZeros hF h0)
  refine ⟨u, hu1, hu2, fun z hz => (hu3 z hz).trans ?_⟩
  rw [div_le_iff₀ (by positivity), hAdef]
  nlinarith [mul_le_mul_of_nonneg_left hR1 (mul_pos hε hRp).le]

/-- First difference of the logarithmic derivative as a limit over zeros. -/
theorem tendsto_sum_first {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0)
    (hg : SubGaussian F) {z : ℂ} (hz : F z ≠ 0) :
    Tendsto (fun R : ℝ => ∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)) atTop
      (𝓝 (logDeriv F z - logDeriv F 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (2 * (‖z‖ + 1)) := by positivity
  filter_upwards [eventually_near hF h0 hg hε', eventually_gt_atTop (4 * ‖z‖),
    eventually_gt_atTop 0] with R ⟨u, hu1, hu2, hu3⟩ hR hR0
  have hzR : ‖z‖ < R := by nlinarith [norm_nonneg z]
  have h1 := hu1 z hzR hz
  have h2 := hu1 0 (by simpa using hR0) h0
  have h3 : ‖u z - u 0‖ ≤ ε / (2 * (‖z‖ + 1)) * ‖z - 0‖ := by
    refine (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le (f := u)
      (fun w hw => hu2 w ?_) (fun w hw => hu3 w ?_) (by simp) (by simp)
    · have : ‖w‖ ≤ ‖z‖ := by simpa using hw
      linarith
    · have : ‖w‖ ≤ ‖z‖ := by simpa using hw
      linarith
  rw [dist_eq_norm, h1, h2]
  have e : ∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) -
      (∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) / (z - ρ) + u z -
        (∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) / (0 - ρ) + u 0)) = -(u z - u 0) := by
    have : ∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) =
        ∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) / (z - ρ) -
          ∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) / (0 - ρ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [zero_sub, div_neg]; ring
    rw [this]; ring
  rw [e, norm_neg]
  refine h3.trans_lt ?_
  rw [sub_zero, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg z]

/-- Derivative of the logarithmic derivative as a limit over zeros. -/
theorem tendsto_sum_second {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0)
    (hg : SubGaussian F) {z : ℂ} (hz : F z ≠ 0) :
    Tendsto (fun R : ℝ => ∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) * (1 / (z - ρ) ^ 2)) atTop
      (𝓝 (-deriv (logDeriv F) z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_near hF h0 hg (half_pos hε), eventually_gt_atTop (4 * ‖z‖),
    eventually_gt_atTop 0] with R ⟨u, hu1, hu2, hu3⟩ hR hR0
  have hzR : ‖z‖ < R := by nlinarith [norm_nonneg z]
  have hev : logDeriv F =ᶠ[𝓝 z] fun w => ∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) / (w - ρ) + u w := by
    filter_upwards [hF.continuous.continuousAt.eventually_ne hz,
      (continuous_norm.continuousAt (x := z)).eventually_lt_const hzR] with w hw1 hw2
    exact hu1 w hw2 hw1
  have hd : HasDerivAt (fun w => ∑ ρ ∈ diskZeros F R, (mult F ρ : ℂ) / (w - ρ) + u w)
      (∑ ρ ∈ diskZeros F R, -((mult F ρ : ℂ) * (1 / (z - ρ) ^ 2)) + deriv u z) z := by
    refine HasDerivAt.add (HasDerivAt.fun_sum fun ρ hρ => ?_) (hu2 z hzR).hasDerivAt
    have hne : z - ρ ≠ 0 := sub_ne_zero.2 (by
      rintro rfl; exact hz ((mem_diskZeros hF h0).1 hρ).1)
    have := (hasDerivAt_const z (mult F ρ : ℂ)).div ((hasDerivAt_id z).sub_const ρ) hne
    refine this.congr_deriv ?_
    simp; ring
  rw [hev.deriv_eq, hd.deriv, dist_eq_norm, Finset.sum_neg_distrib]
  have h3 := hu3 z (by linarith)
  have e : ∀ a b : ℂ, a - -(-a + b) = b := fun a b => by ring
  rw [e]; linarith

end ChaudharyKhmiriMazhouda
