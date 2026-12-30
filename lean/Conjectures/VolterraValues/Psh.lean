import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Conjectures.VolterraValues.Defs

/-!
# Subharmonic and plurisubharmonic functions

Rules for the functions of `Defs`: a continuous function on the circle is nearly the real part of
an entire function, suprema and decreasing limits, `log ‖f‖`, the passage from small discs to all
discs in the plane, and the fact that a subharmonic function on a connected set which is `-∞` on a
nonempty open set is `-∞` everywhere.
-/

open Set Metric Real Filter Topology Complex

namespace VolterraValues

/-! ### Continuous functions on the circle -/

lemma exists_entire_near {φ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ ζ ∈ sphere (0 : ℂ) 1, |(f ζ).re - φ ζ| ≤ ε := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  -- every trigonometric polynomial is `f₁ + conj f₂`
  have key : ∀ g ∈ Submodule.span ℂ (range (@fourier (2 * π))), ∃ f₁ f₂ : ℂ → ℂ,
      Differentiable ℂ f₁ ∧ Differentiable ℂ f₂ ∧ ∀ θ : ℝ,
        g (θ : AddCircle (2 * π)) = f₁ (cexp (θ * I)) + (starRingEnd ℂ) (f₂ (cexp (θ * I))) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      have hfour : ∀ θ : ℝ, fourier n (θ : AddCircle (2 * π)) = cexp (n * (θ * I)) := by
        intro θ
        rw [fourier_coe_apply]
        congr 1
        push_cast
        have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
        field_simp
      rcases n with m | m
      · refine ⟨fun z => z ^ m, 0, by fun_prop, by fun_prop, fun θ => ?_⟩
        rw [hfour]
        simp [← Complex.exp_nat_mul]
      · refine ⟨0, fun z => z ^ (m + 1), by fun_prop, by fun_prop, fun θ => ?_⟩
        rw [hfour]
        simp only [Pi.zero_apply, zero_add, ← Complex.exp_nat_mul, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        push_cast [Int.negSucc_eq]
        ring
    | zero => exact ⟨0, 0, by fun_prop, by fun_prop, fun θ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨f₁, f₂, h₁, h₂, h⟩ := hx
      obtain ⟨g₁, g₂, k₁, k₂, k⟩ := hy
      refine ⟨f₁ + g₁, f₂ + g₂, h₁.add k₁, h₂.add k₂, fun θ => ?_⟩
      simp only [ContinuousMap.add_apply, h, k, Pi.add_apply, map_add]
      ring
    | smul c x _ hx =>
      obtain ⟨f₁, f₂, h₁, h₂, h⟩ := hx
      refine ⟨fun z => c * f₁ z, fun z => (starRingEnd ℂ) c * f₂ z, h₁.const_mul _,
        h₂.const_mul _, fun θ => ?_⟩
      simp only [ContinuousMap.smul_apply, h, map_mul, smul_eq_mul, Complex.conj_conj]
      ring
  -- the function on the circle
  have hmem : ∀ θ : ℝ, cexp (θ * I) ∈ sphere (0 : ℂ) 1 := fun θ => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hcont : Continuous fun θ : ℝ => (φ (cexp (θ * I)) : ℂ) :=
    Complex.continuous_ofReal.comp (hφ.comp_continuous (by fun_prop) hmem)
  have hper : Function.Periodic (fun θ : ℝ => (φ (cexp (θ * I)) : ℂ)) (2 * π) := by
    intro θ
    simp only
    congr 2
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  let G : C(AddCircle (2 * π), ℂ) := ⟨hper.lift, by
    refine continuous_coinduced_dom.2 ?_
    exact hcont⟩
  have hG : G ∈ (Submodule.span ℂ (range (@fourier (2 * π)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hgG⟩ := Metric.mem_closure_iff.1 hG ε hε
  obtain ⟨f₁, f₂, h₁, h₂, h⟩ := key g hg
  refine ⟨f₁ + f₂, h₁.add h₂, fun ζ hζ => ?_⟩
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, cexp (θ * I) = ζ := by
    refine ⟨Complex.arg ζ, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [mem_sphere_zero_iff_norm.1 hζ, Complex.ofReal_one, one_mul] at this
  have h3 : ‖G (θ : AddCircle (2 * π)) - g (θ : AddCircle (2 * π))‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist _).trans hgG.le
  have h4 : G (θ : AddCircle (2 * π)) = (φ (cexp (θ * I)) : ℂ) := rfl
  rw [h4, h] at h3
  have h5 := (Complex.abs_re_le_norm _).trans h3
  rw [abs_sub_comm]
  simpa using h5

lemma circleAverage_re {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) (r : ℝ) :
    circleAverage (fun z => (f z).re) c r = (f c).re := by
  have h := Complex.reCLM.circleAverage_comp_comm (f := f) (c := c) (R := r)
    (hf.continuous.continuousOn.circleIntegrable')
  have h2 : circleAverage f c r = f c := hf.diffContOnCl.circleAverage
  rw [h2] at h
  exact h

lemma le_circleAverage {φ ψ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1))
    (hψ : ContinuousOn ψ (sphere 0 1)) (h : ∀ ζ ∈ sphere (0 : ℂ) 1, φ ζ ≤ ψ ζ) :
    circleAverage φ 0 1 ≤ circleAverage ψ 0 1 :=
  circleAverage_mono (hφ.circleIntegrable zero_le_one) (hψ.circleIntegrable zero_le_one)
    (by simpa using h)

lemma circleAverage_add_const {φ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1)) (c : ℝ) :
    circleAverage (fun ζ => φ ζ + c) 0 1 = circleAverage φ 0 1 + c := by
  rw [circleAverage_fun_add (hφ.circleIntegrable zero_le_one)
    (continuousOn_const.circleIntegrable zero_le_one), circleAverage_const]

/-- For the sub-mean value inequality it is enough to compare with real parts of entire functions,
with an arbitrarily small error. -/
lemma le_circleAverage_of_entire {x : EReal} {φ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1))
    (h : ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ ζ ∈ sphere (0 : ℂ) 1, φ ζ ≤ (f ζ).re) →
      x ≤ ((f 0).re : ℝ)) : x ≤ (circleAverage φ 0 1 : ℝ) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun y hy => ?_
  have hy' : circleAverage φ 0 1 < y := by exact_mod_cast hy
  obtain ⟨f, hf, hfφ⟩ := exists_entire_near hφ (ε := (y - circleAverage φ 0 1) / 2) (by linarith)
  set ε := (y - circleAverage φ 0 1) / 2 with hε
  have h1 := h (fun z => f z + (ε : ℂ)) (hf.add_const _) fun ζ hζ => by
    have := abs_le.1 (hfφ ζ hζ)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [this.1]
  refine h1.trans ?_
  have h2 : (f 0).re ≤ circleAverage φ 0 1 + ε := by
    rw [← circleAverage_re hf 0 1, ← circleAverage_add_const hφ]
    refine le_circleAverage (Complex.continuous_re.comp hf.continuous).continuousOn
      (hφ.add continuousOn_const) fun ζ hζ => ?_
    linarith [(abs_le.1 (hfφ ζ hζ)).2]
  have : (f 0 + (ε : ℂ)).re ≤ y := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  exact_mod_cast this

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {Ω Ω' : Set E}

lemma PSH.mono {v : E → EReal} (h : PSH v Ω) (hs : Ω' ⊆ Ω) : PSH v Ω' :=
  ⟨h.1.mono hs, fun z hz => h.2.1 z (hs hz), fun a b hab => h.2.2 a b fun ζ hζ => hs (hab ζ hζ)⟩

lemma PSH.congr {v w : E → EReal} (h : PSH v Ω) (hs : ∀ z ∈ Ω, v z = w z) : PSH w Ω := by
  refine ⟨fun z hz y hy => ?_, fun z hz => hs z hz ▸ h.2.1 z hz, fun a b hab φ hφ hle => ?_⟩
  · have h1 := h.1 z hz y (by beta_reduce; rw [hs z hz]; exact hy)
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hxΩ
    rw [← hs x hxΩ]
    exact hx
  have ha : a ∈ Ω := by simpa using hab 0 (by simp)
  rw [← hs a ha]
  exact h.2.2 a b hab φ hφ fun ζ hζ => by
    rw [hs _ (hab ζ (sphere_subset_closedBall hζ))]; exact hle ζ hζ

lemma mem_of_disc {a b : E} (h : ∀ ζ ∈ closedBall (0 : ℂ) 1, a + ζ • b ∈ Ω) : a ∈ Ω := by
  simpa using h 0 (by simp)

/-- Composition with a complex affine map. -/
lemma PSH.comp_affine {v : F → EReal} {Ω : Set F} (h : PSH v Ω) (L : E →L[ℂ] F) (w : F) :
    PSH (fun z => v (L z + w)) {z | L z + w ∈ Ω} := by
  refine ⟨h.1.comp (by fun_prop) fun z hz => hz, fun z hz => h.2.1 _ hz,
    fun a b hab φ hφ hle => ?_⟩
  have e : ∀ ζ : ℂ, L (a + ζ • b) + w = (L a + w) + ζ • L b := fun ζ => by
    rw [map_add, map_smul]; abel
  refine h.2.2 (L a + w) (L b) (fun ζ hζ => ?_) φ hφ fun ζ hζ => ?_
  · rw [← e]; exact hab ζ hζ
  · rw [← e]; exact hle ζ hζ

lemma PSH.sup {v w : E → EReal} (hv : PSH v Ω) (hw : PSH w Ω) : PSH (fun z => v z ⊔ w z) Ω := by
  refine ⟨hv.1.sup hw.1, fun z hz => max_lt (hv.2.1 z hz) (hw.2.1 z hz),
    fun a b hab φ hφ hle => max_le ?_ ?_⟩
  · exact hv.2.2 a b hab φ hφ fun ζ hζ => (le_max_left _ _).trans (hle ζ hζ)
  · exact hw.2.2 a b hab φ hφ fun ζ hζ => (le_max_right _ _).trans (hle ζ hζ)

lemma continuousOn_disc {f : E → ℝ} (hf : ContinuousOn f Ω) {a b : E}
    (hab : ∀ ζ ∈ closedBall (0 : ℂ) 1, a + ζ • b ∈ Ω) :
    ContinuousOn (fun ζ : ℂ => f (a + ζ • b)) (sphere 0 1) :=
  hf.comp (by fun_prop) fun ζ hζ => hab ζ (sphere_subset_closedBall hζ)

/-- A continuous real function satisfies the definition if it satisfies the sub-mean value
inequality. -/
lemma psh_of_continuous {f : E → ℝ} (hf : ContinuousOn f Ω)
    (h : ∀ a b : E, (∀ ζ ∈ closedBall (0 : ℂ) 1, a + ζ • b ∈ Ω) →
      f a ≤ circleAverage (fun ζ : ℂ => f (a + ζ • b)) 0 1) :
    PSH (fun z => (f z : EReal)) Ω := by
  refine ⟨?_, fun z _ => EReal.coe_lt_top _, fun a b hab φ hφ hle => ?_⟩
  · exact (continuous_coe_real_ereal.comp_continuousOn hf).upperSemicontinuousOn
  · refine EReal.coe_le_coe_iff.2 <| (h a b hab).trans (le_circleAverage (continuousOn_disc hf hab) hφ
      fun ζ hζ => EReal.coe_le_coe_iff.1 (hle ζ hζ))

lemma PSH.le_average {f : E → ℝ} (h : PSH (fun z => (f z : EReal)) Ω) (hf : ContinuousOn f Ω)
    {a b : E} (hab : ∀ ζ ∈ closedBall (0 : ℂ) 1, a + ζ • b ∈ Ω) :
    f a ≤ circleAverage (fun ζ : ℂ => f (a + ζ • b)) 0 1 := by
  exact EReal.coe_le_coe_iff.1
    (h.2.2 a b hab _ (continuousOn_disc hf hab) fun ζ _ => le_rfl)

/-- The sum of a plurisubharmonic function and a continuous real one. -/
lemma PSH.add_continuous {v : E → EReal} {f : E → ℝ} (hv : PSH v Ω)
    (h : PSH (fun z => (f z : EReal)) Ω) (hf : ContinuousOn f Ω) :
    PSH (fun z => v z + f z) Ω := by
  refine ⟨?_, fun z hz => EReal.add_lt_top (hv.2.1 z hz).ne (EReal.coe_ne_top _),
    fun a b hab φ hφ hle => ?_⟩
  · refine UpperSemicontinuousOn.add' hv.1
      (continuous_coe_real_ereal.comp_continuousOn hf).upperSemicontinuousOn fun z _ => ?_
    exact EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  · have hc := continuousOn_disc hf hab
    have h1 := hv.2.2 a b hab (fun ζ => φ ζ - f (a + ζ • b)) (hφ.sub hc) fun ζ hζ => by
      rw [EReal.coe_sub]
      exact EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
        |>.2 (hle ζ hζ)
    rw [circleAverage_fun_sub (hφ.circleIntegrable zero_le_one) (hc.circleIntegrable zero_le_one),
      EReal.coe_sub] at h1
    have h2 := (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).1 h1
    exact (add_le_add_right (by exact_mod_cast h.le_average hf hab) _).trans h2

/-- Multiplication by a positive constant. -/
lemma PSH.const_mul {v : E → EReal} (hv : PSH v Ω) {c : ℝ} (hc : 0 < c) :
    PSH (fun z => (c : EReal) * v z) Ω := by
  have hc' : (0 : EReal) < c := by exact_mod_cast hc
  have hmono : Monotone fun x : EReal => (c : EReal) * x := fun x y h =>
    mul_le_mul_of_nonneg_left h hc'.le
  refine ⟨?_, fun z hz => ?_, fun a b hab φ hφ hle => ?_⟩
  · exact Continuous.comp_upperSemicontinuousOn
      (continuous_iff_continuousAt.2 fun x =>
      (EReal.continuousAt_mul (p := ((c : EReal), x)) (Or.inl hc'.ne') (Or.inl hc'.ne')
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).comp
        (f := fun x : EReal => ((c : EReal), x)) (by fun_prop)) hv.1 hmono
  · have h := hv.2.1 z hz
    beta_reduce
    induction hx : v z with
    | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact bot_lt_top
    | coe x => rw [← EReal.coe_mul]; exact EReal.coe_lt_top _
    | top => exact absurd hx h.ne
  · have hiff : ∀ (x : EReal) (y : ℝ), (c : EReal) * x ≤ y ↔ x ≤ ((c⁻¹ * y : ℝ) : EReal) := by
      intro x y
      rw [mul_comm, ← EReal.le_div_iff_mul_le hc' (EReal.coe_ne_top _), ← EReal.coe_div,
        div_eq_inv_mul]
    have h1 := hv.2.2 a b hab (fun ζ => c⁻¹ * φ ζ) (by fun_prop) fun ζ hζ =>
      (hiff _ _).1 (hle ζ hζ)
    rw [hiff]
    have h2 : circleAverage (fun ζ => c⁻¹ * φ ζ) 0 1 = c⁻¹ * circleAverage φ 0 1 :=
      circleAverage_fun_smul (a := c⁻¹)
    rwa [h2] at h1

/-- The infimum of a decreasing sequence. -/
lemma psh_iInf {v : ℕ → E → EReal} (hv : ∀ n, PSH (v n) Ω) (hanti : ∀ z, Antitone fun n => v n z) :
    PSH (fun z => ⨅ n, v n z) Ω := by
  refine ⟨upperSemicontinuousOn_iInf fun n => (hv n).1,
    fun z hz => (iInf_le _ 0).trans_lt ((hv 0).2.1 z hz), fun a b hab φ hφ hle => ?_⟩
  refine EReal.le_of_forall_lt_iff_le.1 fun y hy => ?_
  have hy' : circleAverage φ 0 1 < y := by exact_mod_cast hy
  set ε := y - circleAverage φ 0 1 with hε
  have hεpos : 0 < ε := by linarith
  have hmaps : MapsTo (fun ζ : ℂ => a + ζ • b) (sphere 0 1) Ω :=
    fun ζ hζ => hab ζ (sphere_subset_closedBall hζ)
  -- by compactness one index works on the whole circle
  have : ∃ n, ∀ ζ ∈ sphere (0 : ℂ) 1, v n (a + ζ • b) ≤ ((φ ζ + ε : ℝ) : EReal) := by
    by_contra hcon
    push Not at hcon
    choose ζ hζ hlt using hcon
    obtain ⟨ζ₀, hζ₀, g, hg, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hζ
    have h1 : (⨅ n, v n (a + ζ₀ • b)) < ((φ ζ₀ + ε / 2 : ℝ) : EReal) :=
      (hle ζ₀ hζ₀).trans_lt (by exact_mod_cast (by linarith : φ ζ₀ < φ ζ₀ + ε / 2))
    obtain ⟨m, hm⟩ := iInf_lt_iff.1 h1
    have husc : UpperSemicontinuousOn (fun ζ : ℂ => v m (a + ζ • b)) (sphere 0 1) :=
      (hv m).1.comp (by fun_prop) hmaps
    have hl : Tendsto (ζ ∘ g) atTop (𝓝[sphere 0 1] ζ₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hζ _⟩
    have e1 := hl.eventually (husc ζ₀ hζ₀ _ hm)
    have e2 := (hφ ζ₀ hζ₀).tendsto.comp hl |>.eventually_const_lt
      (by linarith : φ ζ₀ - ε / 2 < φ ζ₀)
    obtain ⟨n, h2, h3, h4⟩ := (e1.and (e2.and (eventually_ge_atTop m))).exists
    have h5 := hlt (g n)
    have h6 : v (g n) (a + ζ (g n) • b) ≤ v m (a + ζ (g n) • b) :=
      hanti _ (h4.trans (hg.id_le n))
    have h7 : ((φ (ζ (g n)) + ε : ℝ) : EReal) < ((φ ζ₀ + ε / 2 : ℝ) : EReal) :=
      h5.trans (h6.trans_lt h2)
    have h8 : φ (ζ (g n)) + ε < φ ζ₀ + ε / 2 := by exact_mod_cast h7
    simp only [Function.comp_apply] at h3
    linarith
  obtain ⟨n, hn⟩ := this
  have h1 := (hv n).2.2 a b hab (fun ζ => φ ζ + ε) (hφ.add continuousOn_const) hn
  rw [circleAverage_add_const hφ] at h1
  refine (iInf_le _ n).trans (h1.trans ?_)
  exact_mod_cast (by linarith : circleAverage φ 0 1 + ε ≤ y)

omit [NormedSpace ℂ F] in
lemma log_enorm_le_iff {x : F} {y : ℝ} : ENNReal.log ‖x‖ₑ ≤ (y : EReal) ↔ ‖x‖ ≤ Real.exp y := by
  rw [← ENNReal.logOrderIso_apply, ← OrderIso.le_symm_apply, ENNReal.logOrderIso_symm,
    EReal.expOrderIso_apply, EReal.exp_coe, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos y).le]

/-- `log ‖f‖` is plurisubharmonic (or `-∞`) for holomorphic `f` with values in a normed space. -/
lemma psh_log_norm {f : E → F} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    PSH (fun z => ENNReal.log ‖f z‖ₑ) Ω := by
  refine ⟨?_, fun z _ => ?_, fun a b hab φ hφ hle => ?_⟩
  · exact (ENNReal.continuous_log.comp_continuousOn hf.continuousOn.enorm).upperSemicontinuousOn
  · rw [ENNReal.log_lt_top_iff]; exact enorm_lt_top
  refine le_circleAverage_of_entire hφ fun p hp hφp => ?_
  have hg : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      DifferentiableAt ℂ (fun ζ : ℂ => cexp (-p ζ) • f (a + ζ • b)) ζ := by
    intro ζ hζ
    have h1 : DifferentiableAt ℂ (fun ζ : ℂ => f (a + ζ • b)) ζ :=
      ((hf _ (hab ζ hζ)).differentiableAt (hΩ.mem_nhds (hab ζ hζ))).comp ζ (by fun_prop)
    exact ((hp.neg ζ).cexp).smul h1
  have hmax : ‖cexp (-p 0) • f (a + (0 : ℂ) • b)‖ ≤ 1 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
      (f := fun ζ : ℂ => cexp (-p ζ) • f (a + ζ • b)) ?_ (fun ζ hζ => ?_)
      (subset_closure (by simp))
    · refine DifferentiableOn.diffContOnCl fun ζ hζ => ?_
      rw [closure_ball _ one_ne_zero] at hζ
      exact (hg ζ hζ).differentiableWithinAt
    · rw [frontier_ball _ one_ne_zero] at hζ
      have h2 := (hle ζ hζ).trans (EReal.coe_le_coe_iff.2 (hφp ζ hζ))
      rw [norm_smul, Complex.norm_exp, Complex.neg_re, Real.exp_neg]
      rw [inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      exact log_enorm_le_iff.1 h2
  rw [norm_smul, Complex.norm_exp, Complex.neg_re, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_one, zero_smul, add_zero] at hmax
  exact log_enorm_le_iff.2 hmax

end General

/-! ### The plane -/

/-- A function that satisfies the sub-mean value inequality on small discs is subharmonic. The
proof compares it with `Re f - η |ζ|²` for entire `f`. -/
theorem psh_of_local {s : ℂ → EReal} {U : Set ℂ} (husc : UpperSemicontinuousOn s U)
    (htop : ∀ z ∈ U, s z < ⊤)
    (hloc : ∀ c ∈ U, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ f : ℂ → ℝ, Continuous f →
      (∀ z ∈ sphere c r, s z ≤ f z) → s c ≤ (circleAverage f c r : ℝ)) : PSH s U := by
  refine ⟨husc, htop, fun a b hab φ hφ hle => ?_⟩
  refine le_circleAverage_of_entire hφ fun f hf hφf => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · have h1 : (s a) ≤ ((circleAverage (fun z => (f z).re) 0 1 : ℝ) : EReal) := by
      have h2 : ∀ ζ ∈ sphere (0 : ℂ) 1, s a ≤ ((f ζ).re : EReal) := fun ζ hζ => by
        have := (hle ζ hζ).trans (EReal.coe_le_coe_iff.2 (hφf ζ hζ))
        simpa using this
      rcases eq_or_ne (s a) ⊥ with h | h
      · rw [h]; exact bot_le
      lift s a to ℝ using ⟨(htop a (mem_of_disc hab)).ne, h⟩ with x
      refine EReal.coe_le_coe_iff.2 ?_
      rw [← circleAverage_const x 0 1]
      exact le_circleAverage continuousOn_const
        (Complex.continuous_re.comp hf.continuous).continuousOn fun ζ hζ =>
          EReal.coe_le_coe_iff.1 (h2 ζ hζ)
    rwa [circleAverage_re hf] at h1
  refine EReal.le_of_forall_lt_iff_le.1 fun y hy => ?_
  have hy' : (f 0).re < y := EReal.coe_lt_coe_iff.1 hy
  set η := y - (f 0).re with hη
  have hηpos : 0 < η := by linarith
  -- the comparison function
  set g : ℂ → ℝ := fun ζ => (f ζ).re + η * (1 - ‖ζ‖ ^ 2) with hg
  have hgc : Continuous g := by
    have := hf.continuous
    fun_prop
  suffices h : ∀ ζ ∈ closedBall (0 : ℂ) 1, s (a + ζ • b) ≤ (g ζ : EReal) by
    have h1 := h 0 (by simp)
    simp only [zero_smul, add_zero] at h1
    refine h1.trans (EReal.coe_le_coe_iff.2 ?_)
    simp [hg, hη]
  -- the maximum of the difference
  have hD : UpperSemicontinuousOn (fun ζ : ℂ => s (a + ζ • b) + ((-g ζ : ℝ) : EReal))
      (closedBall 0 1) := by
    refine UpperSemicontinuousOn.add' (husc.comp (by fun_prop) hab)
      ((continuous_coe_real_ereal.comp hgc.neg).upperSemicontinuous.upperSemicontinuousOn _)
      fun z _ => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  obtain ⟨ζ₀, hζ₀, hmax⟩ := hD.exists_isMaxOn ⟨0, by simp⟩ (isCompact_closedBall _ _)
  have hsub : ∀ (x : EReal) (u m : ℝ), x + ((-u : ℝ) : EReal) ≤ m ↔ x ≤ ((u + m : ℝ) : EReal) := by
    intro x u m
    induction x with
    | bot => simp
    | coe x => norm_cast; constructor <;> intro h <;> linarith
    | top => simp
  by_contra hcon
  push Not at hcon
  obtain ⟨ζ₁, hζ₁, hlt⟩ := hcon
  have hpos : (0 : EReal) < s (a + ζ₀ • b) + ((-g ζ₀ : ℝ) : EReal) := by
    refine lt_of_lt_of_le ?_ (hmax hζ₁)
    rw [← not_le]
    intro h
    have := (hsub _ _ 0).1 (by exact_mod_cast h)
    rw [add_zero] at this
    exact absurd hlt (not_lt.2 this)
  -- the maximum is not on the circle
  have hin : ζ₀ ∈ ball (0 : ℂ) 1 := by
    by_contra h
    have hs : ζ₀ ∈ sphere (0 : ℂ) 1 := by
      simp only [mem_ball, mem_closedBall, not_lt, mem_sphere] at *
      exact le_antisymm hζ₀ h
    have h1 := (hle ζ₀ hs).trans (EReal.coe_le_coe_iff.2 (hφf ζ₀ hs))
    have h2 : s (a + ζ₀ • b) + ((-g ζ₀ : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
      rw [hsub]
      have : g ζ₀ = (f ζ₀).re := by simp [hg, mem_sphere_zero_iff_norm.1 hs]
      rw [this, add_zero]; exact h1
    exact absurd hpos (not_lt.2 (by exact_mod_cast h2))
  -- the value at the maximum is finite
  obtain ⟨m, hm⟩ : ∃ m : ℝ, s (a + ζ₀ • b) = m := by
    refine ⟨(s (a + ζ₀ • b)).toReal, (EReal.coe_toReal (htop _ (hab _ hζ₀)).ne ?_).symm⟩
    intro h
    rw [h] at hpos
    simp at hpos
  have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb
  obtain ⟨r₀, hr₀, hsm⟩ := hloc _ (hab _ hζ₀)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 isOpen_ball _ hin
  set ρ := min (r₀ / ‖b‖) r₁ / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hρ1 : ρ * ‖b‖ < r₀ := by
    have : ρ < r₀ / ‖b‖ := by
      have := min_le_left (r₀ / ‖b‖) r₁
      have h3 : 0 < min (r₀ / ‖b‖) r₁ := by positivity
      linarith
    rwa [lt_div_iff₀ hbn] at this
  have hρ2 : ρ < r₁ := by
    have := min_le_right (r₀ / ‖b‖) r₁
    have h3 : 0 < min (r₀ / ‖b‖) r₁ := by positivity
    linarith
  -- the comparison on the small circle, in the variable `z = a + ζ b`
  set inv : ℂ → ℂ := fun z => (z - a) / b with hinv
  have hinv1 : ∀ z, a + inv z • b = z := fun z => by simp [hinv, hb]
  have hinvc : Continuous inv := by fun_prop
  set c := a + ζ₀ • b with hc
  have hinvs : ∀ z ∈ sphere c (ρ * ‖b‖), ‖inv z - ζ₀‖ = ρ := by
    intro z hz
    have h1 : inv z - ζ₀ = (z - c) / b := by
      simp only [hinv, hc, smul_eq_mul]; field_simp; ring
    rw [h1, norm_div, ← dist_eq_norm, mem_sphere.1 hz, mul_div_assoc, div_self hbn.ne', mul_one]
  set M := m - g ζ₀ with hM
  have h1 := hsm (ρ * ‖b‖) (by positivity) hρ1 (fun z => g (inv z) + M) (by fun_prop) fun z hz => by
    have h2 : inv z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (hball (by
      rw [mem_ball, dist_eq_norm, hinvs z hz]; exact hρ2))
    have h3 : s (a + inv z • b) + ((-g (inv z) : ℝ) : EReal) ≤ s c + ((-g ζ₀ : ℝ) : EReal) :=
      hmax h2
    rw [hinv1, hm, ← EReal.coe_add, hsub] at h3
    refine h3.trans (EReal.coe_le_coe_iff.2 ?_)
    linarith
  rw [hm, EReal.coe_le_coe_iff] at h1
  -- the mean value of the comparison function is too small
  have h2 : circleAverage (fun z => g (inv z) + M) c (ρ * ‖b‖) ≤ g ζ₀ + M - η * ρ ^ 2 := by
    set A : ℂ → ℂ := fun z => f (inv z) - (2 * η : ℝ) * ((starRingEnd ℂ) ζ₀ * (inv z - ζ₀)) with hA
    have hAd : Differentiable ℂ A := by
      have : Differentiable ℂ inv := by fun_prop
      have h3 := hf.comp this
      simp only [hA]
      exact h3.sub (by fun_prop)
    have h4 : ∀ z ∈ sphere c |ρ * ‖b‖|, g (inv z) + M =
        (A z).re + (η * (1 - ‖ζ₀‖ ^ 2) + M - η * ρ ^ 2) := by
      intro z hz
      rw [abs_of_pos (by positivity)] at hz
      have h5 := hinvs z hz
      have h6 : ‖inv z‖ ^ 2 = ‖ζ₀‖ ^ 2 + ρ ^ 2 + 2 * ((starRingEnd ℂ) ζ₀ * (inv z - ζ₀)).re := by
        rw [← h5]
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
          Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
        ring
      have h7 : (A z).re = (f (inv z)).re - 2 * η * ((starRingEnd ℂ) ζ₀ * (inv z - ζ₀)).re := by
        simp only [hA, Complex.sub_re, Complex.re_ofReal_mul]
      rw [h7]
      simp only [hg]
      rw [h6]
      ring
    have hR : 0 ≤ ρ * ‖b‖ := by positivity
    have hre : Continuous fun z => (A z).re := Complex.continuous_re.comp hAd.continuous
    rw [circleAverage_congr_sphere h4, circleAverage_fun_add
      (hre.continuousOn.circleIntegrable hR) (continuousOn_const.circleIntegrable hR),
      circleAverage_const, circleAverage_re hAd]
    have h8 : inv c = ζ₀ := by simp [hinv, hc, hb]
    simp only [hA, hg, h8, sub_self, mul_zero, sub_zero]
    linarith
  have : 0 < η * ρ ^ 2 := by positivity
  have h3 := h1.trans h2
  rw [hM] at h3
  linarith

/-- On a connected open set of the plane a subharmonic function that is `-∞` on a nonempty open
set is `-∞` everywhere. -/
theorem eq_bot_of_open {v : ℂ → EReal} {D U : Set ℂ} (hv : PSH v D) (hD : IsOpen D)
    (hconn : IsPreconnected D) (hU : IsOpen U) (hUD : U ⊆ D) (hne : U.Nonempty)
    (hbot : ∀ z ∈ U, v z = ⊥) : ∀ z ∈ D, v z = ⊥ := by
  set A := interior {z | v z = ⊥} with hA
  have hUA : U ⊆ A := interior_maximal hbot hU
  have hstep : ∀ c ∈ D, c ∈ closure A → c ∈ A := by
    intro c hc hcl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD c hc
    obtain ⟨a, haA, hac⟩ := Metric.mem_closure_iff.1 hcl (r / 4) (by positivity)
    refine mem_interior.2 ⟨ball c (r / 4), fun x hx => ?_, isOpen_ball, mem_ball_self (by positivity)⟩
    have hxa : dist x a < r / 2 := by
      have := dist_triangle x c a
      rw [mem_ball] at hx
      linarith
    have hdisc : ∀ ζ ∈ closedBall (0 : ℂ) 1, x + ζ • (a - x) ∈ D := by
      intro ζ hζ
      apply hball
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖ζ • (a - x)‖ ≤ r / 2 := by
        rw [norm_smul]
        have h2 : ‖a - x‖ < r / 2 := by rw [← dist_eq_norm, dist_comm]; exact hxa
        have h3 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ
        nlinarith [norm_nonneg (a - x), norm_nonneg ζ]
      have h4 : ‖x - c‖ < r / 4 := by rw [← dist_eq_norm]; exact hx
      calc ‖x + ζ • (a - x) - c‖ = ‖(x - c) + ζ • (a - x)‖ := by congr 1; ring
        _ ≤ ‖x - c‖ + ‖ζ • (a - x)‖ := norm_add_le _ _
        _ < r := by linarith
    -- an upper bound on the circle
    have husc : UpperSemicontinuousOn (fun ζ : ℂ => v (x + ζ • (a - x))) (sphere 0 1) :=
      hv.1.comp (by fun_prop) fun ζ hζ => hdisc ζ (sphere_subset_closedBall hζ)
    obtain ⟨ζm, hζm, hmax⟩ := husc.exists_isMaxOn ⟨1, by simp⟩ (isCompact_sphere _ _)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, v (x + ζm • (a - x)) ≤ M :=
      ⟨_, EReal.le_coe_toReal (hv.2.1 _ (hdisc _ (sphere_subset_closedBall hζm))).ne⟩
    -- the function is `-∞` near `ζ = 1`
    have hopen : IsOpen ((fun ζ : ℂ => x + ζ • (a - x)) ⁻¹' A) :=
      isOpen_interior.preimage (by fun_prop)
    obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.1 hopen 1 (by simpa using haA)
    set β : ℂ → ℝ := fun ζ => max 0 (1 - dist ζ 1 / δ) with hβ
    have hβc : Continuous β := by fun_prop
    have hβpos : 0 < circleAverage β 0 1 := by
      rw [circleAverage_def, smul_eq_mul]
      refine mul_pos (by positivity) ?_
      refine intervalIntegral.integral_pos two_pi_pos (by fun_prop) (fun θ _ => le_max_left _ _)
        ⟨0, ⟨le_rfl, two_pi_pos.le⟩, ?_⟩
      simp [hβ, circleMap]
    by_contra hx'
    obtain ⟨y, hy⟩ : ∃ y : ℝ, v x = y := ⟨(v x).toReal, (EReal.coe_toReal
      (hv.2.1 _ (mem_of_disc hdisc)).ne hx').symm⟩
    set t := (M - y + 1) / circleAverage β 0 1 with ht
    have hMy : 0 ≤ t ∨ t < 0 := le_or_gt 0 t
    have h1 := hv.2.2 x (a - x) hdisc (fun ζ => M + (-t) * β ζ) (by fun_prop) fun ζ hζ => by
      by_cases h : dist ζ 1 < δ
      · have h2 : v (x + ζ • (a - x)) = ⊥ := interior_subset (s := {z | v z = ⊥}) (hδA h)
        rw [h2]; exact bot_le
      · have h2 : β ζ = 0 := by
          simp only [hβ, max_eq_left_iff, sub_nonpos]
          rw [one_le_div hδ]; linarith
        rw [h2, mul_zero, add_zero]
        exact (hmax hζ).trans hM
    rw [hy, EReal.coe_le_coe_iff, circleAverage_fun_add
      (continuousOn_const.circleIntegrable zero_le_one)
      ((hβc.const_mul _).continuousOn.circleIntegrable zero_le_one), circleAverage_const] at h1
    have h2 : circleAverage (fun ζ => (-t) * β ζ) 0 1 = (-t) * circleAverage β 0 1 :=
      circleAverage_fun_smul (a := -t)
    rw [h2, neg_mul, ht, div_mul_cancel₀ _ hβpos.ne'] at h1
    linarith
  have hsub : D ⊆ A := by
    refine hconn.subset_of_closure_inter_subset isOpen_interior ?_ fun z hz => hstep z hz.2 hz.1
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hUD hu, hUA hu⟩
  exact fun z hz => interior_subset (s := {z | v z = ⊥}) (hsub hz)

end VolterraValues
