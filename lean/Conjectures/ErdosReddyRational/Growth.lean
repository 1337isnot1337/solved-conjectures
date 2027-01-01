import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth of entire functions

Maximum modulus, order and type, the Phragmén–Lindelöf threshold for functions bounded on a
ray, and two facts used to build entire functions.
-/

open Set Filter Topology Complex Asymptotics Real
open scoped ComplexConjugate Real

namespace ErdosReddyRational

/-- The maximum modulus `M_F(r) = max_{‖z‖ = r} ‖F z‖`. -/
noncomputable def maxMod (F : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z => ‖F z‖) '' Metric.sphere (0 : ℂ) r)

/-- `F` has order `ρ` and type `σ`, that is `limsup r^{-ρ} log M_F(r) = σ`; see
`HasOrderType.limsup_eq`. -/
def HasOrderType (F : ℂ → ℂ) (ρ σ : ℝ) : Prop :=
  (∀ ε > 0, ∀ᶠ r in atTop, Real.log (maxMod F r) ≤ (σ + ε) * r ^ ρ) ∧
  (∀ ε > 0, ∃ᶠ r in atTop, (σ - ε) * r ^ ρ ≤ Real.log (maxMod F r))

lemma le_maxMod {F : ℂ → ℂ} (hF : Continuous F) (z : ℂ) : ‖F z‖ ≤ maxMod F ‖z‖ :=
  le_csSup ((isCompact_sphere _ _).image hF.norm).bddAbove
    ⟨z, by simp, rfl⟩

lemma maxMod_nonneg (F : ℂ → ℂ) (r : ℝ) : 0 ≤ maxMod F r :=
  Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)

lemma maxMod_le {F : ℂ → ℂ} {r C : ℝ} (hC : 0 ≤ C) (h : ∀ z : ℂ, ‖z‖ = r → ‖F z‖ ≤ C) :
    maxMod F r ≤ C :=
  Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact h z (by simpa using hz)) hC

lemma maxMod_comp_mul (F : ℂ → ℂ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    maxMod (fun z => F (c * z)) r = maxMod F (c * r) := by
  unfold maxMod
  congr 1
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨c * z, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hz]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w / c, ?_, by simp only [mul_div_cancel₀ _ hc0]⟩
    rw [mem_sphere_zero_iff_norm] at hw ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, hw, mul_div_cancel_left₀ _ hc.ne']

lemma HasOrderType.limsup_eq {F : ℂ → ℂ} {ρ σ : ℝ} (h : HasOrderType F ρ σ) :
    limsup (fun r => Real.log (maxMod F r) / r ^ ρ) atTop = σ := by
  have hu : ∀ ε > 0, ∀ᶠ r in atTop, Real.log (maxMod F r) / r ^ ρ ≤ σ + ε := by
    intro ε hε
    filter_upwards [h.1 ε hε, eventually_gt_atTop (0 : ℝ)] with r hr h0
    exact (div_le_iff₀ (rpow_pos_of_pos h0 _)).2 hr
  have hl : ∀ ε > 0, ∃ᶠ r in atTop, σ - ε ≤ Real.log (maxMod F r) / r ^ ρ := by
    intro ε hε
    refine ((h.2 ε hε).and_eventually (eventually_gt_atTop (0 : ℝ))).mono fun r ⟨hr, h0⟩ => ?_
    exact (le_div_iff₀ (rpow_pos_of_pos h0 _)).2 hr
  have hbd : IsBoundedUnder (· ≤ ·) atTop fun r => Real.log (maxMod F r) / r ^ ρ :=
    ⟨σ + 1, hu 1 one_pos⟩
  have hcb : IsCoboundedUnder (· ≤ ·) atTop fun r => Real.log (maxMod F r) / r ^ ρ :=
    IsCoboundedUnder.of_frequently_ge (hl 1 one_pos)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · exact limsup_le_of_le hcb (hu ε hε)
  · have := le_limsup_of_frequently_le (hl ε hε) hbd
    linarith

lemma exists_hasOrderType {F : ℂ → ℂ} {ρ B b : ℝ}
    (hu : ∀ᶠ r in atTop, Real.log (maxMod F r) ≤ B * r ^ ρ) (hb : 0 < b)
    (hl : ∃ᶠ r in atTop, b * r ^ ρ ≤ Real.log (maxMod F r)) :
    ∃ σ, 0 < σ ∧ HasOrderType F ρ σ := by
  set u := fun r => Real.log (maxMod F r) / r ^ ρ with hu'
  have h1 : ∀ᶠ r in atTop, u r ≤ B := by
    filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with r hr h0
    exact (div_le_iff₀ (rpow_pos_of_pos h0 _)).2 hr
  have h2 : ∃ᶠ r in atTop, b ≤ u r := by
    refine (hl.and_eventually (eventually_gt_atTop (0 : ℝ))).mono fun r ⟨hr, h0⟩ => ?_
    exact (le_div_iff₀ (rpow_pos_of_pos h0 _)).2 hr
  have hbd : IsBoundedUnder (· ≤ ·) atTop u := ⟨B, h1⟩
  have hcb : IsCoboundedUnder (· ≤ ·) atTop u := IsCoboundedUnder.of_frequently_ge h2
  refine ⟨limsup u atTop, hb.trans_le (le_limsup_of_frequently_le h2 hbd), ?_, ?_⟩
  · intro ε hε
    filter_upwards [eventually_lt_of_limsup_lt (show limsup u atTop < limsup u atTop + ε by
      linarith) hbd, eventually_gt_atTop (0 : ℝ)] with r hr h0
    exact (div_le_iff₀ (rpow_pos_of_pos h0 _)).1 hr.le
  · intro ε hε
    refine ((frequently_lt_of_lt_limsup hcb
      (show limsup u atTop - ε < limsup u atTop by linarith)).and_eventually
      (eventually_gt_atTop (0 : ℝ))).mono fun r ⟨hr, h0⟩ => ?_
    exact (le_div_iff₀ (rpow_pos_of_pos h0 _)).1 hr.le

lemma HasOrderType.comp_mul {F : ℂ → ℂ} {ρ σ c : ℝ} (h : HasOrderType F ρ σ) (hc : 0 < c) :
    HasOrderType (fun z => F (c * z)) ρ (σ * c ^ ρ) := by
  have hcp : 0 < c ^ ρ := rpow_pos_of_pos hc _
  have ht : Tendsto (fun r : ℝ => c * r) atTop atTop := tendsto_id.const_mul_atTop hc
  have hti : Tendsto (fun r : ℝ => c⁻¹ * r) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.2 hc)
  constructor
  · intro ε hε
    filter_upwards [ht.eventually (h.1 (ε / c ^ ρ) (div_pos hε hcp)),
      eventually_ge_atTop (0 : ℝ)] with r hr h0
    rw [maxMod_comp_mul F hc]
    refine hr.trans (le_of_eq ?_)
    rw [mul_rpow hc.le h0]
    field_simp
  · intro ε hε
    refine hti.frequently_map _ (fun r (hr : (σ - ε / c ^ ρ) * r ^ ρ ≤ Real.log (maxMod F r)
      ∧ 0 ≤ r) => ?_) ((h.2 (ε / c ^ ρ) (div_pos hε hcp)).and_eventually
        (eventually_ge_atTop (0 : ℝ)))
    obtain ⟨hr, h0⟩ := hr
    rw [maxMod_comp_mul F hc, mul_inv_cancel_left₀ hc.ne']
    refine le_trans (le_of_eq ?_) hr
    rw [mul_rpow (inv_nonneg.2 hc.le) h0, inv_rpow hc.le]
    field_simp

/-! ## Functions of `z²`, and reflection -/

/-- An even entire function is an entire function of `z²`. -/
lemma exists_comp_sq {H : ℂ → ℂ} (hH : Differentiable ℂ H) (heven : ∀ w, H (-w) = H w) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ w, G (w ^ 2) = H w := by
  set r : ℂ → ℂ := fun z => z ^ ((2 : ℂ)⁻¹) with hr
  have hsq : ∀ z, r z ^ 2 = z := fun z => cpow_ofNat_inv_pow z 2
  have hsame : ∀ a b : ℂ, a ^ 2 = b ^ 2 → H a = H b := by
    intro a b hab
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab with h | h
    · rw [h]
    · rw [h, heven]
  have hdiff : ∀ z, z ≠ 0 → DifferentiableAt ℂ (fun y => H (r y)) z := by
    intro z hz
    by_cases hs : z ∈ slitPlane
    · exact (hH _).comp z (differentiableAt_id.cpow_const hs)
    · have hs' : -z ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hs ⊢
        push Not at hs
        refine Or.inl ?_
        rcases lt_or_eq_of_le hs.1 with h | h
        · simpa using h
        · exact absurd (Complex.ext (by simpa using h) (by simpa using hs.2)) hz
      have heq : (fun y => H (r y)) = fun y => H (I * r (-y)) := by
        funext y
        refine hsame _ _ ?_
        rw [mul_pow, hsq, hsq, I_sq]
        ring
      rw [heq]
      refine (hH _).comp z (DifferentiableAt.const_mul ?_ I)
      exact (differentiable_neg z).cpow_const hs'
  have hr0 : r 0 = 0 := by simp [hr]
  have hcont : ContinuousAt (fun y => H (r y)) 0 := by
    have : ContinuousAt r 0 := by
      rw [ContinuousAt, hr0, tendsto_zero_iff_norm_tendsto_zero]
      have hn : (fun z => ‖r z‖) = fun z : ℂ => √‖z‖ := by
        funext z
        have : ‖r z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hsq]
        rw [← this, sqrt_sq (norm_nonneg _)]
      rw [hn]
      have : Continuous fun z : ℂ => √‖z‖ := continuous_norm.sqrt
      simpa using this.tendsto 0
    exact hH.continuous.continuousAt.comp this
  refine ⟨fun y => H (r y), ?_, fun w => hsame _ _ (hsq _)⟩
  have := (differentiableOn_compl_singleton_and_continuousAt_iff (f := fun y => H (r y))
    (s := univ) (c := (0 : ℂ)) univ_mem).1
    ⟨fun z hz => (hdiff z (by simpa using hz.2)).differentiableWithinAt, hcont⟩
  exact differentiableOn_univ.1 this

/-- An entire function which is real on the real axis commutes with conjugation. -/
lemma conj_apply_of_real {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hr : ∀ x : ℝ, (F x).im = 0)
    (z : ℂ) : F (conj z) = conj (F z) := by
  set G : ℂ → ℂ := fun z => conj (F (conj z)) with hG
  have hGd : Differentiable ℂ G := fun z => by
    have := (hF (conj z)).conj_conj
    rwa [conj_conj] at this
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = G w := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    refine ht.frequently (Frequently.of_forall fun x => ?_)
    rw [hG]
    simp only [conj_ofReal]
    exact (conj_eq_iff_im.2 (hr x)).symm
  have := AnalyticOnNhd.eq_of_frequently_eq (f := F) (g := G)
    (fun z _ => hF.analyticAt z) (fun z _ => hGd.analyticAt z) hfreq
  have := congrFun this (conj z)
  rw [this, hG]
  simp

/-! ## The growth threshold -/

/-- A function bounded on `[0, ∞)` with `log⁺ M_F(r) = o(√r)` is constant. -/
theorem eq_const_of_bounded_ray {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hb : ∃ A, ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ A)
    (hg : (fun r => log⁺ (maxMod F r)) =o[atTop] Real.sqrt) (z : ℂ) : F z = F 0 := by
  obtain ⟨A0, hA0⟩ := hb
  set A := max A0 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  have hAF : ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ A := fun x hx => (hA0 x hx).trans (le_max_left _ _)
  set B : ℂ → ℂ := fun w => F (w ^ 2) with hBdef
  have hBd : Differentiable ℂ B := hF.comp (differentiable_id.pow 2)
  have hgrow : ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, ‖w‖ = R → ‖B w‖ ≤ Real.exp (ε * R) := by
    intro ε hε
    have h1 := (hg.def hε)
    have h2 : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    filter_upwards [h2.eventually h1, eventually_ge_atTop (0 : ℝ)] with R hR h0 w hw
    rw [Real.norm_of_nonneg posLog_nonneg, Real.norm_of_nonneg (sqrt_nonneg _), sqrt_sq h0] at hR
    have h3 : ‖B w‖ ≤ maxMod F (R ^ 2) := by
      have := le_maxMod hF.continuous (w ^ 2)
      rwa [norm_pow, hw] at this
    rcases le_or_gt (maxMod F (R ^ 2)) 0 with h4 | h4
    · exact h3.trans (h4.trans (Real.exp_pos _).le)
    · refine h3.trans ?_
      rw [← Real.exp_log h4]
      exact Real.exp_le_exp.2 ((le_max_right _ _).trans hR)
  have hupper : ∀ ε > 0, ∀ w : ℂ, 0 ≤ w.im → ‖B w‖ ≤ A * Real.exp (ε * w.im) := by
    intro ε hε
    set G : ℂ → ℂ := fun w => B w * Complex.exp (I * ε * w) with hGdef
    have hGd : Differentiable ℂ G := hBd.mul (differentiable_id.const_mul _).cexp
    have hGn : ∀ w, ‖G w‖ = ‖B w‖ * Real.exp (-(ε * w.im)) := by
      intro w
      rw [hGdef]
      simp [Complex.norm_exp, mul_assoc]
    have hreal : ∀ x : ℝ, ‖G x‖ ≤ A := by
      intro x
      rw [hGn]
      have : B x = F ((x ^ 2 : ℝ) : ℂ) := by simp [hBdef]
      simpa [this] using hAF _ (sq_nonneg x)
    have himt : Tendsto (fun y : ℝ => ‖G (y * I)‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _)
        (g := fun y => Real.exp (-(ε / 2 * y))) ?_ ?_
      · filter_upwards [hgrow (ε / 2) (by linarith), eventually_ge_atTop (0 : ℝ)] with y hy h0
        have h1 := hy (y * I) (by simp [abs_of_nonneg h0])
        rw [hGn, mul_I_im, ofReal_re]
        calc ‖B (y * I)‖ * Real.exp (-(ε * y))
            ≤ Real.exp (ε / 2 * y) * Real.exp (-(ε * y)) := by gcongr
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      · exact Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith)))
    have hO : ∀ l : Filter ℂ, l ≤ Bornology.cobounded ℂ → (∀ᶠ w in l, 0 ≤ w.im) →
        G =O[l] fun w => Real.exp (1 * ‖w‖ ^ (1 : ℝ)) := by
      intro l hl him
      refine IsBigO.of_bound 1 ?_
      have h1 : ∀ᶠ w : ℂ in l, ‖B w‖ ≤ Real.exp (1 * ‖w‖) := by
        have := (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (hgrow 1 one_pos)
        filter_upwards [hl this] with w hw using hw w rfl
      filter_upwards [h1, him] with w hw h0
      rw [hGn, Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul (Real.exp _)]
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) hw
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hε.le h0))
    have hquad : ∀ M : ℝ, A ≤ M → (∀ y : ℝ, 0 ≤ y → ‖G (y * I)‖ ≤ M) →
        ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ M := by
      intro M hAM him w hw
      rcases le_total 0 w.re with hre | hre
      · refine PhragmenLindelof.quadrant_I hGd.diffContOnCl ⟨1, by norm_num, 1, ?_⟩
          (fun x _ => (hreal x).trans hAM) him hre hw
        refine hO _ inf_le_left (mem_inf_of_right (mem_principal.2 fun w hw => ?_))
        exact le_of_lt (show 0 < w.im from hw.2)
      · refine PhragmenLindelof.quadrant_II hGd.diffContOnCl ⟨1, by norm_num, 1, ?_⟩
          (fun x _ => (hreal x).trans hAM) him hre hw
        refine hO _ inf_le_left (mem_inf_of_right (mem_principal.2 fun w hw => ?_))
        exact le_of_lt (show 0 < w.im from hw.2)
    have haxis : ∀ y : ℝ, 0 ≤ y → ‖G (y * I)‖ ≤ A := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y1, hy1, hbig⟩ := hcon
      have hcont : Continuous fun y : ℝ => ‖G (y * I)‖ :=
        (hGd.continuous.comp (continuous_ofReal.mul continuous_const)).norm
      obtain ⟨Y, hY⟩ := eventually_atTop.1 (himt.eventually_lt_const
        (lt_of_lt_of_le zero_lt_one hA1 |>.trans hbig))
      obtain ⟨y0, hy0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max Y y1)).exists_isMaxOn
        ⟨y1, hy1, le_max_right _ _⟩ hcont.continuousOn
      set M := ‖G (y0 * I)‖ with hM
      have hy1M : ‖G (y1 * I)‖ ≤ M := hmax ⟨hy1, le_max_right _ _⟩
      have hAM : A < M := hbig.trans_le hy1M
      have hall : ∀ y : ℝ, 0 ≤ y → ‖G (y * I)‖ ≤ M := by
        intro y hy
        rcases le_total y (max Y y1) with h | h
        · exact hmax ⟨hy, h⟩
        · exact ((hY y ((le_max_left _ _).trans h)).le).trans hy1M
      have hy0pos : 0 < y0 := by
        refine lt_of_le_of_ne hy0.1 fun h => ?_
        have h2 := hreal 0
        rw [hM, ← h, ofReal_zero, zero_mul] at hAM
        rw [ofReal_zero] at h2
        exact absurd h2 (not_le.2 hAM)
      set U : Set ℂ := {w | 0 < w.im} with hU
      have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
      have hUc : IsPreconnected U :=
          ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected
      have hcU : (y0 : ℂ) * I ∈ U := by simpa [hU] using hy0pos
      have hmaxU : IsMaxOn (norm ∘ G) U (y0 * I) :=
        fun w hw => hquad M hAM.le hall w (le_of_lt hw)
      have heq := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn hUc hUo
        hGd.diffContOnCl hcU hmaxU
      have h0 : (0 : ℂ) ∈ closure U := by
        rw [hU, closure_setOfPred_lt_im]
        simp
      have h3 : ‖G 0‖ = M := by simpa using heq h0
      have h4 := hreal 0
      rw [ofReal_zero, h3] at h4
      exact absurd h4 (not_le.2 hAM)
    intro w hw
    have h := hquad A le_rfl haxis w hw
    rw [hGn, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
    exact h
  have hbound : ∀ w : ℂ, ‖B w‖ ≤ A := by
    have key : ∀ w : ℂ, 0 ≤ w.im → ‖B w‖ ≤ A := by
      intro w hw
      have ht : Tendsto (fun ε : ℝ => A * Real.exp (ε * w.im)) (𝓝[>] 0) (𝓝 A) := by
        have : Continuous fun ε : ℝ => A * Real.exp (ε * w.im) := by fun_prop
        exact (this.tendsto' 0 A (by simp)).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto ht (by
        filter_upwards [self_mem_nhdsWithin] with ε hε using hupper ε hε w hw)
    intro w
    rcases le_total 0 w.im with h | h
    · exact key w h
    · have : B w = B (-w) := by simp [hBdef]
      rw [this]
      exact key _ (by simpa using h)
  have hbdd : Bornology.IsBounded (range B) :=
    isBounded_iff_forall_norm_le.2 ⟨A, by rintro _ ⟨w, rfl⟩; exact hbound w⟩
  obtain ⟨c, hc⟩ := hBd.exists_const_forall_eq_of_bounded hbdd
  have h1 : ∀ z, F z = c := by
    intro z
    have := hc (z ^ ((2 : ℂ)⁻¹))
    rw [hBdef] at this
    simpa only [cpow_ofNat_inv_pow] using this
  rw [h1 z, h1 0]

/-- A nonconstant function bounded on `[0, ∞)` has arbitrarily large radii at which
`log M_F(r)` is at least a fixed multiple of `√r`. -/
lemma exists_frequently_sqrt_le_log {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hb : ∃ A, ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ A) (hne : ∃ z, F z ≠ F 0) :
    ∃ b > 0, ∃ᶠ r in atTop, b * r ^ (1 / 2 : ℝ) ≤ Real.log (maxMod F r) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hne
  refine hz (eq_const_of_bounded_ray hF hb (isLittleO_iff.2 fun c hc => ?_) z)
  filter_upwards [hcon c hc] with r hr
  rw [Real.norm_of_nonneg posLog_nonneg, Real.norm_of_nonneg (sqrt_nonneg _), sqrt_eq_rpow]
  refine max_le (mul_nonneg hc.le ?_) hr.le
  rw [← sqrt_eq_rpow]
  exact sqrt_nonneg _

end ErdosReddyRational
