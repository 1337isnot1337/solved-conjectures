import Conjectures.DiscAlgebraHomeomorphisms.LocalWinding
import Conjectures.DiscAlgebraHomeomorphisms.Uniqueness
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Perfect

/-!
# The conditions of Theorem 2 are necessary

A continuous increasing angle function `χ` with `χ(t + 2π) = χ(t) + 2π` extends to the closed disc
by `H (r e^{it}) = r exp (i ((1 - r) t + r χ(t)))`.  This map is a homeomorphism of the open disc
even if `χ` is constant on some intervals.  It serves both for the necessity of the conditions in
Theorem 2 and for the example that shows that the first condition cannot be left out.
-/

open Set Filter Topology Metric
open scoped Real

namespace DiscAlgebraHomeomorphisms

/-- The point of the circle with angle `t`, as a complex number. -/
local notation "𝐞" t => Complex.exp (((t : ℝ) : ℂ) * Complex.I)

theorem exists_polar (z : ℂ) : ∃ t : ℝ, z = (‖z‖ : ℂ) * 𝐞 t :=
  ⟨z.arg, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

/-- The family of radial extensions, with a parameter `s` that joins the identity (`s = 0`) to the
extension of `χ` (`s = 1`). -/
theorem exists_radial_family {χ : ℝ → ℝ} (hc : Continuous χ)
    (hp : ∀ t, χ (t + 2 * π) = χ t + 2 * π) :
    ∃ H : ℝ → ℂ → ℂ, (Continuous fun p : ℝ × ℂ => H p.1 p.2) ∧
      ∀ s r t : ℝ, 0 ≤ r → H s (r * 𝐞 t) = r * 𝐞 (t + s * r * (χ t - t)) := by
  have hq : IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have hper : Function.Periodic (fun t => χ t - t) (2 * π) := fun t => by
    simp only [hp]; ring
  let g₀ : C(ℝ, ℂ) := ⟨fun t => ((χ t - t : ℝ) : ℂ), by fun_prop⟩
  have hfac : Function.FactorsThrough g₀ Circle.exp := fun s t hst => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hst
    have := hper.int_mul k t
    change ((χ s - s : ℝ) : ℂ) = ((χ t - t : ℝ) : ℂ)
    rw [hk]; exact congrArg _ this
  let f : C(Circle, ℂ) := hq.lift g₀ hfac
  have hf : ∀ t, f (Circle.exp t) = ((χ t - t : ℝ) : ℂ) := fun t =>
    DFunLike.congr_fun (hq.lift_comp g₀ hfac) t
  obtain ⟨G, hG, hGf⟩ := exists_planar f.continuous
  have hGe : ∀ t : ℝ, G (𝐞 t) = ((χ t - t : ℝ) : ℂ) := fun t => by
    rw [← hf t, ← hGf, Circle.coe_exp]
  let H : ℝ → ℂ → ℂ := fun s z => z * 𝐞 (s * ‖z‖ * (G (z / ‖z‖)).re)
  have hHn : ∀ s z, ‖H s z‖ = ‖z‖ := fun s z => by simp only [H, norm_mul, norm_e, mul_one]
  refine ⟨H, continuous_iff_continuousAt.2 ?_, ?_⟩
  · rintro ⟨s₀, z₀⟩
    by_cases hz : z₀ = 0
    · subst hz
      have h0 : H s₀ 0 = 0 := by simp [H]
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hHn]
      have : Continuous fun p : ℝ × ℂ => ‖p.2‖ := by fun_prop
      simpa using this.tendsto (s₀, 0)
    · have hz' : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      have h1 : ContinuousAt (fun p : ℝ × ℂ => G (p.2 / ‖p.2‖)) (s₀, z₀) := by
        have h2 : Tendsto (fun p : ℝ × ℂ => p.2 / (‖p.2‖ : ℂ)) (𝓝 (s₀, z₀))
            (𝓝[sphere 0 1] (z₀ / ‖z₀‖)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : ContinuousAt (fun p : ℝ × ℂ => p.2 / (‖p.2‖ : ℂ)) (s₀, z₀) := by
              fun_prop (disch := exact hz')
            exact this
          · have : ∀ᶠ p : ℝ × ℂ in 𝓝 (s₀, z₀), p.2 ≠ 0 :=
              continuousAt_snd.eventually_ne hz
            filter_upwards [this] with p hp
            rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
              div_self (norm_ne_zero_iff.2 hp)]
        have h3 : z₀ / (‖z₀‖ : ℂ) ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.2 hz)]
        exact (hG _ h3).tendsto.comp h2
      have h4 : ContinuousAt (fun p : ℝ × ℂ => (G (p.2 / ‖p.2‖)).re) (s₀, z₀) :=
        Complex.continuous_re.continuousAt.comp h1
      simp only [H]
      fun_prop
  · intro s r t hr
    have hn : ‖(r : ℂ) * 𝐞 t‖ = r := by
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
    simp only [H, hn]
    rcases hr.eq_or_lt with rfl | hr
    · simp
    · rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), hGe, Complex.ofReal_re,
        mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring

section family

variable {χ : ℝ → ℝ} {H : ℝ → ℂ → ℂ}

theorem family_norm (hH : ∀ s r t : ℝ, 0 ≤ r → H s (r * 𝐞 t) = r * 𝐞 (t + s * r * (χ t - t)))
    (s : ℝ) (z : ℂ) : ‖H s z‖ = ‖z‖ := by
  obtain ⟨t, ht⟩ := exists_polar z
  rw [ht, hH _ _ _ (norm_nonneg z), norm_mul, norm_mul, norm_e, norm_e]

/-- On each circle of radius less than `1` the family acts by a homeomorphism. -/
theorem family_circle (hc : Continuous χ) (hm : Monotone χ)
    (hp : ∀ t, χ (t + 2 * π) = χ t + 2 * π)
    (hH : ∀ s r t : ℝ, 0 ≤ r → H s (r * 𝐞 t) = r * 𝐞 (t + s * r * (χ t - t)))
    {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ φ : Circle ≃ₜ Circle, ∀ z : Circle, H s (r * z) = r * φ z := by
  have h1 : s * r < 1 := by nlinarith [hs.1, hs.2]
  have h0 : 0 ≤ s * r := mul_nonneg hs.1 hr0
  obtain ⟨φ, -, hφ⟩ := exists_homeo_of_lift (ψ := fun t => t + s * r * (χ t - t)) (by fun_prop)
    (fun a b hab => by
      have h2 := hm hab.le
      have h3 : (1 - s * r) * a < (1 - s * r) * b := mul_lt_mul_of_pos_left hab (by linarith)
      have h4 : s * r * χ a ≤ s * r * χ b := mul_le_mul_of_nonneg_left h2 h0
      simp only; linarith) (fun t => by simp only [hp]; ring)
  refine ⟨φ, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [hφ, Circle.coe_exp, Circle.coe_exp, hH _ _ _ hr0]

theorem exists_circle_mul (z : ℂ) : ∃ x : Circle, z = (‖z‖ : ℂ) * x := by
  obtain ⟨t, ht⟩ := exists_polar z
  exact ⟨Circle.exp t, by rw [Circle.coe_exp]; exact ht⟩

theorem family_injOn (hc : Continuous χ) (hm : Monotone χ)
    (hp : ∀ t, χ (t + 2 * π) = χ t + 2 * π)
    (hH : ∀ s r t : ℝ, 0 ≤ r → H s (r * 𝐞 t) = r * 𝐞 (t + s * r * (χ t - t)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : InjOn (H s) (ball 0 1) := by
  intro z hz w hw h
  have hn : ‖w‖ = ‖z‖ := by rw [← family_norm hH s w, ← h, family_norm hH]
  rw [mem_ball_zero_iff] at hz
  obtain ⟨φ, hφ⟩ := family_circle hc hm hp hH hs (norm_nonneg z) hz
  obtain ⟨x, hx⟩ := exists_circle_mul z
  obtain ⟨y, hy⟩ := exists_circle_mul w
  rw [hn] at hy
  rcases eq_or_ne ‖z‖ 0 with h0 | h0
  · rw [hx, hy, h0]; simp
  · rw [hx, hy, hφ, hφ] at h
    have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h
    have h2 : x = y := φ.injective (Subtype.ext h1)
    rw [hx, hy, h2]

/-- The family maps open subsets of the disc to open sets. -/
theorem family_open (hc : Continuous χ) (hm : Monotone χ)
    (hp : ∀ t, χ (t + 2 * π) = χ t + 2 * π) (hHc : Continuous fun p : ℝ × ℂ => H p.1 p.2)
    (hH : ∀ s r t : ℝ, 0 ≤ r → H s (r * 𝐞 t) = r * 𝐞 (t + s * r * (χ t - t)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : OpenInDisc (H s) := by
  have hcs : Continuous (H s) := hHc.comp (by fun_prop : Continuous fun z : ℂ => (s, z))
  intro U hU hUo
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨ρ, hzρ, hρ1⟩ := exists_between (mem_ball_zero_iff.1 (hU hz))
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  -- the image of the compact set `closedBall 0 ρ \ U` is closed and does not contain `H s z`
  have hK : IsCompact (H s '' (closedBall 0 ρ \ U)) :=
    ((isCompact_closedBall _ _).diff hUo).image hcs
  have hnot : H s z ∉ H s '' (closedBall 0 ρ \ U) := by
    rintro ⟨w, hw, h⟩
    exact hw.2 (family_injOn hc hm hp hH hs (hsub hw.1) (hU hz) h ▸ hz)
  have hb : H s z ∈ ball (0 : ℂ) ρ := by rwa [mem_ball_zero_iff, family_norm hH]
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot, isOpen_ball.mem_nhds hb] with y hy hyb
  rw [mem_ball_zero_iff] at hyb
  obtain ⟨φ, hφ⟩ := family_circle hc hm hp hH hs (norm_nonneg y) (hyb.trans hρ1)
  obtain ⟨x, hx⟩ := exists_circle_mul y
  have he : H s (‖y‖ * (φ.symm x : Circle)) = y := by
    rw [hφ, φ.apply_symm_apply]; exact hx.symm
  refine ⟨_, ?_, he⟩
  by_contra hcon
  refine hy ⟨_, ⟨?_, hcon⟩, he⟩
  rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
  exact hyb.le

/-- The family is sense-preserving: small circles are mapped to curves with winding number `1`. -/
theorem family_winding (hc : Continuous χ) (hm : Monotone χ)
    (hp : ∀ t, χ (t + 2 * π) = χ t + 2 * π) (hHc : Continuous fun p : ℝ × ℂ => H p.1 p.2)
    (hH : ∀ s r t : ℝ, 0 ≤ r → H s (r * 𝐞 t) = r * 𝐞 (t + s * r * (χ t - t)))
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hsub : closedBall z₀ r ⊆ ball 0 1) :
    HasWinding (fun t => H 1 (z₀ + r * 𝐞 t) - H 1 z₀) 1 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hid : ∀ z, H 0 z = z := fun z => by
    obtain ⟨t, ht⟩ := exists_polar z
    rw [ht, hH _ _ _ (norm_nonneg z)]; simp
  have hmem : ∀ t : ℝ, z₀ + r * (𝐞 t) ∈ ball (0 : ℂ) 1 := fun t => hsub (by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le])
  refine HasWinding.homotopy (γ := fun s t => H s (z₀ + r * 𝐞 t) - H s z₀) ?_ ?_ ?_ h01
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) ?_
  · refine Continuous.continuousOn (Continuous.sub ?_ ?_)
    · exact hHc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, z₀ + (r : ℂ) * 𝐞 p.2))
    · exact hHc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, z₀))
  · intro s _ t; simp only [e_add_two_pi]
  · intro s hs t h
    have h1 := family_injOn hc hm hp hH hs (hmem t) (hsub (mem_closedBall_self hr.le))
      (sub_eq_zero.1 h)
    have h2 : (r : ℂ) * (𝐞 t) = 0 := by simpa using h1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _) h2
  · have h1 := (HasWinding.const (Complex.ofReal_ne_zero.2 hr.ne')).mul
      (HasWinding.of_angle (ψ := fun t => t) continuous_id (n := 1) (by simp))
    rw [zero_add] at h1
    exact h1.congr fun t => by simp only [hid]; ring

/-- A nonconstant holomorphic function composed with the radial extension is open, light and
sense-preserving. -/
theorem comp_family {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hne : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) 1, f z = c) (hc : Continuous χ) (hm : Monotone χ)
    (hp : ∀ t, χ (t + 2 * π) = χ t + 2 * π) (hHc : Continuous fun p : ℝ × ℂ => H p.1 p.2)
    (hH : ∀ s r t : ℝ, 0 ≤ r → H s (r * 𝐞 t) = r * 𝐞 (t + s * r * (χ t - t))) :
    OpenInDisc (fun z => f (H 1 z)) ∧ LightInDisc (fun z => f (H 1 z)) ∧
      SensePreservingInDisc (fun z => f (H 1 z)) := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcs : Continuous (H 1) := hHc.comp (by fun_prop : Continuous fun z : ℂ => ((1 : ℝ), z))
  have hA : AnalyticOnNhd ℂ f (ball 0 1) := hf.analyticOnNhd isOpen_ball
  have hpre : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPreconnected
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, H 1 z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, family_norm hH]; exact mem_ball_zero_iff.1 hz
  have hopen := family_open hc hm hp hHc hH h11
  have hinj := family_injOn hc hm hp hH h11
  refine ⟨fun U hU hUo => ?_, fun w S hS hw hSc => ?_, fun z₀ hz₀ => ?_⟩
  · have h1 := (hA.is_constant_or_isOpen hpre).resolve_left hne
    have h2 := h1 (H 1 '' U) (by rintro _ ⟨z, hz, rfl⟩; exact hmaps z (hU hz)) (hopen U hU hUo)
    rwa [image_image] at h2
  · by_contra hcon
    have hT : (H 1 '' S).Nontrivial := (not_subsingleton_iff.1 hcon).image_of_injOn (hinj.mono hS)
    have hTc : IsPreconnected (H 1 '' S) := hSc.image _ hcs.continuousOn
    obtain ⟨y, hy⟩ := hT.nonempty
    have hacc := hTc.preperfect_of_nontrivial hT y hy
    have hyb : y ∈ ball (0 : ℂ) 1 := by
      obtain ⟨z, hz, rfl⟩ := hy; exact hmaps z (hS hz)
    have hfr : ∃ᶠ z in 𝓝[≠] y, f z = (fun _ => w) z := by
      rw [accPt_iff_frequently_nhdsNE] at hacc
      refine hacc.mono ?_
      rintro _ ⟨z, hz, rfl⟩; exact hw z hz
    exact hne ⟨w, hA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hpre hyb hfr⟩
  · have hwb := hmaps z₀ hz₀
    obtain ⟨k, hk, ρ, hρ, hwind⟩ := exists_winding_factor (hA _ hwb) fun hev =>
      hne ⟨_, hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpre hwb hev⟩
    obtain ⟨δ, hδ, hδH⟩ := Metric.continuousAt_iff.1 (hcs.continuousAt (x := z₀)) ρ hρ
    obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 isOpen_ball z₀ hz₀
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hδ')] with r hr
    have hr1 := hr.2.trans_le (min_le_left _ _)
    have hr2 := hr.2.trans_le (min_le_right _ _)
    have h1 := family_winding hc hm hp hHc hH hr.1 ((closedBall_subset_ball hr2).trans hsub)
    refine ⟨k * 1, by omega, hwind (fun t => H 1 (z₀ + r * 𝐞 t)) (hcs.comp (by fun_prop))
      (fun t => by simp only [e_add_two_pi]) (fun t => ?_) 1 h1⟩
    rw [← dist_eq_norm]
    refine hδH ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr1

end family

/-- Composition with a monotone angle function of degree one gives functions with an open, light,
sense-preserving extension. -/
theorem hasOpenLightExtension_of_lift {f : ℂ → ℂ} (hf : InDiscAlgebra f)
    (hne : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) 1, f z = c) {χ : ℝ → ℝ} (hc : Continuous χ)
    (hm : Monotone χ) (hp : ∀ t, χ (t + 2 * π) = χ t + 2 * π) {g : Circle → ℂ}
    (hg : ∀ t, g (Circle.exp t) = f (𝐞 (χ t))) : HasOpenLightExtension g := by
  obtain ⟨H, hHc, hH⟩ := exists_radial_family hc hp
  have hcs : Continuous (H 1) := hHc.comp (by fun_prop : Continuous fun z : ℂ => ((1 : ℝ), z))
  refine ⟨fun z => f (H 1 z), hf.continuousOn.comp hcs.continuousOn fun z hz => ?_, fun z => ?_,
    comp_family hf.differentiableOn hne hc hm hp hHc hH⟩
  · rw [mem_closedBall_zero_iff, family_norm hH]; exact mem_closedBall_zero_iff.1 hz
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h1 := hH 1 1 t zero_le_one
    rw [Complex.ofReal_one, one_mul, one_mul] at h1
    rw [hg, Circle.coe_exp]
    change f (H 1 _) = _
    rw [h1]; congr 4; ring

/-- **Theorem 2, necessity.** A nonconstant function in `Ã` is not constant on any arc and has a
continuous extension to the closed disc that is open, light and sense-preserving in the open
disc. -/
theorem necessity {g : Circle → ℂ} (hg : g ∈ ReparametrizedDiscAlgebra)
    (hnc : ¬ ∃ c, ∀ z, g z = c) : NotConstantOnArcs g ∧ HasOpenLightExtension g := by
  obtain ⟨f, hf, φ, ⟨ψ, hψc, hψm, hψ⟩, hfg⟩ := hg
  have hp := lift_add_two_pi φ hψc hψm hψ
  have hge : ∀ t, g (Circle.exp t) = f (𝐞 (ψ t)) := fun t => by
    rw [hfg, hψ, Circle.coe_exp]
  have hne : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) 1, f z = c := by
    rintro ⟨c, h⟩
    have h2 : EqOn f (fun _ => c) (closedBall 0 1) := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact EqOn.of_subset_closure h hf.2 continuousOn_const subset_closure Subset.rfl
    exact hnc ⟨c, fun z => by rw [hfg]; exact h2 (circle_mem_closedBall _)⟩
  refine ⟨?_, hasOpenLightExtension_of_lift hf hne hψc hψm.monotone hp hge⟩
  rintro a b hab ⟨c, h⟩
  refine hne ⟨c, eq_const_of_const_on_arc hf (hψm hab) fun s hs => ?_⟩
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo hab.le hψc.continuousOn hs
  rw [← hge, h t ht]

/-- Constant functions belong to `Ã`. -/
theorem const_mem (c : ℂ) : (fun _ => c) ∈ ReparametrizedDiscAlgebra :=
  ⟨fun _ => c, diffContOnCl_const, Homeomorph.refl _, ⟨id, continuous_id, strictMono_id,
    fun _ => rfl⟩, fun _ => rfl⟩

/-- The first condition of Theorem 2 cannot be left out: some continuous nonconstant function has an
open, light, sense-preserving extension but does not belong to `Ã`. -/
theorem exists_extension_notMem : ∃ g : Circle → ℂ, Continuous g ∧ (¬ ∃ c, ∀ z, g z = c) ∧
    HasOpenLightExtension g ∧ g ∉ ReparametrizedDiscAlgebra := by
  have hπ := Real.pi_pos
  -- the distance to the multiples of `2π`
  set S : Set ℝ := range fun k : ℤ => (k : ℝ) * (2 * π) with hS
  have hSne : S.Nonempty := range_nonempty _
  let χ : ℝ → ℝ := fun t => t - infDist t S
  have hc : Continuous χ := continuous_id.sub (continuous_infDist_pt S)
  have hm : Monotone χ := fun a b hab => by
    have h1 := infDist_le_infDist_add_dist (s := S) (x := b) (y := a)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at h1
    simp only [χ]; linarith
  have hle : ∀ t, infDist (t + 2 * π) S ≤ infDist t S := fun t => by
    refine (le_infDist hSne).2 ?_
    rintro _ ⟨k, rfl⟩
    refine (infDist_le_dist_of_mem (s := S) ⟨k + 1, rfl⟩).trans (le_of_eq ?_)
    rw [Real.dist_eq, Real.dist_eq]; congr 1; push_cast; ring
  have hge : ∀ t, infDist t S ≤ infDist (t + 2 * π) S := fun t => by
    refine (le_infDist hSne).2 ?_
    rintro _ ⟨k, rfl⟩
    refine (infDist_le_dist_of_mem (s := S) ⟨k - 1, rfl⟩).trans (le_of_eq ?_)
    rw [Real.dist_eq, Real.dist_eq]; congr 1; push_cast; ring
  have hp : ∀ t, χ (t + 2 * π) = χ t + 2 * π := fun t => by
    simp only [χ, le_antisymm (hle t) (hge t)]; ring
  have h0 : ∀ t ∈ Ioo 0 π, χ t = 0 := fun t ht => by
    have h1 : infDist t S = t := by
      refine le_antisymm ?_ ((le_infDist hSne).2 ?_)
      · refine (infDist_le_dist_of_mem (s := S) ⟨0, rfl⟩).trans (le_of_eq ?_)
        rw [Real.dist_eq]; simp [abs_of_pos ht.1]
      · rintro _ ⟨k, rfl⟩
        rw [Real.dist_eq]
        rcases le_or_gt k 0 with hk | hk
        · have : (k : ℝ) * (2 * π) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk) (by positivity)
          exact le_trans (by linarith) (le_abs_self _)
        · have : (1 : ℝ) * (2 * π) ≤ k * (2 * π) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
          exact le_trans (by linarith [ht.2]) (neg_le_abs _)
    simp only [χ, h1, sub_self]
  have hq : IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  let g₀ : C(ℝ, ℂ) := ⟨fun t => 𝐞 (χ t), by fun_prop⟩
  have hfac : Function.FactorsThrough g₀ Circle.exp := fun s t hst => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hst
    have hper : Function.Periodic (fun t => 𝐞 (χ t)) (2 * π) := fun t => by
      simp only [hp, e_add_two_pi]
    have := hper.int_mul k t
    change (𝐞 (χ s)) = 𝐞 (χ t)
    rw [hk]; exact this
  let g : C(Circle, ℂ) := hq.lift g₀ hfac
  have hg : ∀ t, g (Circle.exp t) = 𝐞 (χ t) := fun t =>
    DFunLike.congr_fun (hq.lift_comp g₀ hfac) t
  have hnc : ¬ ∃ c, ∀ z, g z = c := by
    rintro ⟨c, h⟩
    -- the value `-1` is taken as well as the value `1`
    have h1 : χ 0 = 0 := by
      simp only [χ]
      rw [infDist_zero_of_mem (s := S) ⟨0, by simp⟩, sub_zero]
    have h2 : χ (0 + 2 * π) = 2 * π := by rw [hp, h1, zero_add]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 0 + 2 * π by linarith)
      hc.continuousOn (show π ∈ Icc (χ 0) (χ (0 + 2 * π)) by
        rw [h1, h2]; exact ⟨hπ.le, by linarith⟩)
    have h3 := (h (Circle.exp 0)).trans (h (Circle.exp t)).symm
    rw [hg, hg, h1, ht, Complex.exp_pi_mul_I] at h3
    norm_num at h3
  refine ⟨g, g.continuous, hnc, ?_, fun hmem => ?_⟩
  · refine hasOpenLightExtension_of_lift (f := fun z => z) differentiable_id.diffContOnCl ?_ hc hm hp
      hg
    rintro ⟨c, h⟩
    have h1 := h 0 (by simp)
    have h2 := h (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    rw [← h1] at h2; norm_num at h2
  · exact (necessity hmem hnc).1 0 π hπ ⟨1, fun t ht => by rw [hg, h0 t ht]; simp⟩

end DiscAlgebraHomeomorphisms
