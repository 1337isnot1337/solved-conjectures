import Conjectures.DiscAlgebraHomeomorphisms.ArcConstant
import Conjectures.DiscAlgebraHomeomorphisms.LocalWinding
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# The conditions of Theorem 2 are sufficient

Stoïlow's factorisation is an explicit hypothesis here.  It writes the extension as `f ∘ e`.  The
homeomorphism `e` of the open disc extends to a homeomorphism of the closed disc.
-/

open Set Filter Topology Metric
open scoped Real

namespace DiscAlgebraHomeomorphisms

/-- The point of the circle with angle `t`, as a complex number. -/
local notation "𝐞" t => Complex.exp (((t : ℝ) : ℂ) * Complex.I)

/-- The angle function of a homeomorphism of the circle.  It is strictly increasing, or it is
strictly decreasing and the curve `t ↦ φ (e^{it})` has winding number `-1`. -/
theorem sense_dichotomy (φ : Circle ≃ₜ Circle) :
    SensePreservingHomeo φ ∨ HasWinding (fun t => (φ (Circle.exp t) : ℂ)) (-1) := by
  let c : C(ℝ, Circle) := ⟨fun t => φ (Circle.exp t), φ.continuous.comp Circle.exp.continuous⟩
  obtain ⟨u₀, hu₀⟩ := Circle.exp_surjective (φ (Circle.exp 0))
  obtain ⟨ψ, ⟨-, hψ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c 0 u₀ hu₀
  have hψe : ∀ t, φ (Circle.exp t) = Circle.exp (ψ t) := fun t => (congrFun hψ t).symm
  have hinj : Function.Injective ψ := by
    -- the lift of `φ⁻¹` is a left inverse of `ψ`
    let c' : C(ℝ, Circle) :=
      ⟨fun t => φ.symm (Circle.exp t), φ.symm.continuous.comp Circle.exp.continuous⟩
    obtain ⟨ψ', ⟨h0, hψ'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c' (ψ 0) 0
      (by change Circle.exp 0 = φ.symm (Circle.exp (ψ 0)); rw [← hψe, φ.symm_apply_apply])
    have hcomp : ∀ t, Circle.exp (ψ' (ψ t)) = Circle.exp t := fun t => by
      have := congrFun hψ' (ψ t)
      change Circle.exp (ψ' (ψ t)) = φ.symm (Circle.exp (ψ t)) at this
      rw [this, ← hψe, φ.symm_apply_apply]
    have hid : ∀ t, ψ' (ψ t) = t := by
      let i : C(ℝ, Circle) := Circle.exp
      obtain ⟨Ψ, -, huniq⟩ :=
        Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts i 0 0 rfl
      have h1 := huniq (ψ'.comp ψ) ⟨h0, funext hcomp⟩
      have h2 := huniq (ContinuousMap.id ℝ) ⟨rfl, rfl⟩
      exact fun t => DFunLike.congr_fun (h1.trans h2.symm) t
    exact Function.LeftInverse.injective hid
  rcases ψ.continuous.strictMono_of_inj hinj with hm | hm
  · exact Or.inl ⟨ψ, ψ.continuous, hm, hψe⟩
  · right
    have hneg : ∀ t, (φ.trans (Homeomorph.inv Circle)) (Circle.exp t) = Circle.exp (-ψ t) :=
      fun t => by
        change (φ (Circle.exp t))⁻¹ = _
        rw [hψe, Circle.exp_neg]
    have hp := lift_add_two_pi (φ.trans (Homeomorph.inv Circle)) (ψ := fun t => -ψ t)
      ψ.continuous.neg hm.neg hneg
    refine (HasWinding.of_angle ψ.continuous (n := -1) fun t => ?_).congr fun t => by
      rw [hψe, Circle.coe_exp]
    push_cast; linarith [hp t]

/-- The homeomorphism of the open disc in the factorisation extends to the closed disc. -/
theorem exists_closed_extension {e : OpenPartialHomeomorph ℂ ℂ} (hs : e.source = ball 0 1)
    (ht : e.target = ball 0 1) {f F : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hne : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) 1, f z = c) (hF : ContinuousOn F (closedBall 0 1))
    (hFf : ∀ z ∈ ball (0 : ℂ) 1, F z = f (e z))
    (hnc : ∀ a b : ℝ, a < b → ¬ ∃ c, ∀ t ∈ Ioo a b, F (𝐞 t) = c) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, H z = e z) ∧
      (∀ ζ, ‖ζ‖ = 1 → ‖H ζ‖ = 1) ∧ InjOn H (closedBall 0 1) := by
  have hcle : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1) := (closure_ball _ one_ne_zero).ge
  have hec : ContinuousOn e (ball 0 1) := by rw [← hs]; exact e.continuousOn
  have hHe : ∀ z ∈ ball (0 : ℂ) 1, extendFrom (ball 0 1) e z = e z := extendFrom_extends hec
  have hlim : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∃ y, Tendsto e (𝓝[ball 0 1] ζ) (𝓝 y) := by
    intro ζ hζ
    rcases (mem_closedBall_zero_iff.1 hζ).lt_or_eq with h | h
    · exact ⟨e ζ, hec ζ (mem_ball_zero_iff.2 h)⟩
    · exact exists_boundary_limit hs ht hf hne hF hFf h
  have hHt : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      Tendsto e (𝓝[ball 0 1] ζ) (𝓝 (extendFrom (ball 0 1) e ζ)) := fun ζ hζ =>
    tendsto_extendFrom (hlim ζ hζ)
  have hHc : ContinuousOn (extendFrom (ball 0 1) e) (closedBall 0 1) :=
    continuousOn_extendFrom hcle hlim
  set H := extendFrom (ball (0 : ℂ) 1) e with hH
  have hH1 : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖H ζ‖ = 1 := fun ζ hζ => by
    have := ball_neBot hζ
    exact norm_eq_one_of_mem_closure hs ht hζ fun r hr =>
      mem_closure_of_tendsto (hHt ζ (mem_closedBall_zero_iff.2 hζ.le)) (nearImage_mem hr)
  have hHb : ∀ z ∈ ball (0 : ℂ) 1, H z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [hHe z hz, ← ht]; exact e.map_source (by rw [hs]; exact hz)
  refine ⟨H, hHc, hHe, hH1, ?_⟩
  -- injectivity on the circle
  have hcirc : ∀ ζ₁ ζ₂ : ℂ, ‖ζ₁‖ = 1 → ‖ζ₂‖ = 1 → H ζ₁ = H ζ₂ → ζ₁ = ζ₂ := by
    intro ζ₁ ζ₂ h1 h2 h12
    by_contra hneq
    set η := H ζ₁ with hη
    have hη1 : ‖η‖ = 1 := hH1 _ h1
    have hs' : e.symm.source = ball 0 1 := ht
    have ht' : e.symm.target = ball 0 1 := hs
    have hcl : ∀ ζ : ℂ, ‖ζ‖ = 1 → H ζ = η → ∀ r > 0, ζ ∈ closure (nearImage e.symm η r) := by
      intro ζ hζ hζη r hr
      have := ball_neBot hζ
      have h3 := hHt ζ (mem_closedBall_zero_iff.2 hζ.le)
      rw [hζη] at h3
      have h4 : Tendsto id (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 ζ) := tendsto_id.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h4 ?_
      filter_upwards [h3 (ball_mem_nhds η hr), self_mem_nhdsWithin] with z hz hzb
      refine ⟨e z, ⟨?_, hz⟩, e.left_inv (by rw [hs]; exact hzb)⟩
      rw [← hHe z hzb]; exact hHb z hzb
    obtain ⟨p, q, hpq, hsw⟩ := exists_swept_arc (S := nearImage e.symm η)
      (fun r _ => nearImage_preconnected hs' η r) (fun r r' h => nearImage_mono η h)
      (fun ρ hρ => nearImage_norm hs' ht' hη1 hρ) h1 h2 hneq (hcl ζ₁ h1 rfl) (hcl ζ₂ h2 h12.symm)
    have harc : ∀ θ ∈ Ioo p q, H (𝐞 θ) = η := by
      intro θ hθ
      refine eq_of_forall_dist_le fun ε hε => ?_
      have hm : (𝐞 θ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (norm_e θ).le
      obtain ⟨δ, hδ, hδH⟩ := Metric.continuousWithinAt_iff.1 (hHc _ hm) (ε / 2) (half_pos hε)
      obtain ⟨r, hr, hrS⟩ := nearImage_norm hs' ht' hη1 (show 1 - δ < 1 by linarith)
      obtain ⟨ρ, hρ, hρS⟩ := hsw (min r (ε / 2)) (lt_min hr (half_pos hε)) θ hθ
      have hn : ‖(ρ : ℂ) * 𝐞 θ‖ = ρ := by
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      have h3 := hrS _ (nearImage_mono η (min_le_left _ _) hρS)
      have h4 := nearImage_subset hs' ht' _ _ hρS
      have h4' := mem_ball_zero_iff.1 h4
      rw [hn] at h3 h4'
      have h5 := hδH (ball_subset_closedBall h4) (by
        rw [dist_eq_norm, ← sub_one_mul, norm_mul, norm_e, mul_one, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith)
      obtain ⟨w, ⟨hw, hwη⟩, hwe⟩ := hρS
      have h6 : H (ρ * 𝐞 θ) = w := by
        rw [hHe _ h4, ← hwe]; exact e.right_inv (by rw [ht]; exact hw)
      rw [h6] at h5
      have h7 := (mem_ball.1 hwη).trans_le (min_le_right _ _)
      linarith [dist_triangle_left (H (𝐞 θ)) η w]
    have hconst := const_on_arc hs ht hf hF hFf hHc hHe hη1 harc
    refine hnc p q hpq ⟨F (𝐞 ((p + q) / 2)), fun t ht => ?_⟩
    have hmid : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
    rcases lt_trichotomy t ((p + q) / 2) with h | h | h
    · exact hconst _ ht _ hmid h
    · rw [h]
    · exact (hconst _ hmid _ ht h).symm
  intro z hz w hw h
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz1 | hz1 <;>
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hw1 | hw1
  · rw [hHe z (mem_ball_zero_iff.2 hz1), hHe w (mem_ball_zero_iff.2 hw1)] at h
    exact e.injOn (by rw [hs]; exact mem_ball_zero_iff.2 hz1)
      (by rw [hs]; exact mem_ball_zero_iff.2 hw1) h
  · have h1 := mem_ball_zero_iff.1 (hHb z (mem_ball_zero_iff.2 hz1))
    rw [h, hH1 w hw1] at h1; exact absurd h1 (lt_irrefl _)
  · have h1 := mem_ball_zero_iff.1 (hHb w (mem_ball_zero_iff.2 hw1))
    rw [← h, hH1 z hz1] at h1; exact absurd h1 (lt_irrefl _)
  · exact hcirc z w hz1 hw1 h

/-- The boundary homeomorphism preserves the sense, because `F` does. -/
theorem not_reversing {e : OpenPartialHomeomorph ℂ ℂ} (hs : e.source = ball 0 1)
    (ht : e.target = ball 0 1) {f F H : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hne : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) 1, f z = c)
    (hFf : ∀ z ∈ ball (0 : ℂ) 1, F z = f (e z)) (hFs : SensePreservingInDisc F)
    (hHc : ContinuousOn H (closedBall 0 1)) (hHe : ∀ z ∈ ball (0 : ℂ) 1, H z = e z)
    (hH1 : ∀ ζ, ‖ζ‖ = 1 → ‖H ζ‖ = 1) (hHi : InjOn H (closedBall 0 1)) :
    ¬ HasWinding (fun t => H (𝐞 t)) (-1) := by
  intro hw
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hrb : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, (r : ℂ) * (𝐞 t) ∈ closedBall (0 : ℂ) 1 := by
    intro r hr t
    rw [mem_closedBall_zero_iff, norm_mul, norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1]; exact hr.2
  have hH0 : ‖H 0‖ < 1 := by
    rw [hHe 0 h0, ← mem_ball_zero_iff, ← ht]; exact e.map_source (by rw [hs]; exact h0)
  have hcH : Continuous fun t : ℝ => H (𝐞 t) :=
    hHc.comp_continuous (by fun_prop) fun t => mem_closedBall_zero_iff.2 (norm_e t).le
  -- the winding number about `H 0`
  have h1 : HasWinding (fun t => H (𝐞 t) - H 0) (-1) :=
    hw.of_norm_sub_lt hcH (fun t => by simp only [e_add_two_pi]) (hcH.sub continuous_const)
      (fun t => by simp only [e_add_two_pi]) fun t => by
        rw [sub_sub_cancel_left, norm_neg, hH1 _ (norm_e t)]; exact hH0
  have h2 : ∀ r ∈ Ioc (0 : ℝ) 1, HasWinding (fun t => H (r * 𝐞 t) - H 0) (-1) := by
    intro r hr
    have hsub : Icc r 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hr.1.le
    refine HasWinding.homotopy (γ := fun r t => H (r * 𝐞 t) - H 0) ?_ ?_ ?_
      (right_mem_Icc.2 hr.2) (left_mem_Icc.2 hr.2) (h1.congr fun t => by simp)
    · exact (hHc.comp (by fun_prop) fun p hp => hrb p.1 (hsub hp.1) p.2).sub continuousOn_const
    · intro s _ t; simp only [e_add_two_pi]
    · intro s hs t h
      have h3 := hHi (hrb s (hsub hs) t) (ball_subset_closedBall h0) (sub_eq_zero.1 h)
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hr.1.trans_le hs.1).ne')
        (Complex.exp_ne_zero _) h3
  have hA : AnalyticOnNhd ℂ f (ball 0 1) := hf.analyticOnNhd isOpen_ball
  have he0 : e 0 ∈ ball (0 : ℂ) 1 := by rw [← ht]; exact e.map_source (by rw [hs]; exact h0)
  obtain ⟨k, hk, ρ, hρ, hwind⟩ := exists_winding_factor (hA _ he0) fun hev =>
    hne ⟨_, hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected he0 hev⟩
  obtain ⟨δ, hδ, hδH⟩ := Metric.continuousWithinAt_iff.1 (hHc 0 (ball_subset_closedBall h0)) ρ hρ
  obtain ⟨r, ⟨n, hn, hnw⟩, hr⟩ :=
    ((hFs 0 h0).and (Ioo_mem_nhdsGT (lt_min hδ one_pos))).exists
  have hr1 : r < 1 := hr.2.trans_le (min_le_right _ _)
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr1.le⟩
  have hnr : ∀ t : ℝ, ‖(r : ℂ) * 𝐞 t‖ = r := fun t => by
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hb : ∀ t : ℝ, (r : ℂ) * (𝐞 t) ∈ ball (0 : ℂ) 1 := fun t => by
    rw [mem_ball_zero_iff, hnr]; exact hr1
  have h3 := hwind (fun t => H (r * 𝐞 t))
    (hHc.comp_continuous (by fun_prop) fun t => hrb r hrI t)
    (fun t => by simp only [e_add_two_pi]) (fun t => by
      rw [← hHe 0 h0, ← dist_eq_norm]
      exact hδH (hrb r hrI t) (by
        rw [dist_zero_right, hnr]; exact hr.2.trans_le (min_le_left _ _))) (-1)
    ((h2 r ⟨hr.1, hr1.le⟩).congr fun t => by rw [hHe 0 h0])
  have h4 := h3.unique (hnw.congr fun t => by
    rw [zero_add, hHe _ (hb t), hFf _ (hb t), hFf 0 h0])
  omega

/-- **Theorem 2, sufficiency, without an assumed theorem.** If a function on the circle is not
constant on any arc and has a continuous sense-preserving extension that is already factored as
`f ∘ e`, then it belongs to `Ã`. -/
theorem mem_of_factorisation {g : Circle → ℂ} (hnc : NotConstantOnArcs g) {F f : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (hFg : ∀ z : Circle, F z = g z)
    (hFs : SensePreservingInDisc F) {e : OpenPartialHomeomorph ℂ ℂ} (hs : e.source = ball 0 1)
    (ht : e.target = ball 0 1 ∨ e.target = univ) (hf : DifferentiableOn ℂ f e.target)
    (hFf : ∀ z ∈ ball (0 : ℂ) 1, F z = f (e z)) : g ∈ ReparametrizedDiscAlgebra := by
  have hFarc : ∀ a b : ℝ, a < b → ¬ ∃ c, ∀ t ∈ Ioo a b, F (𝐞 t) = c := by
    rintro a b hab ⟨c, h⟩
    exact hnc a b hab ⟨c, fun t ht => by rw [← hFg, Circle.coe_exp]; exact h t ht⟩
  have hFne : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) 1, F z = c := by
    rintro ⟨c, h⟩
    have h2 : EqOn F (fun _ => c) (closedBall 0 1) := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact EqOn.of_subset_closure h (by rw [closure_ball _ one_ne_zero]; exact hF)
        continuousOn_const subset_closure Subset.rfl
    exact hFarc 0 1 one_pos ⟨c, fun t _ => h2 (mem_closedBall_zero_iff.2 (norm_e t).le)⟩
  have hfne : ¬ ∃ c, ∀ z ∈ e.target, f z = c := by
    rintro ⟨c, h⟩
    exact hFne ⟨c, fun z hz => by rw [hFf z hz]; exact h _ (e.map_source (by rw [hs]; exact hz))⟩
  -- the image is not the whole plane
  replace ht : e.target = ball 0 1 := by
    refine ht.resolve_right fun hu => hfne ?_
    rw [hu, differentiableOn_univ] at hf
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF
    have hb : Bornology.IsBounded (range f) := by
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset ?_
      rintro _ ⟨w, rfl⟩
      have hw : w ∈ e.target := by rw [hu]; trivial
      have hz : e.symm w ∈ ball (0 : ℂ) 1 := by rw [← hs]; exact e.map_target hw
      have := hM _ (ball_subset_closedBall hz)
      rw [hFf _ hz, e.right_inv hw] at this
      exact mem_closedBall_zero_iff.2 this
    exact ⟨f 0, fun z _ => hf.apply_eq_apply_of_bounded hb z 0⟩
  rw [ht] at hf hfne
  obtain ⟨H, hHc, hHe, hH1, hHi⟩ := exists_closed_extension hs ht hf hfne hF hFf hFarc
  have hHb : ∀ z ∈ ball (0 : ℂ) 1, H z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [hHe z hz, ← ht]; exact e.map_source (by rw [hs]; exact hz)
  have hHm : MapsTo H (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ball_subset_closedBall (hHb z (mem_ball_zero_iff.2 h))
    · exact mem_closedBall_zero_iff.2 (hH1 z h).le
  have hHs : SurjOn H (closedBall 0 1) (closedBall 0 1) := by
    have hc : IsClosed (H '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn hHc).isClosed
    have h1 : ball (0 : ℂ) 1 ⊆ H '' closedBall 0 1 := fun w hw => by
      have hw' : w ∈ e.target := by rw [ht]; exact hw
      have hz : e.symm w ∈ ball (0 : ℂ) 1 := by rw [← hs]; exact e.map_target hw'
      exact ⟨_, ball_subset_closedBall hz, by rw [hHe _ hz, e.right_inv hw']⟩
    have h2 := closure_minimal h1 hc
    rwa [closure_ball _ one_ne_zero] at h2
  -- the homeomorphism of the closed disc
  let h₀ : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := hHm.restrict H _ _
  have hh₀ : Function.Bijective h₀ :=
    ⟨hHm.restrict_inj.2 hHi, (hHm.restrict_surjective_iff).2 hHs⟩
  have hh₀c : Continuous h₀ := hHc.mapsToRestrict hHm
  let Θ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    hh₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h₀ hh₀)
  have hΘ : ∀ x, (Θ x : ℂ) = H x := fun x => rfl
  -- the homeomorphism of the circle
  let φ₀ : Circle → Circle := fun z => ⟨H z, mem_sphere_zero_iff_norm.2 (hH1 z (Circle.norm_coe z))⟩
  have hφ₀c : Continuous φ₀ := Continuous.subtype_mk
    (hHc.comp_continuous continuous_subtype_val fun z => circle_mem_closedBall z) _
  have hφ₀ : Function.Bijective φ₀ := by
    refine ⟨fun x y hxy => Subtype.ext (hHi (circle_mem_closedBall x) (circle_mem_closedBall y)
      (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨z, hz, hzy⟩ := hHs (circle_mem_closedBall y)
    have hz1 : ‖z‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h => ?_)
      have := mem_ball_zero_iff.1 (hHb z (mem_ball_zero_iff.2 h))
      rw [hzy, Circle.norm_coe] at this; exact lt_irrefl _ this
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, Subtype.ext hzy⟩
  let φ : Circle ≃ₜ Circle := hφ₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ₀ hφ₀)
  have hφ : ∀ z : Circle, (φ z : ℂ) = H z := fun z => rfl
  have hφs : SensePreservingHomeo φ := (sense_dichotomy φ).resolve_right fun hw =>
    not_reversing hs ht hf hfne hFf hFs hHc hHe hH1 hHi
      (hw.congr fun t => by rw [hφ, Circle.coe_exp])
  -- the disc algebra function
  classical
  let k : ℂ → ℂ := fun w => if h : w ∈ closedBall (0 : ℂ) 1 then F (Θ.symm ⟨w, h⟩) else 0
  have hk : ∀ w : closedBall (0 : ℂ) 1, k w = F (Θ.symm w) := fun w => dite_eq_left w.2
  have hkH : ∀ z ∈ closedBall (0 : ℂ) 1, k (H z) = F z := fun z hz => by
    have h1 := hk (Θ ⟨z, hz⟩)
    rw [Θ.symm_apply_apply] at h1
    exact h1
  refine ⟨k, inDiscAlgebra_iff.2 ⟨?_, ?_⟩, φ, hφs, fun z => ?_⟩
  · refine hf.congr fun w hw => ?_
    have hw' : w ∈ e.target := by rw [ht]; exact hw
    have hz : e.symm w ∈ ball (0 : ℂ) 1 := by rw [← hs]; exact e.map_target hw'
    have h1 := hkH _ (ball_subset_closedBall hz)
    rwa [hHe _ hz, e.right_inv hw', hFf _ hz, e.right_inv hw'] at h1
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (closedBall (0 : ℂ) 1).domRestrict k = fun w => F (Θ.symm w) := funext hk
    rw [this]
    exact hF.comp_continuous (continuous_subtype_val.comp Θ.symm.continuous) fun w => (Θ.symm w).2
  · rw [hφ, hkH _ (circle_mem_closedBall z), hFg]

/-- **Theorem 2, sufficiency.** Assume Stoïlow's factorisation.  A nonconstant function on the
circle that is not constant on any arc and has a continuous extension to the closed disc that is
open, light and sense-preserving in the open disc belongs to `Ã`. -/
theorem sufficiency (hSt : StoilowFactorisation) {g : Circle → ℂ} (hnc : NotConstantOnArcs g)
    (hext : HasOpenLightExtension g) : g ∈ ReparametrizedDiscAlgebra := by
  obtain ⟨F, hF, hFg, hFo, hFl, hFs⟩ := hext
  obtain ⟨e, f, hs, ht, hf, hFf⟩ := hSt F (hF.mono ball_subset_closedBall) hFo hFl
  exact mem_of_factorisation hnc hF hFg hFs hs ht hf hFf

end DiscAlgebraHomeomorphisms
