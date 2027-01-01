import Conjectures.ConstantinescuSewing.BoundaryInjective
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Conformal maps onto the upper half-plane

We transport the results of the previous modules to the upper half-plane, with the boundary point
`∞` of the domain at `∞`. The boundary values are then given by an increasing homeomorphism of `ℝ`.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

/-- The conformal map `Φ` of `D` onto the upper half-plane that takes `z₀` to `i` and `∞` to `∞`,
its inverse `F`, and the boundary values `X` in the parameter of the boundary curve `σ`. -/
structure HMap (D : Set ℂ) (σ : ℝ → ℂ) (Q : Set ℝ) (z₀ : ℂ) (Φ F : ℂ → ℂ) (X : ℝ → ℝ) : Prop where
  dΦ : DifferentiableOn ℂ Φ D
  dF : DifferentiableOn ℂ F upper
  mΦ : MapsTo Φ D upper
  mF : MapsTo F upper D
  FΦ : ∀ z ∈ D, F (Φ z) = z
  ΦF : ∀ z ∈ upper, Φ (F z) = z
  base : Φ z₀ = I
  X_cont : Continuous X
  X_mono : StrictMono X
  X_surj : Function.Surjective X
  F_lim : ∀ τ, Tendsto F (𝓝[upper] (X τ : ℂ)) (𝓝 (σ τ))
  Φ_lim : ∀ τ, Tendsto Φ (𝓝[D] (σ τ)) (𝓝 (X τ : ℂ))
  F_inf : Tendsto F (cocompact ℂ ⊓ 𝓟 upper) (cocompact ℂ)
  Φ_inf : Tendsto Φ (cocompact ℂ ⊓ 𝓟 D) (cocompact ℂ)
  reg : ∀ τ, τ ∉ Q → ∃ δ > 0, ∃ χ P : ℂ → ℂ,
    DifferentiableOn ℂ χ (ball (τ : ℂ) δ) ∧ InjOn χ (ball (τ : ℂ) δ) ∧
    (∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) δ → χ x = σ x) ∧
    (∀ z ∈ ball (τ : ℂ) δ, 0 < z.im → χ z ∈ D) ∧
    (∀ z ∈ ball (τ : ℂ) δ, z.im < 0 → χ z ∉ D) ∧
    DifferentiableOn ℂ P (ball (τ : ℂ) δ) ∧
    (∀ z ∈ ball (τ : ℂ) δ, 0 < z.im → Φ (χ z) = P z) ∧
    (∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) δ → P x = X x ∧ ∃ d : ℝ, 0 < d ∧ HasDerivAt P d x)

/-- A holomorphic extension of a real function gives its derivative. -/
lemma hasDerivAt_of_complex {P : ℂ → ℂ} {X : ℝ → ℝ} {x d : ℝ} (hP : HasDerivAt P d x)
    (h : ∀ᶠ t : ℝ in 𝓝 x, P t = X t) : HasDerivAt X d x := by
  have h1 : HasDerivAt (fun t : ℝ => (P t).re) d x := by
    simpa using hP.real_of_complex
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h] with t ht
  rw [ht, ofReal_re]

lemma eventually_real_mem_ball {x : ℝ} {c : ℂ} {δ : ℝ} (hx : (x : ℂ) ∈ ball c δ) :
    ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball c δ :=
  continuous_ofReal.continuousAt.eventually_mem (isOpen_ball.mem_nhds hx)

section Moebius

private noncomputable def T (e y : ℂ) : ℂ := I * (e + y) / (e - y)
private noncomputable def S (e z : ℂ) : ℂ := e * (z - I) / (z + I)

private lemma S_den {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro h
  have := congrArg im h
  simp at this; linarith

private lemma T_S {e z : ℂ} (he : e ≠ 0) (hz : 0 ≤ z.im) : T e (S e z) = z := by
  have h1 := S_den hz
  have h2 : e - e * (z - I) / (z + I) = e * (2 * I) / (z + I) := by field_simp; ring
  have h3 : e + e * (z - I) / (z + I) = e * (2 * z) / (z + I) := by field_simp; ring
  rw [T, S, h2, h3]
  have := I_ne_zero
  field_simp

private lemma S_T {e y : ℂ} (he : e ≠ 0) (hy : e ≠ y) : S e (T e y) = y := by
  have h1 : e - y ≠ 0 := sub_ne_zero.2 hy
  have h2 : I * (e + y) / (e - y) + I = I * (2 * e) / (e - y) := by field_simp; ring
  have h3 : I * (e + y) / (e - y) - I = I * (2 * y) / (e - y) := by field_simp; ring
  rw [T, S, h2, h3]
  have := I_ne_zero
  field_simp

private lemma T_im {e y : ℂ} (he : ‖e‖ = 1) (hy : e ≠ y) :
    (T e y).im = (1 - ‖y‖ ^ 2) / ‖e - y‖ ^ 2 := by
  have h1 : e - y ≠ 0 := sub_ne_zero.2 hy
  have h2 : normSq (e - y) ≠ 0 := normSq_eq_zero.not.2 h1
  have h3 : normSq e = 1 := by rw [normSq_eq_norm_sq, he]; norm_num
  rw [T, div_im, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  rw [← sub_div]
  congr 1
  rw [← h3]
  simp only [normSq_apply, mul_im, mul_re, I_re, I_im, add_re, add_im, sub_re, sub_im]
  ring

private lemma S_norm {e z : ℂ} (he : ‖e‖ = 1) (hz : 0 < z.im) : ‖S e z‖ < 1 := by
  have h1 := S_den hz.le
  rw [S, norm_div, norm_mul, he, one_mul, div_lt_one (norm_pos_iff.2 h1)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← normSq_eq_norm_sq, normSq_apply, ← normSq_eq_norm_sq, normSq_apply]
  simp; nlinarith

private lemma S_norm_real {e : ℂ} (he : ‖e‖ = 1) (x : ℝ) : ‖S e x‖ = 1 := by
  have h1 : (x : ℂ) + I ≠ 0 := S_den (by simp)
  rw [S, norm_div, norm_mul, he, one_mul, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1)]
  have : (x : ℂ) + I = (starRingEnd ℂ) (x - I) := by simp
  rw [this, norm_conj]

private lemma S_ne {e z : ℂ} (he : e ≠ 0) (hz : 0 ≤ z.im) : e ≠ S e z := by
  have h1 := S_den hz
  rw [S, Ne, eq_div_iff h1]
  intro h
  have : e * (2 * I) = 0 := by linear_combination h
  simp [he] at this

private lemma T_hasDerivAt {e y : ℂ} (hy : e ≠ y) :
    HasDerivAt (T e) (2 * I * e / (e - y) ^ 2) y := by
  have h1 : e - y ≠ 0 := sub_ne_zero.2 hy
  have h2 := (((hasDerivAt_id y).const_add e).const_mul I).fun_div ((hasDerivAt_id y).const_sub e) h1
  refine HasDerivAt.congr_deriv (f := T e) h2 ?_
  congr 1
  simp only [id]; ring

private lemma S_cont {e z : ℂ} (hz : 0 ≤ z.im) : ContinuousAt (S e) z :=
  ContinuousAt.div (by fun_prop) (by fun_prop) (S_den hz)

end Moebius

variable {D : Set ℂ} {σ : ℝ → ℂ} {Q : Set ℝ}

theorem CutDomain.exists_hMap (h : CutDomain D σ Q) {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    ∃ Φ F X, HMap D σ Q z₀ Φ F X := by
  obtain ⟨f, g, m, hf0⟩ := h.exists_discMap hz₀
  obtain ⟨H, hHc, hHi, hHb, hHs, hHt⟩ := h.exists_extension m
  choose b hb1 hb2 using hHt
  set e := b OnePoint.infty with he
  have he1 : ‖e‖ = 1 := hb1 _
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he1]; exact one_ne_zero)
  have hHe : H e = 0 := hb2 _
  have hmem1 : ∀ y : ℂ, ‖y‖ = 1 → y ∈ closedBall (0 : ℂ) 1 := fun y hy => by simpa using hy.le
  -- continuity of the inverse of `H`
  have hinv : ∀ {l : Filter ℂ} {u : ℂ → ℂ} {y : ℂ}, (∀ᶠ z in l, u z ∈ closedBall (0 : ℂ) 1) →
      y ∈ closedBall (0 : ℂ) 1 → Tendsto (fun z => H (u z)) l (𝓝 (H y)) → Tendsto u l (𝓝 y) := by
    intro l u y hu hy ht
    refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hu ?_
    intro y' hy' hc
    obtain ⟨U, hU, hUc⟩ := mapClusterPt_iff_ultrafilter.1 hc
    have h1 : Tendsto u U (𝓝[closedBall 0 1] y') := tendsto_nhdsWithin_iff.2 ⟨hUc, hU hu⟩
    exact hHi hy' hy (tendsto_nhds_unique ((hHc y' hy').tendsto.comp h1) (ht.mono_left hU))
  have hbc : Continuous (fun τ : ℝ => b τ) := by
    rw [continuous_iff_continuousAt]
    intro τ
    have h1 : Tendsto (fun z : ℂ => b (z.re : ℝ)) (𝓝 (τ : ℂ)) (𝓝 (b τ)) := by
      refine hinv (Eventually.of_forall fun z => hmem1 _ (hb1 _)) (hmem1 _ (hb1 _)) ?_
      simp only [hb2]
      have : Continuous fun z : ℂ => shat σ ((z.re : ℝ) : OnePoint ℝ) :=
        h.shat_cont.comp (OnePoint.continuous_coe.comp continuous_re)
      simpa using this.tendsto (τ : ℂ)
    have h2 := h1.comp (continuous_ofReal.tendsto τ)
    simpa [Function.comp_def, ContinuousAt] using h2
  have hbe : ∀ τ : ℝ, e ≠ b τ := by
    intro τ h1
    have h2 := congrArg H h1
    rw [hHe, hb2] at h2
    exact J_ne_zero (h.re_nonneg τ) h2.symm
  have hfe : ∀ y ∈ ball (0 : ℂ) 1, e ≠ y := by
    rintro y hy rfl
    rw [mem_ball_zero_iff, he1] at hy
    exact lt_irrefl _ hy
  have hTim : ∀ τ : ℝ, (T e (b τ)).im = 0 := by
    intro τ; rw [T_im he1 (hbe τ), hb1]; simp
  set X : ℝ → ℝ := fun τ => (T e (b τ)).re with hX
  have hXT : ∀ τ, (X τ : ℂ) = T e (b τ) := fun τ => by
    apply Complex.ext <;> simp [hX, hTim]
  have hSX : ∀ τ, S e (X τ) = b τ := fun τ => by rw [hXT, S_T he0 (hbe τ)]
  have hTc : ∀ {y}, e ≠ y → ContinuousAt (T e) y := fun hy => (T_hasDerivAt hy).continuousAt
  have hXc : Continuous X := by
    rw [continuous_iff_continuousAt]
    intro τ
    exact continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun τ : ℝ => b τ) (hTc (hbe τ)) hbc.continuousAt)
  have hXi : Function.Injective X := by
    intro τ τ' hττ
    have h1 : b τ = b τ' := by rw [← hSX, ← hSX, hττ]
    have h2 := congrArg H h1
    rw [hb2, hb2] at h2
    exact OnePoint.coe_injective (h.shat_inj h2)
  have hXs : Function.Surjective X := by
    intro x
    have h1 := S_norm_real he1 x
    obtain ⟨t, ht⟩ := hHs _ h1
    have h2 : S e x = b t := hHi (hmem1 _ h1) (hmem1 _ (hb1 _)) (by rw [ht, hb2])
    induction t using OnePoint.rec with
    | infty => exact absurd h2.symm (S_ne he0 (by simp))
    | coe τ =>
      refine ⟨τ, ?_⟩
      have h3 := hXT τ
      rw [← h2, T_S he0 (by simp)] at h3
      exact_mod_cast h3
  have hSb : MapsTo (S e) upper (ball 0 1) := fun z hz => by simpa using S_norm he1 hz
  have hHJ : ∀ w ∈ D, H (f w) = J w := fun w hw => by rw [hHb _ (m.mf hw), m.gf w hw]
  have hf_lim : ∀ τ : ℝ, Tendsto f (𝓝[D] (σ τ)) (𝓝 (b τ)) := by
    intro τ
    refine hinv ?_ (hmem1 _ (hb1 _)) ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw using ball_subset_closedBall (m.mf hw)
    · rw [hb2]
      have h1 : Tendsto J (𝓝[D] (σ τ)) (𝓝 (J (σ τ))) :=
        (J_cont (h.re_nonneg τ)).tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hHJ w hw).symm
  have hreg : ∀ τ, τ ∉ Q → ∃ δ > 0, ∃ χ P : ℂ → ℂ,
      DifferentiableOn ℂ χ (ball (τ : ℂ) δ) ∧ InjOn χ (ball (τ : ℂ) δ) ∧
      (∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) δ → χ x = σ x) ∧
      (∀ z ∈ ball (τ : ℂ) δ, 0 < z.im → χ z ∈ D) ∧
      (∀ z ∈ ball (τ : ℂ) δ, z.im < 0 → χ z ∉ D) ∧
      DifferentiableOn ℂ P (ball (τ : ℂ) δ) ∧
      (∀ z ∈ ball (τ : ℂ) δ, 0 < z.im → T e (f (χ z)) = P z) ∧
      (∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) δ → P x = X x ∧ ∃ d : ℝ, 0 < d ∧ HasDerivAt P d x) := by
    intro τ hτ
    obtain ⟨δ, χ, G, hl⟩ := (h.regular τ hτ).localData h.notMem m
    have hE : ∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) δ → exp (I * G x) = b x := by
      intro x hx
      have h1 : Tendsto (fun y : ℝ => (x + y * I : ℂ)) (𝓝[>] 0) (𝓝 x) := by
        have : Tendsto (fun y : ℝ => (x + y * I : ℂ)) (𝓝 0) (𝓝 (x + (0 : ℝ) * I)) :=
          Continuous.tendsto (by fun_prop) 0
        simpa using this.mono_left nhdsWithin_le_nhds
      have h2 : ∀ᶠ y : ℝ in 𝓝[>] 0, (x + y * I : ℂ) ∈ ball (τ : ℂ) δ ∧ 0 < (x + y * I : ℂ).im := by
        filter_upwards [h1.eventually_mem (isOpen_ball.mem_nhds hx), self_mem_nhdsWithin]
          with y hy hy2 using ⟨hy, by simpa using hy2⟩
      have hG : ContinuousAt (fun z => exp (I * G z)) x := by
        have := hl.dG.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
        fun_prop
      have h3 := hG.tendsto.comp h1
      have h4 : Tendsto (fun y : ℝ => χ (x + y * I)) (𝓝[>] 0) (𝓝[D] (σ x)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, h2.mono fun y hy => hl.χD _ hy.1 hy.2⟩
        rw [← hl.χσ x hx]
        exact (hl.dχ.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp h1
      refine tendsto_nhds_unique (h3.congr' ?_) ((hf_lim x).comp h4)
      filter_upwards [h2] with y hy using (hl.eq _ hy.1 hy.2).symm
    have hτm := mem_ball_self (x := (τ : ℂ)) hl.pos
    have hev : ∀ᶠ z in 𝓝 (τ : ℂ), z ∈ ball (τ : ℂ) δ ∧ e ≠ exp (I * G z) := by
      refine Filter.Eventually.and (isOpen_ball.mem_nhds hτm) ?_
      have hG : ContinuousAt (fun z => exp (I * G z)) τ := by
        have := hl.dG.continuousOn.continuousAt (isOpen_ball.mem_nhds hτm)
        fun_prop
      have h1 : {y : ℂ | e ≠ y} ∈ 𝓝 (exp (I * G τ)) := by
        rw [hE τ hτm]; exact isOpen_ne.mem_nhds (Ne.symm (hbe τ)) |> fun h => by
          simpa [ne_comm] using h
      exact hG.eventually_mem h1
    obtain ⟨δ', hδ', hδ2⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hs : ball (τ : ℂ) δ' ⊆ ball (τ : ℂ) δ := fun z hz => (hδ2 z hz).1
    refine ⟨δ', hδ', χ, fun z => T e (exp (I * G z)), hl.dχ.mono hs, hl.iχ.mono hs,
      fun x hx => hl.χσ x (hs hx), fun z hz => hl.χD z (hs hz), fun z hz => hl.χD' z (hs hz),
      fun z hz => ?_, fun z hz hz2 => by rw [hl.eq z (hs hz) hz2], fun x hx => ?_⟩
    · have h1 : DifferentiableAt ℂ G z := hl.dG.differentiableAt (isOpen_ball.mem_nhds (hs hz))
      have h2 : DifferentiableAt ℂ (fun z => exp (I * G z)) z := (h1.const_mul I).cexp
      exact ((T_hasDerivAt (hδ2 z hz).2).differentiableAt.comp z h2).differentiableWithinAt
    · refine ⟨by simp only; rw [hE x (hs hx), ← hXT], ?_⟩
      obtain ⟨d, hd, hd2⟩ := hl.deriv x (hs hx)
      have hne := hbe x
      have h1 : HasDerivAt (fun z => exp (I * G z)) (b x * (I * d)) x := by
        have := (hd2.const_mul I).cexp
        rwa [hE x (hs hx)] at this
      have h2 : HasDerivAt (T e) (2 * I * e / (e - b x) ^ 2) (exp (I * G x)) := by
        rw [hE x (hs hx)]; exact T_hasDerivAt hne
      have h3 := h2.comp (x : ℂ) h1
      have hpos : 0 < ‖e - b x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      refine ⟨2 / ‖e - b x‖ ^ 2 * d, by positivity, ?_⟩
      refine h3.congr_deriv ?_
      have hbx0 : b x ≠ 0 := norm_ne_zero_iff.1 (by rw [hb1]; exact one_ne_zero)
      have h4 : ((‖e - b x‖ : ℂ)) ^ 2 * (e * b x) = -(e - b x) ^ 2 := by
        rw [← mul_conj', map_sub]
        have e1 : e * (starRingEnd ℂ) e = 1 := by rw [mul_conj', he1]; simp
        have e2 : b x * (starRingEnd ℂ) (b x) = 1 := by rw [mul_conj', hb1]; simp
        linear_combination (e - b x) * b x * e1 - (e - b x) * e * e2
      have h5 : (‖e - b x‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have h6 : e - b x ≠ 0 := sub_ne_zero.2 hne
      push_cast
      field_simp
      have hI : I ^ 2 = -1 := I_sq
      rw [hI]
      linear_combination (-(d : ℂ)) * h4
  have hXmono : StrictMono X := by
    rcases hXc.strictMono_of_inj hXi with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨τ, hτ⟩ := (h.countable.dense_compl ℝ).nonempty
      obtain ⟨δ, hδ, χ, P, -, -, -, -, -, -, -, hP⟩ := hreg τ hτ
      have hm := mem_ball_self (x := (τ : ℂ)) hδ
      obtain ⟨-, d, hd, hd2⟩ := hP τ hm
      have h2 := hasDerivAt_of_complex hd2
        ((eventually_real_mem_ball hm).mono fun t ht => (hP t ht).1)
      have h3 := h1.antitone.deriv_nonpos (x := τ)
      rw [h2.deriv] at h3
      linarith
  refine ⟨fun z => T e (f z), fun z => g (S e z), X, ?_, ?_, ?_, fun z hz => m.mg (hSb hz), ?_, ?_,
    ?_, hXc, hXmono, hXs, ?_, ?_, ?_, ?_, hreg⟩
  · intro z hz
    exact ((T_hasDerivAt (hfe _ (m.mf hz))).differentiableAt).comp_differentiableWithinAt z (m.df z hz)
  · refine m.dg.comp (fun z hz => ?_) hSb
    have h1 : DifferentiableAt ℂ (fun z => e * (z - I) / (z + I)) z :=
      DifferentiableAt.fun_div (by fun_prop) (by fun_prop) (S_den (mem_upper.1 hz).le)
    exact h1.differentiableWithinAt
  · intro z hz
    have h1 := m.mf hz
    rw [mem_upper, T_im he1 (hfe _ h1)]
    have h2 : ‖f z‖ < 1 := by simpa using h1
    have h3 : 0 < ‖e - f z‖ := norm_pos_iff.2 (sub_ne_zero.2 (hfe _ h1))
    have : ‖f z‖ ^ 2 < 1 := by nlinarith [norm_nonneg (f z)]
    exact div_pos (by linarith) (by positivity)
  · intro z hz
    rw [S_T he0 (hfe _ (m.mf hz)), m.gf z hz]
  · intro z hz
    rw [m.fg _ (hSb hz), T_S he0 (mem_upper.1 hz).le]
  · simp only [hf0, T, add_zero, sub_zero]; field_simp
  · intro τ
    have h1 : Tendsto (S e) (𝓝[upper] (X τ : ℂ)) (𝓝[closedBall 0 1] (b τ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hSX]
        exact (S_cont (by simp)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using ball_subset_closedBall (hSb hz)
    have h2 := (hHc _ (hmem1 _ (hb1 _))).tendsto.comp h1
    rw [hb2] at h2
    have h3 := (h2.inv₀ (J_ne_zero (h.re_nonneg τ))).sub_const 1
    rw [shat_coe, J_inv] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Function.comp_apply]
    rw [hHb _ (hSb hz), J_inv]
  · intro τ
    rw [hXT]
    exact (hTc (hbe τ)).tendsto.comp (hf_lim τ)
  · have h1 : Tendsto (S e) (cocompact ℂ ⊓ 𝓟 upper) (𝓝[closedBall 0 1] e) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Tendsto (fun z => e - e * (2 * I) * (z + I)⁻¹) (cocompact ℂ) (𝓝 (e - e * (2 * I) * 0)) := by
          have h3 : Tendsto (fun z : ℂ => z + I) (cocompact ℂ) (cocompact ℂ) :=
            (Homeomorph.addRight I).isClosedEmbedding.tendsto_cocompact
          rw [← Metric.cobounded_eq_cocompact] at h3 ⊢
          exact ((tendsto_inv₀_cobounded.comp h3).const_mul _).const_sub e
        rw [mul_zero, sub_zero] at h2
        refine (h2.mono_left inf_le_left).congr' ?_
        filter_upwards [mem_inf_of_right (mem_principal_self upper)] with z hz
        have := S_den (mem_upper.1 hz).le
        rw [S]; field_simp; ring
      · filter_upwards [mem_inf_of_right (mem_principal_self upper)] with z hz
          using ball_subset_closedBall (hSb hz)
    have h2 := (hHc _ (hmem1 _ he1)).tendsto.comp h1
    rw [hHe] at h2
    have h3 : Tendsto (fun z => H (S e z)) (cocompact ℂ ⊓ 𝓟 upper) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self upper)] with z hz
      rw [hHb _ (hSb hz)]
      exact J_ne_zero (h.re_pos _ (m.mg (hSb hz))).le
    have h4 := tendsto_inv₀_nhdsNE_zero.comp h3
    rw [Metric.cobounded_eq_cocompact] at h4
    have h5 := ((Homeomorph.subRight (1 : ℂ)).isClosedEmbedding.tendsto_cocompact).comp h4
    refine h5.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self upper)] with z hz
    simp only [Function.comp_apply, Homeomorph.coe_subRight]
    rw [hHb _ (hSb hz), J_inv]
  · have h1 : Tendsto f (cocompact ℂ ⊓ 𝓟 D) (𝓝 e) := by
      refine hinv ?_ (hmem1 _ he1) ?_
      · filter_upwards [mem_inf_of_right (mem_principal_self D)] with w hw
          using ball_subset_closedBall (m.mf hw)
      · rw [hHe]
        refine (J_tendsto.mono_left inf_le_left).congr' ?_
        filter_upwards [mem_inf_of_right (mem_principal_self D)] with w hw using (hHJ w hw).symm
    have h2 : Tendsto (fun w => (e - f w) / (2 * e * I)) (cocompact ℂ ⊓ 𝓟 D) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (h1.const_sub e).div_const (2 * e * I)
      · filter_upwards [mem_inf_of_right (mem_principal_self D)] with w hw
        refine div_ne_zero (sub_ne_zero.2 (hfe _ (m.mf hw))) ?_
        simp [he0]
    have h4 := tendsto_inv₀_nhdsNE_zero.comp h2
    rw [Metric.cobounded_eq_cocompact] at h4
    have h5 := ((Homeomorph.subRight I).isClosedEmbedding.tendsto_cocompact).comp h4
    refine h5.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self D)] with w hw
    have h6 : e - f w ≠ 0 := sub_ne_zero.2 (hfe _ (m.mf hw))
    simp only [Function.comp_apply, Homeomorph.coe_subRight, T]
    field_simp
    ring

end ConstantinescuSewing
