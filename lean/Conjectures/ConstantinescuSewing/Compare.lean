import Conjectures.ConstantinescuSewing.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Monotonicity of harmonic measure

The harmonic measure at `z₀` of the boundary arc between the parameters `a < b` is
`(θ b - θ a) / π`, where `θ = arctan ∘ X` and `X` are the boundary values of the conformal map onto
the upper half-plane that takes `z₀` to `i`. We prove the comparison of harmonic measures in a
domain and a larger domain from the Schwarz lemma at the boundary.
-/

open Set Filter Topology Metric Complex MeasureTheory

namespace ConstantinescuSewing

/-- The Schwarz–Pick lemma for a self-map of the upper half-plane that fixes `i`. -/
lemma pick_at_I {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upper) (hm : MapsTo g upper upper)
    (h0 : g I = I) {z : ℂ} (hz : 0 < z.im) :
    z.im / ‖z + I‖ ^ 2 ≤ (g z).im / ‖g z + I‖ ^ 2 := by
  set S : ℂ → ℂ := fun y => I * (1 + y) / (1 - y)
  have hden : ∀ y ∈ ball (0 : ℂ) 1, 1 - y ≠ 0 := by
    intro y hy h
    rw [← sub_eq_zero.1 h] at hy
    simp at hy
  have hS : MapsTo S (ball 0 1) upper := by
    intro y hy
    have h1 := normSq_pos.2 (hden y hy)
    have h2 : normSq y < 1 := by
      rw [normSq_eq_norm_sq]
      have : ‖y‖ < 1 := by simpa using hy
      nlinarith [norm_nonneg y]
    have h3 : (S y).im = (1 - normSq y) / normSq (1 - y) := by
      simp only [S, div_im]
      rw [← sub_div]
      congr 1
      simp only [normSq_apply, mul_im, mul_re, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re,
        one_im]
      ring
    rw [mem_upper, h3]
    exact div_pos (by linarith) h1
  have hden2 : ∀ w ∈ upper, w + I ≠ 0 := by
    intro w hw h
    have := congrArg im h
    have hw' := mem_upper.1 hw
    simp at this; linarith
  have key : ∀ w ∈ upper, 1 - ‖(w - I) / (w + I)‖ ^ 2 = 4 * (w.im / ‖w + I‖ ^ 2) := by
    intro w hw
    have h1 : normSq (w + I) ≠ 0 := normSq_eq_zero.not.2 (hden2 w hw)
    rw [norm_div, div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    field_simp
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]
    ring
  have hlt : ∀ w ∈ upper, ‖(w - I) / (w + I)‖ < 1 := by
    intro w hw
    have h1 := key w hw
    have h2 : 0 < w.im / ‖w + I‖ ^ 2 :=
      div_pos hw (by have := norm_pos_iff.2 (hden2 w hw); positivity)
    nlinarith [norm_nonneg ((w - I) / (w + I))]
  have hSd : DifferentiableOn ℂ S (ball 0 1) :=
    DifferentiableOn.fun_div (by fun_prop) (by fun_prop) hden
  have hcd : DifferentiableOn ℂ (fun w => (w - I) / (w + I)) upper :=
    DifferentiableOn.fun_div (by fun_prop) (by fun_prop) hden2
  have hd : DifferentiableOn ℂ (fun y => (g (S y) - I) / (g (S y) + I)) (ball 0 1) :=
    hcd.comp (hg.comp hSd hS) (fun y hy => hm (hS hy))
  have hS0 : S 0 = I := by simp [S]
  have hy : ‖(z - I) / (z + I)‖ < 1 := hlt z hz
  have h1 := norm_le_norm_of_mapsTo_ball hd
    (fun y hy => by simpa using (hlt _ (hm (hS hy))).le) (by simp [hS0, h0]) hy
  have hSz : S ((z - I) / (z + I)) = z := by
    have h2 := hden2 z hz
    have h3 : 1 - (z - I) / (z + I) = 2 * I / (z + I) := by field_simp; ring
    have h4 : 1 + (z - I) / (z + I) = 2 * z / (z + I) := by field_simp; ring
    simp only [S]
    rw [h3, h4]
    have := I_ne_zero
    field_simp
  simp only [hSz] at h1
  have h2 := key z hz
  have h3 := key _ (hm hz)
  have h4 : ‖(g z - I) / (g z + I)‖ ^ 2 ≤ ‖(z - I) / (z + I)‖ ^ 2 := by gcongr
  linarith

variable {D D' : Set ℂ} {σ σ' : ℝ → ℂ} {Q Q' : Set ℝ} {z₀ : ℂ} {Φ F Φ' F' : ℂ → ℂ} {X X' : ℝ → ℝ}

/-- The Schwarz lemma at a common regular boundary point of two domains. -/
lemma deriv_compare (h : HMap D σ Q z₀ Φ F X) (h' : HMap D' σ' Q' z₀ Φ' F' X') (hz₀ : z₀ ∈ D)
    (hsub : D ⊆ D') {τ : ℝ} (hτ : τ ∉ Q) (hτ' : τ ∉ Q') (he : ∀ᶠ s in 𝓝 τ, σ s = σ' s) :
    ∃ d d' : ℝ, 0 < d ∧ HasDerivAt X d τ ∧ HasDerivAt X' d' τ ∧
      d / (1 + X τ ^ 2) ≤ d' / (1 + X' τ ^ 2) := by
  obtain ⟨δ, hδ, χ, P, c1, c2, c3, c4, -, c6, c7, c8⟩ := h.reg τ hτ
  obtain ⟨δ', hδ', χ', P', c1', c2', c3', c4', -, c6', c7', c8'⟩ := h'.reg τ hτ'
  have hm := mem_ball_self (x := (τ : ℂ)) hδ
  have hm' := mem_ball_self (x := (τ : ℂ)) hδ'
  obtain ⟨d, hd, hd2⟩ := (c8 τ hm).2
  obtain ⟨d', hd', hd2'⟩ := (c8' τ hm').2
  refine ⟨d, d', hd, hasDerivAt_of_complex hd2 ((eventually_real_mem_ball hm).mono
    fun t ht => (c8 t ht).1), hasDerivAt_of_complex hd2' ((eventually_real_mem_ball hm').mono
    fun t ht => (c8' t ht).1), ?_⟩
  -- the charts agree near `τ`
  have hχ : ∀ᶠ z in 𝓝 (τ : ℂ), χ z = χ' z := by
    rcases (c1.analyticAt (isOpen_ball.mem_nhds hm)).eventually_eq_or_eventually_ne
      (c1'.analyticAt (isOpen_ball.mem_nhds hm')) with h1 | h1
    · exact h1
    · exfalso
      have h2 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] τ) (𝓝[≠] (τ : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨(continuous_ofReal.tendsto τ).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
      have h3 : ∀ᶠ s in 𝓝[≠] τ, False := by
        filter_upwards [h2.eventually h1, nhdsWithin_le_nhds he,
          nhdsWithin_le_nhds (eventually_real_mem_ball hm),
          nhdsWithin_le_nhds (eventually_real_mem_ball hm')] with s e1 e2 e3 e4
        exact e1 (by rw [c3 s e3, c3' s e4, e2])
      exact (NormedField.nhdsNE_neBot τ).ne (by simpa using h3)
  have hg : DifferentiableOn ℂ (fun z => Φ' (F z)) upper :=
    h'.dΦ.comp h.dF fun z hz => hsub (h.mF hz)
  have hg0 : Φ' (F I) = I := by rw [← h.base, h.FΦ z₀ hz₀, h'.base, h.base]
  have hline : Tendsto (fun y : ℝ => (τ + y * I : ℂ)) (𝓝 0) (𝓝 τ) := by
    have : Tendsto (fun y : ℝ => (τ + y * I : ℂ)) (𝓝 0) (𝓝 (τ + (0 : ℝ) * I)) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using this
  have hline' := hline.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  -- the limit of `Im P / |P + i|²` divided by the distance
  have lim : ∀ {P : ℂ → ℂ} {d x : ℝ}, HasDerivAt P d τ → P τ = x →
      Tendsto (fun y : ℝ => y⁻¹ * ((P (τ + y * I)).im / ‖P (τ + y * I) + I‖ ^ 2)) (𝓝[>] 0)
        (𝓝 (d / (1 + x ^ 2))) := by
    intro P d x hP hx
    have e1 : HasDerivAt (fun y : ℝ => (P (τ + y * I)).im) d 0 := by
      have h4 : HasDerivAt (fun y : ℝ => (τ + y * I : ℂ)) I 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (τ : ℂ)
        simpa using this
      have h5 : HasDerivAt P d ((fun y : ℝ => (τ + y * I : ℂ)) 0) := by simpa using hP
      have h6 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h5.comp (0 : ℝ) h4)
      simpa [Function.comp_def] using h6
    have e2 := e1.tendsto_slope_zero_right
    have e3 : Tendsto (fun y : ℝ => ‖P (τ + y * I) + I‖ ^ 2) (𝓝[>] 0) (𝓝 (1 + x ^ 2)) := by
      have := (((hP.continuousAt.tendsto.comp hline').add_const I).norm.pow 2)
      rw [hx] at this
      have e : ‖(x : ℂ) + I‖ ^ 2 = 1 + x ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
      rw [e] at this
      exact this
    refine (e2.div e3 (by positivity)).congr fun y => ?_
    simp only [zero_add, smul_eq_mul, Pi.div_apply]
    simp [hx]; ring
  refine le_of_tendsto_of_tendsto (lim hd2 (c8 τ hm).1) (lim hd2' (c8' τ hm').1) ?_
  filter_upwards [self_mem_nhdsWithin, hline'.eventually hχ,
    hline'.eventually_mem (isOpen_ball.mem_nhds hm),
    hline'.eventually_mem (isOpen_ball.mem_nhds hm')] with y hy e1 e2 e3
  have hy' : 0 < (τ + y * I : ℂ).im := by simpa using hy
  have hw := c4 _ e2 hy'
  have h1 := pick_at_I hg (fun z hz => h'.mΦ (hsub (h.mF hz))) hg0 (h.mΦ hw)
  rw [h.FΦ _ hw, c7 _ e2 hy'] at h1
  rw [e1, c7' _ e3 hy'] at h1
  have : 0 ≤ y⁻¹ := (inv_pos.2 hy).le
  gcongr

/-- The boundary values in the angular coordinate; `(ang X b - ang X a) / π` is a harmonic
measure at `z₀`. -/
noncomputable def ang (X : ℝ → ℝ) (τ : ℝ) : ℝ := Real.arctan (X τ)

lemma HMap.ang_cont (h : HMap D σ Q z₀ Φ F X) : Continuous (ang X) :=
  Real.continuous_arctan.comp h.X_cont

lemma HMap.ang_mono (h : HMap D σ Q z₀ Φ F X) : StrictMono (ang X) :=
  Real.arctan_strictMono.comp h.X_mono

lemma ang_lt (X : ℝ → ℝ) (τ : ℝ) : ang X τ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
lemma lt_ang (X : ℝ → ℝ) (τ : ℝ) : -(Real.pi / 2) < ang X τ := Real.neg_pi_div_two_lt_arctan _

lemma HMap.ang_top (h : HMap D σ Q z₀ Φ F X) :
    Tendsto (ang X) atTop (𝓝 (Real.pi / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (h.X_mono.monotone.tendsto_atTop_atTop fun b => (h.X_surj b).imp fun _ h => h.ge)

lemma HMap.ang_bot (h : HMap D σ Q z₀ Φ F X) :
    Tendsto (ang X) atBot (𝓝 (-(Real.pi / 2))) :=
  (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (h.X_mono.monotone.tendsto_atBot_atBot fun b => (h.X_surj b).imp fun _ h => h.le)

/-- **Monotonicity of harmonic measure**: an arc loses at most the harmonic measure of the part `G`
where the boundaries differ. -/
theorem compare (h : HMap D σ Q z₀ Φ F X) (h' : HMap D' σ' Q' z₀ Φ' F' X') (hz₀ : z₀ ∈ D)
    (hsub : D ⊆ D') (hQ : Q.Countable) (hQ' : Q'.Countable) {G : Set ℝ} (hG : MeasurableSet G)
    (he : ∀ τ, τ ∉ G → τ ∉ Q → τ ∉ Q' → ∀ᶠ s in 𝓝 τ, σ s = σ' s) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (ang X b - ang X a) ≤
      ENNReal.ofReal (ang X' b - ang X' a) + volume (ang X '' (G ∩ Ioo a b)) := by
  set A : Set ℝ := Ioo a b \ (G ∪ (Q ∪ Q'))
  have hA : MeasurableSet A :=
    measurableSet_Ioo.diff (hG.union (hQ.measurableSet.union hQ'.measurableSet))
  have hd : ∀ τ ∈ A, ∃ d d' : ℝ, 0 < d ∧ HasDerivAt (ang X) d τ ∧ HasDerivAt (ang X') d' τ ∧
      d ≤ d' := by
    intro τ hτ
    have h1 : τ ∉ G := fun h => hτ.2 (Or.inl h)
    have h2 : τ ∉ Q := fun h => hτ.2 (Or.inr (Or.inl h))
    have h3 : τ ∉ Q' := fun h => hτ.2 (Or.inr (Or.inr h))
    obtain ⟨d, d', hd, e1, e2, e3⟩ := deriv_compare h h' hz₀ hsub h2 h3 (he τ h1 h2 h3)
    refine ⟨_, _, ?_, e1.arctan, e2.arctan, ?_⟩
    · positivity
    · rw [one_div, one_div, ← div_eq_inv_mul, ← div_eq_inv_mul]; exact e3
  choose! d d' hd0 hd1 hd2 hd3 using hd
  have v1 : volume (ang X '' A) = ∫⁻ x in A, ENNReal.ofReal |d x| := by
    have := lintegral_image_eq_lintegral_abs_deriv_mul hA
      (fun x hx => (hd1 x hx).hasDerivWithinAt) h.ang_mono.injective.injOn (fun _ => 1)
    simpa using this
  have v2 : volume (ang X' '' A) = ∫⁻ x in A, ENNReal.ofReal |d' x| := by
    have := lintegral_image_eq_lintegral_abs_deriv_mul hA
      (fun x hx => (hd2 x hx).hasDerivWithinAt) h'.ang_mono.injective.injOn (fun _ => 1)
    simpa using this
  have v3 : volume (ang X '' A) ≤ volume (ang X' '' A) := by
    rw [v1, v2]
    refine setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_pos (hd0 x hx), abs_of_pos ((hd0 x hx).trans_le (hd3 x hx))]
    exact hd3 x hx
  have v4 : volume (ang X' '' A) ≤ ENNReal.ofReal (ang X' b - ang X' a) := by
    rw [← Real.volume_Ioo]
    refine measure_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨h'.ang_mono hx.1.1, h'.ang_mono hx.1.2⟩
  have v5 : Ioo (ang X a) (ang X b) ⊆
      ang X '' A ∪ (ang X '' (G ∩ Ioo a b) ∪ ang X '' (Q ∪ Q')) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo hab h.ang_cont.continuousOn hy
    by_cases h1 : x ∈ G
    · exact Or.inr (Or.inl ⟨x, ⟨h1, hx⟩, rfl⟩)
    · by_cases h2 : x ∈ Q ∪ Q'
      · exact Or.inr (Or.inr ⟨x, h2, rfl⟩)
      · exact Or.inl ⟨x, ⟨hx, fun h => h.elim h1 h2⟩, rfl⟩
  calc ENNReal.ofReal (ang X b - ang X a) = volume (Ioo (ang X a) (ang X b)) := by
        rw [Real.volume_Ioo]
    _ ≤ _ := measure_mono v5
    _ ≤ volume (ang X '' A) + (volume (ang X '' (G ∩ Ioo a b)) + volume (ang X '' (Q ∪ Q'))) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ = volume (ang X '' A) + volume (ang X '' (G ∩ Ioo a b)) := by
        rw [((hQ.union hQ').image _).measure_zero, add_zero]
    _ ≤ _ := by gcongr; exact v3.trans v4

/-- The estimate of Lemma 2 (i) of the written proof, for all parameters. -/
theorem ang_close (h : HMap D σ Q z₀ Φ F X) (h' : HMap D' σ' Q' z₀ Φ' F' X') (hz₀ : z₀ ∈ D)
    (hsub : D ⊆ D') (hQ : Q.Countable) (hQ' : Q'.Countable) {G : Set ℝ} (hG : MeasurableSet G)
    (he : ∀ τ, τ ∉ G → τ ∉ Q → τ ∉ Q' → ∀ᶠ s in 𝓝 τ, σ s = σ' s) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : volume (ang X '' G) ≤ ENNReal.ofReal δ) (τ : ℝ) : |ang X' τ - ang X τ| ≤ δ := by
  have key : ∀ a b, a ≤ b → ang X b - ang X a ≤ ang X' b - ang X' a + δ := by
    intro a b hab
    have h1 := compare h h' hz₀ hsub hQ hQ' hG he hab
    have h2 : 0 ≤ ang X' b - ang X' a := sub_nonneg.2 (h'.ang_mono.monotone hab)
    have h3 : volume (ang X '' (G ∩ Ioo a b)) ≤ ENNReal.ofReal δ :=
      (measure_mono (image_mono inter_subset_left)).trans hv
    have h4 := h1.trans (by gcongr : _ ≤ ENNReal.ofReal (ang X' b - ang X' a) + ENNReal.ofReal δ)
    rw [← ENNReal.ofReal_add h2 hδ, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h4
    exact h4
  have h1 : ang X τ - -(Real.pi / 2) ≤ ang X' τ - -(Real.pi / 2) + δ :=
    le_of_tendsto_of_tendsto (h.ang_bot.const_sub _) ((h'.ang_bot.const_sub _).add_const _)
      ((eventually_le_atBot τ).mono fun a ha => key a τ ha)
  have h2 : Real.pi / 2 - ang X τ ≤ Real.pi / 2 - ang X' τ + δ :=
    le_of_tendsto_of_tendsto (h.ang_top.sub_const _) ((h'.ang_top.sub_const _).add_const _)
      ((eventually_ge_atTop τ).mono fun b hb => key τ b hb)
  rw [abs_le]; constructor <;> linarith

/-- An arc without gaps does not lose harmonic measure. -/
theorem ang_grow (h : HMap D σ Q z₀ Φ F X) (h' : HMap D' σ' Q' z₀ Φ' F' X') (hz₀ : z₀ ∈ D)
    (hsub : D ⊆ D') (hQ : Q.Countable) (hQ' : Q'.Countable) {G : Set ℝ} (hG : MeasurableSet G)
    (he : ∀ τ, τ ∉ G → τ ∉ Q → τ ∉ Q' → ∀ᶠ s in 𝓝 τ, σ s = σ' s) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ τ ∈ Ioo a b, τ ∉ G) : ang X b - ang X a ≤ ang X' b - ang X' a := by
  have h1 := compare h h' hz₀ hsub hQ hQ' hG he hab
  have h2 : G ∩ Ioo a b = ∅ := by
    ext τ; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]; exact fun h => hd τ h.2 h.1
  rw [h2, image_empty, measure_empty, add_zero,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (h'.ang_mono.monotone hab))] at h1
  exact h1

end ConstantinescuSewing
