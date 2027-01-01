import Conjectures.ConstantinescuSewing.Surface
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The sewn surface is homeomorphic to an annulus

If the map `g` realizes the sewing function `β`, then `exp ∘ g` induces a homeomorphism of `X_β`
onto an annulus, and the end `∞` corresponds to the outer boundary.
-/

open Set Filter Topology Complex
open scoped ENNReal

namespace ConstantinescuSewing

/-- The parameter `c` of the strip for the outer radius `ρ`. -/
lemma exists_param {ρ : ℝ≥0∞} (hρ : 1 < ρ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ x : ℝ, 0 < x → (c * Real.log x < 1 ↔ ENNReal.ofReal x < ρ) := by
  by_cases h : ρ = ⊤
  · exact ⟨0, le_rfl, fun x _ => by simp [h]⟩
  · have h1 : 1 < ρ.toReal := by
      rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h).2 hρ
    have h2 := Real.log_pos h1
    refine ⟨(Real.log ρ.toReal)⁻¹, (inv_pos.2 h2).le, fun x hx => ?_⟩
    rw [inv_mul_lt_iff₀ h2, mul_one, Real.log_lt_log_iff hx (one_pos.trans h1),
      ENNReal.ofReal_lt_iff_lt_toReal hx.le h]

variable {β : SewingFunction} {c : ℝ} {g : ℂ → ℂ} {ρ : ℝ≥0∞}

lemma emb_eq {z : ℂ} (h : z ∈ Hb β.start) : emb β z = Quot.mk _ ⟨z, h⟩ := dite_eq_left h

lemma emb_glue {x : ℝ} (hx : 0 < x) : emb β (β x + I) = emb β x := by
  rw [emb_eq (upper_mem (β.lt hx)), emb_eq (Hl_sub (lower_mem hx))]
  exact (Quot.sound ⟨by simp, by simp⟩).symm

lemma exists_rep (x : Sewn β) : ∃ z ∈ Hl, emb β z = x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Quot.exists_rep x
  rcases hz with h | h | ⟨h1, h2⟩
  · exact ⟨z, Or.inl h, emb_eq _⟩
  · exact ⟨z, Or.inr h, emb_eq _⟩
  · have h3 : z.re ∈ β.toFun '' Ioi 0 := by rw [β.image_eq]; exact h2
    obtain ⟨x, hx, e⟩ := h3
    have e1 : z = β x + I := by rw [e]; apply Complex.ext <;> simp [h1]
    refine ⟨x, lower_mem hx, ?_⟩
    rw [← emb_glue hx, ← e1]; exact emb_eq _

namespace Weld

/-- The induced map of the surface. -/
noncomputable def map (h : Weld c β.start g β) : Sewn β → ℂ :=
  Quot.lift (fun z => exp (g z)) (by
    rintro ⟨z, hz⟩ ⟨w, hw⟩ ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    have h3 : 0 < z.re := by
      rcases hz with hz | hz | hz
      · exact hz.1
      · exact hz.2
      · rw [hz.1] at h1; exact absurd h1 one_ne_zero
    have e : (z.re : ℂ) = z := Complex.ext rfl (by simp [h1])
    rw [h2, h.glue _ h3, e, exp_periodic])

variable (h : Weld c β.start g β)

lemma map_emb {z : ℂ} (hz : z ∈ Hb β.start) : h.map (emb β z) = exp (g z) := by
  rw [emb_eq hz]; rfl

lemma map_inj : Function.Injective h.map := by
  intro x y e
  obtain ⟨z, hz, rfl⟩ := exists_rep x
  obtain ⟨w, hw, rfl⟩ := exists_rep y
  rw [h.map_emb (Hl_sub hz), h.map_emb (Hl_sub hw)] at e
  rw [h.inj z hz w hw e]

include h in
/-- A point of the open half-strip is identified with no other point. -/
lemma emb_inj {z w : ℂ} (hz : z ∈ Hs) (hw : w ∈ Hb β.start) (e : emb β z = emb β w) : z = w := by
  have key : ∀ v ∈ Hl, emb β z = emb β v → z = v := fun v hv e => by
    have e1 := congrArg h.map e
    rw [h.map_emb (Or.inl hz), h.map_emb (Hl_sub hv)] at e1
    exact h.inj z (Or.inl hz) v hv e1
  rcases hw with h1 | h1 | ⟨h1, h2⟩
  · exact key w (Or.inl h1) e
  · exact key w (Or.inr h1) e
  · have h3 : w.re ∈ β.toFun '' Ioi 0 := by rw [β.image_eq]; exact h2
    obtain ⟨x, hx, e1⟩ := h3
    have e2 : w = β x + I := by rw [e1]; apply Complex.ext <;> simp [h1]
    rw [e2, emb_glue hx] at e
    rw [key _ (lower_mem hx) e] at hz
    exact absurd hz.2.1 (by simp)

include h in
/-- In the open half-strip the neighbourhoods of the end are given by the real part. -/
lemma comap_endFilter : comap (emb β) (endFilter β) ⊓ 𝓟 Hs = comap re atTop ⊓ 𝓟 Hs := by
  refine le_antisymm (le_inf ?_ inf_le_right) (le_inf ?_ inf_le_right)
  · rintro S ⟨t, ht, hS⟩
    rw [mem_inf_principal]
    have h1 : emb β '' (re ⁻¹' t ∩ Hb β.start) ∈ endFilter β :=
      image_mem_map (inter_mem_inf (preimage_mem_comap ht) (mem_principal_self _))
    filter_upwards [preimage_mem_comap h1] with z hz hz'
    obtain ⟨w, ⟨hw, hw'⟩, e⟩ := hz
    rw [h.emb_inj hz' hw' e.symm]; exact hS hw
  · rw [← map_le_iff_le_comap]
    exact map_mono (inf_le_inf_left _ (principal_mono.2 subset_union_left))

variable (hρ : ∀ x : ℝ, 0 < x → (c * Real.log x < 1 ↔ ENNReal.ofReal x < ρ))

include hρ

lemma exp_mem {w : ℂ} : exp w ∈ annulus 1 ρ ↔ w ∈ Om c := by
  have h1 := hρ _ (Real.exp_pos w.re)
  rw [Real.log_exp, ← norm_exp, ofReal_norm] at h1
  refine and_congr ?_ h1.symm
  rw [← ofReal_norm, ENNReal.one_lt_ofReal, norm_exp, Real.one_lt_exp_iff]

lemma range_map : range h.map = annulus 1 ρ := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, hz, rfl⟩ := exists_rep x
    rw [h.map_emb (Hl_sub hz), exp_mem hρ]; exact h.strip _ (Hl_sub hz)
  · rintro ⟨h1, h2⟩
    rw [← ofReal_norm] at h1 h2
    have h1 : 1 < ‖w‖ := ENNReal.one_lt_ofReal.1 h1
    obtain ⟨z, hz, e⟩ := h.onto w h1 ((hρ _ (one_pos.trans h1)).2 h2)
    exact ⟨emb β z, by rw [h.map_emb (Hl_sub hz), e]⟩

omit hρ in
lemma isOpen_annulus (r ρ : ℝ≥0∞) : IsOpen (annulus r ρ) :=
  (isOpen_lt continuous_const continuous_enorm).inter (isOpen_lt continuous_enorm continuous_const)

lemma isOpenEmbedding_map : IsOpenEmbedding h.map := by
  have hr := h.range_map hρ
  have hm : ∀ x, h.map x ∈ annulus 1 ρ := fun x => hr ▸ mem_range_self x
  have hcg : ContinuousOn (fun z => exp (g z)) Hc := continuous_exp.comp_continuousOn h.cont
  set e : Hb β.start → annulus 1 ρ := fun z => ⟨exp (g z), (exp_mem hρ).2 (h.strip z z.2)⟩
  have he : Continuous e :=
    ((hcg.mono (Hb_sub h.ha)).domRestrict).subtype_mk _
  have hp : IsProperMap e := by
    have : LocallyCompactSpace (annulus 1 ρ) :=
      (isOpen_annulus 1 ρ).isLocallyClosed.locallyCompactSpace
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨he, fun K hK => ?_⟩
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    have hlog : ContinuousOn (fun w : annulus 1 ρ => Real.log ‖(w : ℂ)‖) K := by
      refine ContinuousOn.log (by fun_prop) fun w _ h0 => ?_
      have := w.2.1
      rw [norm_eq_zero.1 h0] at this; simp at this
    obtain ⟨w₁, hw₁, m1⟩ := hK.exists_isMinOn hne hlog
    obtain ⟨w₂, hw₂, m2⟩ := hK.exists_isMaxOn hne hlog
    have hn : ∀ w : annulus 1 ρ, 1 < ‖(w : ℂ)‖ := fun w => by
      have := w.2.1
      rwa [← ofReal_norm, ENNReal.one_lt_ofReal] at this
    have b1 := Real.log_pos (hn w₁)
    have b2 : c * Real.log ‖(w₂ : ℂ)‖ < 1 := (hρ _ (one_pos.trans (hn w₂))).2 (by
      rw [ofReal_norm]; exact w₂.2.2)
    have c1 := h.isCompact (s₁ := Real.log ‖(w₁ : ℂ)‖) b2
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have hK' : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
    have c2 : IsClosed (Hc ∩ (fun z => exp (g z)) ⁻¹' (Subtype.val '' K)) :=
      hcg.preimage_isClosed_of_isClosed isClosed_Hc hK'
    have e1 : Subtype.val '' (e ⁻¹' K) =
        {z | z ∈ Hc ∧ (g z).re ∈ Icc (Real.log ‖(w₁ : ℂ)‖) (Real.log ‖(w₂ : ℂ)‖)} ∩
          (Hc ∩ (fun z => exp (g z)) ⁻¹' (Subtype.val '' K)) := by
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 := Hb_sub h.ha z.2
        have h2 := m1 hz
        have h3 := m2 hz
        simp only [mem_ofPred_eq, e, norm_exp, Real.log_exp] at h2 h3
        exact ⟨⟨h1, h2, h3⟩, h1, _, hz, rfl⟩
      · rintro ⟨⟨h1, h2⟩, -, w, hw, e2⟩
        have h3 := h.mem_Hb h1 (b1.trans_le h2.1)
        refine ⟨⟨z, h3⟩, ?_, rfl⟩
        have : e ⟨z, h3⟩ = w := Subtype.ext e2.symm
        rw [mem_preimage, this]; exact hw
    rw [e1]; exact c1.inter_right c2
  set E : Sewn β → annulus 1 ρ := fun x => ⟨h.map x, hm x⟩
  have hE : Continuous E := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_quot_lift _ (continuous_subtype_val.comp he)
  have hE' : IsClosedMap E := by
    intro C hC
    have e1 : E '' C = e '' ((Quot.mk (Glue β)) ⁻¹' C) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, rfl⟩ := Quot.exists_rep x
        exact ⟨z, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, rfl⟩
    rw [e1]
    exact hp.isClosedMap _ (hC.preimage continuous_quot_mk)
  have hb : Function.Bijective E := by
    refine ⟨fun x y e => h.map_inj (congrArg Subtype.val e), fun w => ?_⟩
    obtain ⟨x, hx⟩ : (w : ℂ) ∈ range h.map := by rw [hr]; exact w.2
    exact ⟨x, Subtype.ext hx⟩
  have hh : IsHomeomorph E := isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hE, hE', hb⟩
  exact (isOpen_annulus 1 ρ).isOpenEmbedding_subtypeVal.comp hh.isOpenEmbedding

lemma endFilter_eq : endFilter β = comap (fun x => ‖h.map x‖ₑ) (𝓝 ρ) := by
  have hn : ∀ z ∈ Hb β.start, ‖h.map (emb β z)‖ₑ = ENNReal.ofReal (Real.exp (g z).re) :=
    fun z hz => by rw [h.map_emb hz, ← ofReal_norm, norm_exp]
  have hlt : ∀ x, ‖h.map x‖ₑ < ρ := fun x => by
    have : h.map x ∈ annulus 1 ρ := by rw [← h.range_map hρ]; exact mem_range_self x
    exact this.2
  refine le_antisymm ?_ ?_
  · rw [← tendsto_iff_comap, endFilter, tendsto_map'_iff, tendsto_order]
    refine ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun z => (hlt _).trans hb⟩
    obtain ⟨b', hb1, hb2⟩ := exists_between (max_lt hb (by
      have := hlt default
      exact bot_le.trans_lt this : (0 : ℝ≥0∞) < ρ))
    have hb0 : 0 < b' := (le_max_right _ _).trans_lt hb1
    have ht : b' ≠ ⊤ := hb2.ne_top
    have hpos : 0 < b'.toReal := ENNReal.toReal_pos hb0.ne' ht
    obtain ⟨R, hR⟩ := h.inf (Real.log b'.toReal) ((hρ _ hpos).2 (by
      rwa [ENNReal.ofReal_toReal ht]))
    rw [eventually_inf_principal]
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop R)] with z hz hz'
    have h1 := hR z (Hb_sub h.ha hz') hz
    simp only [Function.comp]
    rw [hn z hz']
    refine (le_max_left b 0).trans_lt (hb1.trans ?_)
    rw [← ENNReal.ofReal_toReal ht, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    exact (Real.log_lt_iff_lt_exp hpos).1 h1
  · intro S hS
    rw [endFilter, mem_map, mem_inf_principal, mem_comap] at hS
    obtain ⟨t, ht, hS⟩ := hS
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 ht
    have hK : IsCompact (Hc ∩ {z | z.re ≤ max R 0}) := by
      refine Metric.isCompact_of_isClosed_isBounded
        (isClosed_Hc.inter (isClosed_le continuous_re continuous_const)) ?_
      refine isBounded_iff_forall_norm_le.2 ⟨max R 0 + 1, fun z hz => ?_⟩
      have h2 := norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg hz.1.1, abs_of_nonneg hz.1.2.1] at h2
      have h3 : z.re ≤ max R 0 := hz.2
      linarith [hz.1.2.2]
    have h0 : (0 : ℂ) ∈ Hc ∩ {z | z.re ≤ max R 0} := ⟨⟨by simp, by simp, by simp⟩, by simp⟩
    obtain ⟨z₁, hz₁, hm⟩ := hK.exists_isMaxOn ⟨0, h0⟩
      (continuous_re.comp_continuousOn (h.cont.mono inter_subset_left))
    have hs : ENNReal.ofReal (Real.exp (g z₁).re) < ρ := by
      rw [← hρ _ (Real.exp_pos _), Real.log_exp]
      by_cases hz : z₁ ∈ Hb β.start
      · exact (h.strip _ hz).2
      · rw [h.edge _ hz₁.1 hz, mul_zero]; exact one_pos
    refine mem_comap.2 ⟨_, Ioi_mem_nhds hs, fun x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := exists_rep x
    have hz' : z ∈ Hb β.start := Hl_sub hz
    rw [mem_preimage, hn z hz', mem_Ioi, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _),
      Real.exp_lt_exp] at hx
    refine hS (?_ : z.re ∈ t) hz'
    refine hR _ ?_
    by_contra hn
    have := hm ⟨Hb_sub h.ha hz', (not_le.1 hn).le.trans (le_max_left _ _)⟩
    exact absurd hx (not_lt.2 this)

end Weld

end ConstantinescuSewing
