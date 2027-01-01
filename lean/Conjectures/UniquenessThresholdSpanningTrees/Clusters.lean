import Conjectures.UniquenessThresholdSpanningTrees.Stable
import Conjectures.MinimalSpanningForests.Uniqueness
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Infinite clusters

`Sig ω p x` says that the large open `A`-clusters of the faces of `x` and `x ω` lie in different
clusters of `G[p]`. There is exactly one infinite cluster if and only if this holds for no `x`. The
law of the labels is ergodic under the translations.
-/

open MeasureTheory Set
open scoped ENNReal symmDiff
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (shift shift_apply law_shift measure_inter_of_disjoint OneInfinite
  oneInfinite_iff reach_induction)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ}

instance : Infinite G := Infinite.of_injective (fun n : ℤ ↦ gA (aC (cc ^ n))) fun _ _ h ↦
  cc_zpow_injective (aC_injective (gA_injective h))

lemma exists_mem (e : (Gr R).edgeSet) : ∃ v, v ∈ (e : Sym2 G) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩

/-- Every finite set of vertices can be moved away from another finite set. -/
lemma exists_translate_disjoint (F F' : Finset (G)) : ∃ g : G, ∀ x ∈ F, g * x ∉ F' := by
  classical
  have hinj : Function.Injective fun n : ℕ ↦ (gA (aC (cc ^ (n : ℤ))) : G) := fun a b h ↦ by
    exact_mod_cast cc_zpow_injective (aC_injective (gA_injective h))
  have : Infinite (G) := Infinite.of_injective _ hinj
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset ((F' ×ˢ F).image fun q ↦ q.1 * q.2⁻¹)
  refine ⟨g, fun x hx h ↦ hg (Finset.mem_image.2 ⟨(g * x, x), Finset.mem_product.2 ⟨h, hx⟩, ?_⟩)⟩
  exact mul_inv_cancel_right g x

/-- **Ergodicity**: an event that is almost surely invariant under all translations has probability
zero or one. -/
theorem law_zero_or_one {E : Set (Om R)} (hE : MeasurableSet E)
    (hinv : ∀ g : G, shift (tr R g) ⁻¹' E =ᵐ[law (Gr R)] E) :
    law (Gr R) E = 0 ∨ law (Gr R) E = 1 := by
  classical
  have key : ∀ ε : ℝ, 0 < ε → |(law (Gr R)).real E - (law (Gr R)).real E ^ 2| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨D, hD, hDE⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := law (Gr R)) (C := measurableCylinders fun _ : (Gr R).edgeSet ↦ unitInterval)
      isSetRing_measurableCylinders ⟨{univ}, countable_singleton _,
        singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
      generateFrom_measurableCylinders.symm hE (ENNReal.ofReal_pos.2 hε)
    have hDm : MeasurableSet D := MeasurableSet.of_mem_measurableCylinders hD
    obtain ⟨F, S, hS, hDe⟩ := (mem_measurableCylinders _).1 hD
    obtain ⟨g, hg⟩ := exists_translate_disjoint (F.biUnion fun e ↦ (e : Sym2 (G)).toFinset)
      (F.biUnion fun e ↦ (e : Sym2 (G)).toFinset)
    have d1 : DependsOn (· ∈ D) (F : Set (Gr R).edgeSet) := by
      intro ω ω' h
      have : F.restrict ω = F.restrict ω' := funext fun i ↦ h i i.2
      change (ω ∈ D) = (ω' ∈ D)
      rw [hDe]
      change (F.restrict ω ∈ S) = (F.restrict ω' ∈ S)
      rw [this]
    have d2 : DependsOn (· ∈ shift (tr R g) ⁻¹' D) ((tr R g).mapEdgeSet '' F) := by
      intro ω ω' h
      refine d1 fun e he ↦ ?_
      rw [shift_apply, shift_apply]
      exact h _ ⟨e, he, rfl⟩
    have hdis : Disjoint (F : Set (Gr R).edgeSet) ((tr R g).mapEdgeSet '' F) := by
      refine disjoint_left.2 ?_
      rintro _ he ⟨e, he', rfl⟩
      obtain ⟨v, hv⟩ := exists_mem e
      refine hg v (Finset.mem_biUnion.2 ⟨e, he', Sym2.mem_toFinset.2 hv⟩)
        (Finset.mem_biUnion.2 ⟨_, he, Sym2.mem_toFinset.2 ?_⟩)
      exact Sym2.mem_map.2 ⟨v, hv, rfl⟩
    have hprod : (law (Gr R)).real (D ∩ shift (tr R g) ⁻¹' D) =
        (law (Gr R)).real (D) ^ 2 := by
      have := measure_inter_of_disjoint (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval))
        hdis hDm ((shift (tr R g)).measurable hDm) d1 d2
      change law (Gr R) _ = law (Gr R) _ * law (Gr R) _ at this
      rw [law_shift] at this
      rw [measureReal_def, this, ENNReal.toReal_mul, pow_two]; rfl
    have hr : (law (Gr R)).real (D ∆ E) ≤ ε := by
      refine ENNReal.toReal_le_of_le_ofReal hε.le hDE.le
    have hdist : ∀ {X Y : Set (Om R)}, MeasurableSet X → MeasurableSet Y →
        |(law (Gr R)).real X - (law (Gr R)).real Y| ≤ (law (Gr R)).real (X ∆ Y) := by
      intro X Y hX hY
      have h1 : (law (Gr R)).real X ≤ (law (Gr R)).real Y + (law (Gr R)).real (X ∆ Y) := by
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro ω h
        by_cases h' : ω ∈ Y
        exacts [Or.inl h', Or.inr (Or.inl ⟨h, h'⟩)]
      have h2 : (law (Gr R)).real Y ≤ (law (Gr R)).real X + (law (Gr R)).real (X ∆ Y) := by
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro ω h
        by_cases h' : ω ∈ X
        exacts [Or.inl h', Or.inr (Or.inr ⟨h, h'⟩)]
      rw [abs_le]; constructor <;> linarith
    have e1 : (law (Gr R)).real E = (law (Gr R)).real (E ∩ shift (tr R g) ⁻¹' E) := by
      refine measureReal_congr ?_
      filter_upwards [hinv g] with ω hω
      have hω : (ω ∈ shift (tr R g) ⁻¹' E) = (ω ∈ E) := hω
      refine propext ?_
      change ω ∈ E ↔ ω ∈ E ∧ ω ∈ shift (tr R g) ⁻¹' E
      rw [hω, and_self_iff]
    have hgE := (shift (tr R g)).measurable hE
    have hgD := (shift (tr R g)).measurable hDm
    have h3 := hdist (hDm.inter hgD) (hE.inter hgE)
    have h4 : (law (Gr R)).real ((D ∩ shift (tr R g) ⁻¹' D) ∆
        (E ∩ shift (tr R g) ⁻¹' E)) ≤ ε + ε := by
      have hsub : (D ∩ shift (tr R g) ⁻¹' D) ∆ (E ∩ shift (tr R g) ⁻¹' E) ⊆
          (D ∆ E) ∪ shift (tr R g) ⁻¹' (D ∆ E) := by
        intro ω h
        simp only [mem_symmDiff, mem_inter_iff, mem_preimage, mem_union] at h ⊢
        tauto
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
      refine add_le_add hr (le_trans (le_of_eq ?_) hr)
      rw [measureReal_def, law_shift]; rfl
    have h5 := (hdist hDm hE).trans hr
    have h6 := h3.trans h4
    rw [hprod, ← e1] at h6
    have b1 : (law (Gr R)).real E ≤ 1 := measureReal_le_one
    have b2 : (law (Gr R)).real (D) ≤ 1 := measureReal_le_one
    have b3 : 0 ≤ (law (Gr R)).real E := measureReal_nonneg
    have b4 : 0 ≤ (law (Gr R)).real (D) := measureReal_nonneg
    rw [abs_le] at h5 h6 ⊢
    constructor <;> nlinarith
  have h0 : (law (Gr R)).real E - (law (Gr R)).real E ^ 2 = 0 := by
    by_contra hne
    have := key (|(law (Gr R)).real E - (law (Gr R)).real E ^ 2| / 8)
      (by have := abs_pos.2 hne; linarith)
    have := abs_pos.2 hne
    linarith
  have h1 : (law (Gr R)).real E * (1 - (law (Gr R)).real E) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h | h
  · left
    exact (measureReal_eq_zero_iff).1 h
  · right
    have h : (law (Gr R)).real E = 1 := by linarith
    rw [measureReal_def] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top (law (Gr R)) E), h, ENNReal.ofReal_one]

/-! ## The infinite clusters of `G[p]` -/

/-- The large open `A`-clusters of the faces of `x` and `x ω` lie in different clusters of
`G[p]`. -/
def Sig (ω : Om R) (p : ℝ) (x : G) : Prop := sep univ ω p x (x * wG)

lemma sep_of_connected (hR : 1 ≤ R) {ω : Om R} {p : ℝ} (hU : Un ω p) (hE : Ex ω p)
    (h : ∀ x, ¬ Sig ω p x) (x y : G) : ¬ sep univ ω p x y := by
  obtain ⟨q⟩ := (gr_connected hR).preconnected x y
  induction q with
  | @nil x => exact not_sep_self hE x
  | @cons x z y hxz q ih =>
    intro hs
    refine (sep_trans hU hE (y := z) hs).elim ?_ ih
    rcases gr_adj.1 hxz with h' | rfl | rfl
    · rw [sep_congr (ad_fc h') rfl]; exact not_sep_self hE z
    · exact h x
    · exact fun hs ↦ h z (sep_symm hs)

lemma good_infinite {ω : Om R} {p : ℝ} {x : G} (h : good ω p x) :
    {y | (openGraph ω p).Reachable x y}.Infinite :=
  Set.Infinite.mono (fun _ hy ↦ SimpleGraph.Reachable.mono
    (show hb ∅ ω p ≤ openGraph ω p from fun _ _ h ↦ h.1) hy) h

/-- An infinite cluster contains a good vertex. -/
lemma exists_good_of_infinite {ω : Om R} {p : ℝ} (hB : Bl ω p) {x : G}
    (h : {y | (openGraph ω p).Reachable x y}.Infinite) :
    ∃ y, good ω p y ∧ (openGraph ω p).Reachable x y := by
  by_contra hcon
  push Not at hcon
  have hb : ∀ y, (openGraph ω p).Reachable x y → ¬ good ω p y := fun y hy hg ↦ hcon y hg hy
  obtain ⟨W, hW, hW'⟩ := hB x (hb x .rfl)
  refine h (W.finite_toSet.subset fun y hy ↦ ?_)
  refine (reach_induction (P := fun y ↦ y ∈ W ∧ (openGraph ω p).Reachable x y) ?_ hy
    ⟨hW.1, .rfl⟩).1
  rintro a c hac ⟨ha, hr⟩
  refine ⟨?_, hr.trans hac.reachable⟩
  by_contra hc
  exact hb c (hr.trans hac.reachable) (hW'.2 a ha c hc hac.1)

/-- There is exactly one infinite cluster if and only if no edge `{x, x ω}` separates. -/
theorem oneInfinite_iff_sig (hR : 1 ≤ R) {ω : Om R} {p : ℝ} (hU : Un ω p) (hE : Ex ω p) (hB : Bl ω p) :
    OneInfinite (openGraph ω p) ↔ ∀ x, ¬ Sig ω p x := by
  rw [oneInfinite_iff]
  constructor
  · rintro ⟨-, h⟩ x hx
    obtain ⟨u, hu, gu⟩ := hE x
    obtain ⟨v, hv, gv⟩ := hE (x * wG)
    refine hx u v hu hv gu gv ?_
    rw [hb_univ]
    exact h u v (good_infinite gu) (good_infinite gv)
  · intro h
    refine ⟨?_, fun x y hx hy ↦ ?_⟩
    · obtain ⟨u, -, gu⟩ := hE 1
      exact ⟨u, good_infinite gu⟩
    · obtain ⟨u, gu, hu⟩ := exists_good_of_infinite hB hx
      obtain ⟨v, gv, hv⟩ := exists_good_of_infinite hB hy
      have := reachable_of_not_sep hU (sep_of_connected hR hU hE h u v) rfl rfl gu gv
      rw [hb_univ] at this
      exact hu.trans (this.trans hv.symm)

/-- `G[p]` has exactly one infinite cluster almost surely. -/
def UIC (R : ℕ) (p : ℝ) : Prop := ∀ᵐ ω ∂law (Gr R), OneInfinite (openGraph ω p)

/-- Uniqueness is preserved when `p` increases. The written proof cites Häggström, Peres and
Schonmann here. -/
theorem UIC.mono (hM : Big R) {p p' : ℝ} (h0 : 1 / 2 ≤ p) (hpp : p ≤ p') (h1 : p' ≤ 1)
    (hu : ∀ᵐ ω ∂law (Gr R), Un ω p) (hu' : ∀ᵐ ω ∂law (Gr R), Un ω p') (h : UIC R p) : UIC R p' := by
  have h1' := hpp.trans h1
  have h0' := h0.trans hpp
  filter_upwards [h, hu, ae_Ex hM h0 h1', ae_Bl hM h0 h1', hu', ae_Ex hM h0' h1, ae_Bl hM h0' h1]
    with ω h u e b u' e' b'
  rw [oneInfinite_iff_sig hM.1 u e b] at h
  rw [oneInfinite_iff_sig hM.1 u' e' b']
  exact fun x hx ↦ h x (sep_anti hpp hx)

lemma sig_shift (g : G) (ω : Om R) (p : ℝ) (x : G) :
    Sig (shift (tr R g) ω) p x ↔ Sig ω p (g * x) := by
  have := sep_shift g (S := univ) (S' := univ) (by simp) ω p x (x * wG)
  rwa [← mul_assoc] at this

lemma measurableSet_Sig (p : ℝ) (x : G) : MeasurableSet {ω : Om R | Sig ω p x} :=
  measurableSet_sep _ p _ _

lemma law_Sig (p : ℝ) (x : G) : law (Gr R) {ω | Sig ω p x} = law (Gr R) {ω | Sig ω p 1} := by
  rw [← law_shift (tr R x) {ω | Sig ω p 1}]
  congr 1; ext ω
  change _ ↔ Sig (shift (tr R x) ω) p 1
  rw [sig_shift, mul_one]; rfl

/-- **Uniqueness**, if an edge separates with probability zero. -/
lemma UIC_of_law_Sig (hM : Big R) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1)
    (hu : ∀ᵐ ω ∂law (Gr R), Un ω p) (h : law (Gr R) {ω | Sig ω p 1} = 0) : UIC R p := by
  have h4 : ∀ᵐ ω ∂law (Gr R), ∀ x, ¬ Sig ω p x := ae_all_iff.2 fun x ↦ by
    rw [ae_iff]; simpa using (law_Sig p x).trans h
  filter_upwards [h4, hu, ae_Ex hM h0 h1, ae_Bl hM h0 h1] with ω h u e b
  exact (oneInfinite_iff_sig hM.1 u e b).2 h

/-- If an edge separates with positive probability, then there is almost surely more than one
infinite cluster. -/
lemma ae_exists_Sig {p : ℝ} (h : law (Gr R) {ω | Sig ω p 1} ≠ 0) :
    ∀ᵐ ω ∂law (Gr R), ∃ x, Sig ω p x := by
  have hm : MeasurableSet {ω : Om R | ∃ x, Sig ω p x} := by
    have : {ω : Om R | ∃ x, Sig ω p x} = ⋃ x, {ω | Sig ω p x} := by ext; simp
    rw [this]; exact .iUnion fun x ↦ measurableSet_Sig p x
  have hinv : ∀ g : G, shift (tr R g) ⁻¹' {ω : Om R | ∃ x, Sig ω p x} =ᵐ[law (Gr R)]
      {ω : Om R | ∃ x, Sig ω p x} := fun g ↦ by
    refine Filter.Eventually.of_forall fun ω ↦ propext ?_
    change (∃ x, Sig (shift (tr R g) ω) p x) ↔ ∃ x, Sig ω p x
    simp only [sig_shift]
    exact ⟨fun ⟨x, h⟩ ↦ ⟨_, h⟩, fun ⟨x, h⟩ ↦ ⟨g⁻¹ * x, by rwa [mul_inv_cancel_left]⟩⟩
  have hsub : {ω : Om R | Sig ω p 1} ⊆ {ω | ∃ x, Sig ω p x} := fun ω hω ↦ ⟨1, hω⟩
  exact (prob_compl_eq_zero_iff hm).2 ((law_zero_or_one hm hinv).resolve_left fun h' ↦
    h (measure_mono_null hsub h'))

end UniquenessThresholdSpanningTrees
