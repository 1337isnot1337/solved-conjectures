import Conjectures.MinimalSpanningForests.Uniqueness
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Ergodicity

The law of the labels is ergodic under the translations.
-/

open MeasureTheory Set
open scoped ENNReal symmDiff
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B] [Finite B]

omit [Finite B] in
/-- Every finite set of vertices can be moved away from another finite set. -/
lemma exists_translate_disjoint (F F' : Finset (Gam B)) : ∃ g : Gam B, ∀ x ∈ F, g * x ∉ F' := by
  classical
  have hinj : Function.Injective fun n : ℕ ↦ (av 1 (n : ℤ) 1 : Gam B) := fun a b h ↦ by
    exact_mod_cast (av_inj.1 h).2.1
  have : Infinite (Gam B) := Infinite.of_injective _ hinj
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset ((F' ×ˢ F).image fun q ↦ q.1 * q.2⁻¹)
  refine ⟨g, fun x hx h ↦ hg (Finset.mem_image.2 ⟨(g * x, x), Finset.mem_product.2 ⟨h, hx⟩, ?_⟩)⟩
  exact mul_inv_cancel_right g x

omit [Finite B] in
/-- **Ergodicity**: an event that is almost surely invariant under all translations has probability
zero or one. -/
theorem law_zero_or_one {E : Set (Om B)} (hE : MeasurableSet E)
    (hinv : ∀ g : Gam B, shift (tr g) ⁻¹' E =ᵐ[law (Gr B)] E) :
    law (Gr B) E = 0 ∨ law (Gr B) E = 1 := by
  classical
  have key : ∀ ε : ℝ, 0 < ε → |(law (Gr B)).real E - (law (Gr B)).real E ^ 2| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨D, hD, hDE⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := law (Gr B)) (C := measurableCylinders fun _ : (Gr B).edgeSet ↦ unitInterval)
      isSetRing_measurableCylinders ⟨{univ}, countable_singleton _,
        singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
      generateFrom_measurableCylinders.symm hE (ENNReal.ofReal_pos.2 hε)
    have hDm : MeasurableSet D := MeasurableSet.of_mem_measurableCylinders hD
    obtain ⟨F, S, hS, hDe⟩ := (mem_measurableCylinders _).1 hD
    obtain ⟨g, hg⟩ := exists_translate_disjoint (F.biUnion fun e ↦ (e : Sym2 (Gam B)).toFinset)
      (F.biUnion fun e ↦ (e : Sym2 (Gam B)).toFinset)
    have d1 : DependsOn (· ∈ D) (F : Set (Gr B).edgeSet) := by
      intro ω ω' h
      have : F.restrict ω = F.restrict ω' := funext fun i ↦ h i i.2
      change (ω ∈ D) = (ω' ∈ D)
      rw [hDe]
      change (F.restrict ω ∈ S) = (F.restrict ω' ∈ S)
      rw [this]
    have d2 : DependsOn (· ∈ shift (tr g) ⁻¹' D) ((tr g).mapEdgeSet '' F) := by
      intro ω ω' h
      refine d1 fun e he ↦ ?_
      rw [shift_apply, shift_apply]
      exact h _ ⟨e, he, rfl⟩
    have hdis : Disjoint (F : Set (Gr B).edgeSet) ((tr g).mapEdgeSet '' F) := by
      refine disjoint_left.2 ?_
      rintro _ he ⟨e, he', rfl⟩
      obtain ⟨v, hv⟩ := exists_mem e
      refine hg v (Finset.mem_biUnion.2 ⟨e, he', Sym2.mem_toFinset.2 hv⟩)
        (Finset.mem_biUnion.2 ⟨_, he, Sym2.mem_toFinset.2 ?_⟩)
      exact Sym2.mem_map.2 ⟨v, hv, rfl⟩
    have hprod : (law (Gr B)).real (D ∩ shift (tr g) ⁻¹' D) =
        (law (Gr B)).real (D) ^ 2 := by
      have := measure_inter_of_disjoint (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval))
        hdis hDm ((shift (tr g)).measurable hDm) d1 d2
      change law (Gr B) _ = law (Gr B) _ * law (Gr B) _ at this
      rw [law_shift] at this
      rw [measureReal_def, this, ENNReal.toReal_mul, pow_two]; rfl
    have hr : (law (Gr B)).real (D ∆ E) ≤ ε := by
      refine ENNReal.toReal_le_of_le_ofReal hε.le hDE.le
    have hdist : ∀ {X Y : Set (Om B)}, MeasurableSet X → MeasurableSet Y →
        |(law (Gr B)).real X - (law (Gr B)).real Y| ≤ (law (Gr B)).real (X ∆ Y) := by
      intro X Y hX hY
      have h1 : (law (Gr B)).real X ≤ (law (Gr B)).real Y + (law (Gr B)).real (X ∆ Y) := by
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro ω h
        by_cases h' : ω ∈ Y
        exacts [Or.inl h', Or.inr (Or.inl ⟨h, h'⟩)]
      have h2 : (law (Gr B)).real Y ≤ (law (Gr B)).real X + (law (Gr B)).real (X ∆ Y) := by
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro ω h
        by_cases h' : ω ∈ X
        exacts [Or.inl h', Or.inr (Or.inr ⟨h, h'⟩)]
      rw [abs_le]; constructor <;> linarith
    have e1 : (law (Gr B)).real E = (law (Gr B)).real (E ∩ shift (tr g) ⁻¹' E) := by
      refine measureReal_congr ?_
      filter_upwards [hinv g] with ω hω
      have hω : (ω ∈ shift (tr g) ⁻¹' E) = (ω ∈ E) := hω
      refine propext ?_
      change ω ∈ E ↔ ω ∈ E ∧ ω ∈ shift (tr g) ⁻¹' E
      rw [hω, and_self_iff]
    have hgE := (shift (tr g)).measurable hE
    have hgD := (shift (tr g)).measurable hDm
    have h3 := hdist (hDm.inter hgD) (hE.inter hgE)
    have h4 : (law (Gr B)).real ((D ∩ shift (tr g) ⁻¹' D) ∆
        (E ∩ shift (tr g) ⁻¹' E)) ≤ ε + ε := by
      have hsub : (D ∩ shift (tr g) ⁻¹' D) ∆ (E ∩ shift (tr g) ⁻¹' E) ⊆
          (D ∆ E) ∪ shift (tr g) ⁻¹' (D ∆ E) := by
        intro ω h
        simp only [mem_symmDiff, mem_inter_iff, mem_preimage, mem_union] at h ⊢
        tauto
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
      refine add_le_add hr (le_trans (le_of_eq ?_) hr)
      rw [measureReal_def, law_shift]; rfl
    have h5 := (hdist hDm hE).trans hr
    have h6 := h3.trans h4
    rw [hprod, ← e1] at h6
    have b1 : (law (Gr B)).real E ≤ 1 := measureReal_le_one
    have b2 : (law (Gr B)).real (D) ≤ 1 := measureReal_le_one
    have b3 : 0 ≤ (law (Gr B)).real E := measureReal_nonneg
    have b4 : 0 ≤ (law (Gr B)).real (D) := measureReal_nonneg
    rw [abs_le] at h5 h6 ⊢
    constructor <;> nlinarith
  have h0 : (law (Gr B)).real E - (law (Gr B)).real E ^ 2 = 0 := by
    by_contra hne
    have := key (|(law (Gr B)).real E - (law (Gr B)).real E ^ 2| / 8)
      (by have := abs_pos.2 hne; linarith)
    have := abs_pos.2 hne
    linarith
  have h1 : (law (Gr B)).real E * (1 - (law (Gr B)).real E) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h | h
  · left
    exact (measureReal_eq_zero_iff).1 h
  · right
    have h : (law (Gr B)).real E = 1 := by linarith
    rw [measureReal_def] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top (law (Gr B)) E), h, ENNReal.ofReal_one]

omit [Finite B] in
lemma sig_shift (g : Gam B) (ω : Om B) (p : ℝ) (x : Gam B) :
    Sig (shift (tr g) ω) p x ↔ Sig ω p (g * x) := by
  have := sep_shift g (R := univ) (R' := univ) (by simp) ω p x (x * brg)
  rwa [← mul_assoc] at this

lemma measurableSet_Sig (p : ℝ) (x : Gam B) : MeasurableSet {ω : Om B | Sig ω p x} :=
  measurableSet_sep _ p _ _

/-- **Lemma 4 (b)**, the zero-one law: `P(Σ = ∅)` is zero or one. -/
theorem law_sig_empty (p : ℝ) :
    law (Gr B) {ω | ∀ x, ¬ Sig ω p x} = 0 ∨ law (Gr B) {ω | ∀ x, ¬ Sig ω p x} = 1 := by
  refine law_zero_or_one ?_ fun g ↦ ?_
  · have : {ω : Om B | ∀ x, ¬ Sig ω p x} = ⋂ x, {ω | Sig ω p x}ᶜ := by ext; simp
    rw [this]; exact .iInter fun x ↦ (measurableSet_Sig p x).compl
  · refine Filter.Eventually.of_forall fun ω ↦ propext ?_
    change (∀ x, ¬ Sig (shift (tr g) ω) p x) ↔ ∀ x, ¬ Sig ω p x
    simp only [sig_shift]
    exact ⟨fun h x ↦ by have := h (g⁻¹ * x); rwa [mul_inv_cancel_left] at this, fun h x ↦ h _⟩

/-- If uniqueness does not hold almost surely, then `Σ` is almost surely not empty, and the
probability `a` is positive. -/
lemma not_UIC (hM : 200 ≤ Nat.card B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (h : ¬ UIC B p) :
    (∀ᵐ ω ∂law (Gr B), ∃ x, Sig ω p x) ∧ 0 < law (Gr B) {ω | Sig ω p (1 : Gam B)} := by
  have hreg : ∀ᵐ ω ∂law (Gr B), OneInfinite (openGraph ω p) ↔ ∀ x, ¬ Sig ω p x := by
    filter_upwards [ae_Un hM h0 h1, ae_Ex hM h0 h1, ae_Bl hM h0 h1] with ω u e b
    exact oneInfinite_iff_sig u e b
  have hm : MeasurableSet {ω : Om B | ∀ x, ¬ Sig ω p x} := by
    have : {ω : Om B | ∀ x, ¬ Sig ω p x} = ⋂ x, {ω | Sig ω p x}ᶜ := by ext; simp
    rw [this]; exact .iInter fun x ↦ (measurableSet_Sig p x).compl
  have h1 : law (Gr B) {ω | ∀ x, ¬ Sig ω p x} = 0 := by
    refine (law_sig_empty p).resolve_right fun h' ↦ h ?_
    have h2 : ∀ᵐ ω ∂law (Gr B), ∀ x, ¬ Sig ω p x := (prob_compl_eq_zero_iff hm).2 h'
    filter_upwards [hreg, h2] with ω h3 h4
    exact h3.2 h4
  have h2 : ∀ᵐ ω ∂law (Gr B), ∃ x, Sig ω p x := by
    rw [ae_iff]; simpa using h1
  refine ⟨h2, pos_iff_ne_zero.2 fun h0 ↦ ?_⟩
  have h3 : ∀ x : Gam B, law (Gr B) {ω | Sig ω p x} = 0 := fun x ↦ by
    rw [← h0, ← law_shift (tr x) {ω | Sig ω p 1}]
    congr 1; ext ω
    change _ ↔ Sig (shift (tr x) ω) p 1
    rw [sig_shift, mul_one]; rfl
  have h4 : ∀ᵐ ω ∂law (Gr B), ∀ x, ¬ Sig ω p x := ae_all_iff.2 fun x ↦ by
    rw [ae_iff]; simpa using h3 x
  obtain ⟨ω, ⟨x, hx⟩, h5⟩ := (h2.and h4).exists
  exact h5 x hx

end MinimalSpanningForests
