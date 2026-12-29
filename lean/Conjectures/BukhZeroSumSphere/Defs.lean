import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Conjectures.BukhZeroSumSphere.Kernel

/-!
# Zero-sum triples on the sphere

Bukh's Problem 9 asks for the supremum `maxDensity d` of the normalized surface measures of the
measurable subsets of the unit sphere of `ℝᵈ` that contain no three points `x`, `y`, `z`, equal or
not, with `x + y + z = 0`. Here we give the definitions, identify the normalized surface measure
with the invariant probability `sph`, prove the lower bound by the open hemisphere, and show that
the supremum does not increase with the dimension.
-/

noncomputable section

open MeasureTheory Filter Topology Module Metric
open scoped RealInnerProductSpace Pointwise

namespace BukhZeroSumSphere

/-- Euclidean space of dimension `d`. -/
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit sphere of `ℝᵈ`. -/
abbrev Sph (d : ℕ) := sphere (0 : Eu d) 1

/-- No three points of the set, with repetition allowed, have sum zero. -/
def ZeroSumFree {d : ℕ} (A : Set (Sph d)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, (x : Eu d) + (y : Eu d) + (z : Eu d) ≠ 0

/-- The normalized surface measure on the unit sphere. -/
def surf (d : ℕ) : Measure (Sph d) :=
  ((volume : Measure (Eu d)).toSphere Set.univ)⁻¹ • (volume : Measure (Eu d)).toSphere

/-- The supremum of the normalized surface measures of the measurable sets without zero-sum
triples. -/
def maxDensity (d : ℕ) : ℝ :=
  sSup {m | ∃ A : Set (Sph d), MeasurableSet A ∧ ZeroSumFree A ∧ m = (surf d).real A}

variable {d : ℕ}

theorem nontrivial_eu (hd : 1 ≤ d) : Nontrivial (Eu d) :=
  nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)

theorem isProb_surf (hd : 1 ≤ d) : IsProbabilityMeasure (surf d) := by
  have := nontrivial_eu hd
  refine ⟨?_⟩
  rw [surf, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel ((Measure.measure_univ_ne_zero).mpr (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)

/-- The normalized surface measure is the invariant probability on the sphere. -/
theorem map_surf [Nontrivial (Eu d)] (hd : 1 ≤ d) :
    (surf d).map ((↑) : Sph d → Eu d) = sph (Eu d) := by
  have := isProb_surf hd
  have hc : Measurable ((↑) : Sph d → Eu d) := measurable_subtype_coe
  have : IsProbabilityMeasure ((surf d).map ((↑) : Sph d → Eu d)) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  refine sph_unique ?_ fun k => ?_
  · rw [ae_map_iff hc.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    exact ae_of_all _ fun x => by simp
  · ext s hs
    have hs' := measurable_act_right k hs
    rw [Measure.map_apply (measurable_act_right k) hs, Measure.map_apply hc hs',
      Measure.map_apply hc hs, surf, Measure.smul_apply, Measure.smul_apply,
      Measure.toSphere_apply' _ (hc hs'), Measure.toSphere_apply' _ (hc hs)]
    congr 2
    let φ := Unitary.linearIsometryEquiv k
    have hφ (x : Eu d) : φ x = act k x := rfl
    refine Eq.trans ?_ (φ.measurePreserving.measure_preimage_equiv (f := φ.toMeasurableEquiv) _)
    congr 1
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, act k y, ⟨⟨act k y, by simp [norm_act]⟩, hy, rfl⟩, by
        change _ = φ _
        rw [map_smul, hφ]⟩
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, h⟩
      refine ⟨r, hr, φ.symm y, ⟨⟨φ.symm y, by simp⟩, ?_, rfl⟩, ?_⟩
      · change act k (φ.symm y) ∈ s
        rwa [← hφ, φ.apply_symm_apply]
      · rw [← map_smul]
        exact (φ.symm_apply_eq).mpr h

/-- A set in the space whose points are unit vectors without zero-sum triples. -/
structure Free {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (A : Set E) : Prop where
  meas : MeasurableSet A
  unit : ∀ x ∈ A, ‖x‖ = 1
  free : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z ≠ 0

theorem ZeroSumFree.image {A : Set (Sph d)} (hA : MeasurableSet A) (h : ZeroSumFree A) :
    Free (((↑) : Sph d → Eu d) '' A) where
  meas := (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image' hA
  unit := by rintro _ ⟨x, -, rfl⟩; simp
  free := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact h x hx y hy z hz

theorem surf_eq [Nontrivial (Eu d)] (hd : 1 ≤ d) {S : Set (Eu d)} (hS : MeasurableSet S) :
    (surf d).real (((↑) : Sph d → Eu d) ⁻¹' S) = (sph (Eu d)).real S := by
  rw [← map_surf hd, map_measureReal_apply measurable_subtype_coe hS]

theorem surf_image [Nontrivial (Eu d)] (hd : 1 ≤ d) {A : Set (Sph d)} (hA : MeasurableSet A) :
    (surf d).real A = (sph (Eu d)).real (((↑) : Sph d → Eu d) '' A) := by
  rw [← surf_eq hd ((MeasurableEmbedding.subtype_coe
    isClosed_sphere.measurableSet).measurableSet_image' hA),
    Set.preimage_image_eq _ Subtype.val_injective]

theorem bddAbove_densities (hd : 1 ≤ d) : BddAbove
    {m | ∃ A : Set (Sph d), MeasurableSet A ∧ ZeroSumFree A ∧ m = (surf d).real A} := by
  have := isProb_surf hd
  exact ⟨1, by rintro _ ⟨A, -, -, rfl⟩; exact measureReal_le_one⟩

theorem le_maxDensity [Nontrivial (Eu d)] (hd : 1 ≤ d) {S : Set (Eu d)} (hS : Free S) :
    (sph (Eu d)).real S ≤ maxDensity d := by
  refine le_csSup (bddAbove_densities hd) ⟨(↑) ⁻¹' S, measurable_subtype_coe hS.meas, ?_, ?_⟩
  · exact fun x hx y hy z hz => hS.free x hx y hy z hz
  · rw [surf_eq hd hS.meas]

theorem maxDensity_le [Nontrivial (Eu d)] (hd : 1 ≤ d) {c : ℝ}
    (h : ∀ S : Set (Eu d), Free S → (sph (Eu d)).real S ≤ c) : maxDensity d ≤ c := by
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, fun x hx => hx.elim, rfl⟩ ?_
  rintro _ ⟨A, hA, hf, rfl⟩
  rw [surf_image hd hA]
  exact h _ (hf.image hA)

section Lower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- An open hemisphere has no zero-sum triple. -/
theorem free_hemisphere (e : E) : Free {x : E | ‖x‖ = 1 ∧ 0 < ⟪e, x⟫} where
  meas := (measurableSet_eq_fun measurable_norm measurable_const).inter
    (measurableSet_lt measurable_const (innerSL ℝ e).continuous.measurable)
  unit x hx := hx.1
  free x hx y hy z hz h := by
    have h1 := congrArg (fun v => ⟪e, v⟫) h
    simp only [inner_add_right, inner_zero_right] at h1
    linarith [hx.2, hy.2, hz.2]

end Lower

/-- An equator has measure zero. -/
theorem sph_equator [Nontrivial (Eu d)] (hd : 1 ≤ d) {e : Eu d} (he : e ≠ 0) :
    sph (Eu d) {x | ⟪e, x⟫ = 0} = 0 := by
  have hm : MeasurableSet {x : Eu d | ⟪e, x⟫ = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hc : Measurable ((↑) : Sph d → Eu d) := measurable_subtype_coe
  rw [← map_surf hd, Measure.map_apply hc hm, surf, Measure.smul_apply,
    Measure.toSphere_apply' _ (hc hm)]
  have h : volume ((ℝ ∙ e)ᗮ : Set (Eu d)) = 0 := by
    refine Measure.addHaar_submodule _ _ fun h => he ?_
    have : e ∈ (ℝ ∙ e)ᗮ := h ▸ Submodule.mem_top
    exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp this)
  rw [measure_mono_null ?_ h, mul_zero, smul_zero]
  rintro _ ⟨r, -, _, ⟨y, hy, rfl⟩, rfl⟩
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
  change ⟪e, r • (y : Eu d)⟫ = 0
  rw [inner_smul_right, show ⟪e, (y : Eu d)⟫ = 0 from hy, mul_zero]

/-- The open hemisphere has measure one half. -/
theorem sph_hemisphere [Nontrivial (Eu d)] (hd : 1 ≤ d) {e : Eu d} (he : e ≠ 0) :
    (sph (Eu d)).real {x | ‖x‖ = 1 ∧ 0 < ⟪e, x⟫} = 1 / 2 := by
  have hm := (free_hemisphere e).meas
  set H := {x : Eu d | ‖x‖ = 1 ∧ 0 < ⟪e, x⟫} with hH
  let k : O (Eu d) := ofIso (LinearIsometryEquiv.neg ℝ)
  have hk (x : Eu d) : act k x = -x := rfl
  have h1 : (sph (Eu d)).real (act k ⁻¹' H) = (sph (Eu d)).real H := by
    rw [measureReal_def, (mp_sph k).measure_preimage hm.nullMeasurableSet, measureReal_def]
  have hdis : Disjoint H (act k ⁻¹' H) := by
    rw [Set.disjoint_left]
    rintro x hx hx'
    have h2 := hx.2
    have h3 : 0 < ⟪e, act k x⟫ := hx'.2
    rw [hk, inner_neg_right] at h3
    linarith
  have h2 : (sph (Eu d)).real (H ∪ act k ⁻¹' H) = 1 := by
    have h3 : ∀ᵐ x ∂sph (Eu d), x ∈ H ∪ act k ⁻¹' H := by
      have h4 : ∀ᵐ x ∂sph (Eu d), ⟪e, x⟫ ≠ 0 := by
        rw [ae_iff]; simpa using sph_equator hd he
      filter_upwards [ae_norm, h4] with x hx hx'
      rcases lt_or_gt_of_ne hx' with h | h
      · refine Or.inr ⟨by rw [norm_act, hx], ?_⟩
        rw [hk, inner_neg_right]; linarith
      · exact Or.inl ⟨hx, h⟩
    rw [measureReal_congr (s := H ∪ act k ⁻¹' H) (t := Set.univ) (eventuallyEqSet_univ.mpr h3)]
    simp
  rw [measureReal_union hdis (measurable_act_right k hm), h1] at h2
  linarith

/-- The open hemisphere gives the lower bound. -/
theorem half_le_maxDensity (hd : 1 ≤ d) : 1 / 2 ≤ maxDensity d := by
  have := nontrivial_eu hd
  have he : pole (Eu d) ≠ 0 := fun h => by simpa [h] using norm_pole (Eu d)
  rw [← sph_hemisphere hd he]
  exact le_maxDensity hd (free_hemisphere _)

theorem nonempty_isometry {d' : ℕ} (h : d ≤ d') : Nonempty (Eu d →ₗᵢ[ℝ] Eu d') := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let b' := EuclideanSpace.basisFun (Fin d') ℝ
  let f : Eu d →ₗ[ℝ] Eu d' := b.toBasis.constr ℝ fun i => b' (Fin.castLE h i)
  refine ⟨f.isometryOfOrthonormal (v := b.toBasis) (by simp) ?_⟩
  have : f ∘ b.toBasis = b' ∘ Fin.castLE h := by
    funext i; exact b.toBasis.constr_basis ℝ _ i
  rw [this]
  exact b'.orthonormal.comp _ (Fin.castLE_injective h)

/-- A larger dimension does not give a larger density. -/
theorem maxDensity_anti {d' : ℕ} (hd : 1 ≤ d) (h : d ≤ d') : maxDensity d' ≤ maxDensity d := by
  have := nontrivial_eu hd
  have := nontrivial_eu (hd.trans h)
  refine maxDensity_le (hd.trans h) fun S hS => ?_
  obtain ⟨ι⟩ := nonempty_isometry h
  have hS' (g : O (Eu d')) : Free {x : Eu d | act g (ι x) ∈ S} := {
    meas := ((measurable_act_right g).comp ι.continuous.measurable) hS.meas
    unit := fun x hx => by have := hS.unit _ hx; rwa [norm_act, ι.norm_map] at this
    free := fun x hx y hy z hz h => hS.free _ hx _ hy _ hz (by
      rw [← act_add, ← act_add, ← map_add, ← map_add, h, map_zero]; exact map_zero _) }
  have hind : Measurable (S.indicator (1 : Eu d' → ℝ)) := measurable_one.indicator hS.meas
  have hb (x) : |S.indicator (1 : Eu d' → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [hx]
  have hj : Measurable fun y : O (Eu d') × Eu d => S.indicator (1 : Eu d' → ℝ) (act y.1 (ι y.2)) :=
    hind.comp (measurable_act.comp (measurable_fst.prodMk (ι.continuous.measurable.comp
      measurable_snd)))
  have h1 : (sph (Eu d')).real S =
      ∫ g, ∫ x, S.indicator (1 : Eu d' → ℝ) (act g (ι x)) ∂sph (Eu d) ∂haar (Eu d') := by
    rw [integral_integral_swap (Integrable.of_bound hj.aestronglyMeasurable 1
      (ae_of_all _ fun y => hb _))]
    have h2 : ∀ᵐ x ∂sph (Eu d), ∫ g, S.indicator (1 : Eu d' → ℝ) (act g (ι x)) ∂haar (Eu d') =
        (sph (Eu d')).real S := by
      filter_upwards [ae_norm] with x hx
      rw [← integral_indicator_one hS.meas]
      have h3 := mp_act (p := ι x) (by rw [ι.norm_map, hx])
      rw [← h3.map_eq, integral_map h3.measurable.aemeasurable hind.aestronglyMeasurable]
    rw [integral_congr_ae h2]; simp
  rw [h1]
  calc _ ≤ ∫ _, maxDensity d ∂haar (Eu d') := by
        refine integral_mono_of_nonneg ?_ (integrable_const _) (ae_of_all _ fun g => ?_)
        · exact ae_of_all _ fun g => integral_nonneg fun x => Set.indicator_nonneg (by simp) _
        · refine le_trans (le_of_eq ?_) (le_maxDensity hd (hS' g))
          rw [← integral_indicator_one (hS' g).meas]
          rfl
    _ = maxDensity d := by simp

end BukhZeroSumSphere
