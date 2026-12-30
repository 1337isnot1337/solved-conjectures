import Conjectures.HomogeneousCompactTwoInvariantMeasures.Cantor
import Conjectures.HomogeneousCompactTwoInvariantMeasures.Invariant
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Instances.CantorSet

/-!
# Two invariant measures on a homogeneous compact space

This file formalizes `results/homogeneous-compact-two-invariant-measures/PROOF.md`, which answers
Problem 442Z in D. H. Fremlin's *Measure Theory* and Problem FK in his list of problems.

* `theorem1`: there is a zero-dimensional, separable, first countable compact Hausdorff space in
  which any two points are exchanged by a homeomorphism and whose Radon probability measures that
  are invariant under all homeomorphisms form a segment with two different end points. The space is
  not metrizable (Remark 1).
* `theorem2`: on the Cantor set there are two different atomless probability measures such that the
  homeomorphisms that preserve both act transitively.
* `problem_442Z` and `problem_FK`: the answers to the two problems.

Radon probability measures on compact Hausdorff spaces are regular Borel probability measures. The
proof uses no unproved hypotheses. The steps are in the files of the folder
`HomogeneousCompactTwoInvariantMeasures`:

* `Clopen`: Radon measures and finitely additive functions on clopen sets;
* `Cells`, `Values`, `Group`: the Cantor set `B`, its cells, the two measures, the group `Λ` and
  Lemma 1;
* `Halves`: Lemma 2;
* `Space`: the space `Spl A` with split points, Lemmas 3 and 4;
* `Homogeneous`: Lemma 5 and the rest of Lemma 4;
* `Recursion`: the choice of `A`, Lemma 6;
* `Invariant`: Proposition 7 and the `Λ`-invariant measures on `B`;
* `Cantor`: Brouwer's characterization of the Cantor set and Remark 1.
-/

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped NNReal ENNReal

namespace HomogeneousCompactTwoInvariantMeasures

namespace Spl

variable {A : Set B}

/-- The lift of a probability measure is a probability measure. -/
lemma isProbabilityMeasure_lift {μ : Measure B} [IsProbabilityMeasure μ] {ν : Measure (Spl A)}
    (hν : ∀ V, IsClopen V → ν V = μ (pt '' V)) : IsProbabilityMeasure ν := by
  refine ⟨?_⟩
  rw [hν _ isClopen_univ, image_univ, show range (pt : Spl A → B) = univ from
    range_eq_univ.2 fun x ↦ ⟨lift A x, rfl⟩, measure_univ]

/-- The space `Spl A` is infinite. -/
instance infinite_spl : Infinite (Spl A) := by
  have hB : Infinite B := by
    refine Infinite.of_injective (fun n : ℕ ↦ (Function.update 0 (n + 1) 1 : B)) fun i j h ↦ ?_
    by_contra hij
    have h1 := congrFun h (i + 1)
    simp only [Function.update_self] at h1
    rw [Function.update_of_ne (by omega)] at h1
    have h2 : (1 : Fin (width (i + 1))).val = 0 := congrArg Fin.val h1
    have h3 := four_le_K i
    have h4 : (1 : Fin (width (i + 1))).val = 1 % (K i + 1) := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)] at h2
    exact one_ne_zero h2
  exact Infinite.of_injective (lift A) fun x y h ↦ congrArg pt h

/-- A probability measure on `Spl A` that is invariant under all homeomorphisms is atomless. -/
lemma singleton_of_invariant (hA : Inv A) {ν : Measure (Spl A)} [IsProbabilityMeasure ν]
    (hν : ∀ h : Spl A ≃ₜ Spl A, ν.map h = ν) (z : Spl A) : ν {z} = 0 := by
  by_contra hz
  have h1 : ∀ w, ν {z} ≤ ν {w} := by
    intro w
    by_cases hzw : z = w
    · rw [hzw]
    · obtain ⟨h, hh, -⟩ := exists_exchange hA hzw
      conv_rhs => rw [← hν h, Measure.map_apply h.continuous.measurable (measurableSet_singleton w)]
      exact measure_mono (singleton_subset_iff.2 hh)
  have h2 := Measure.finite_const_le_meas_of_disjoint_iUnion ν (pos_iff_ne_zero.2 hz)
    (As := fun w : Spl A ↦ {w}) (fun w ↦ measurableSet_singleton w)
    (fun w w' h ↦ disjoint_singleton.2 h) (measure_ne_top _ _)
  rw [show {w : Spl A | ν {z} ≤ ν {w}} = univ from eq_univ_of_forall h1] at h2
  exact infinite_univ h2

/-- The Radon probability measures on `Spl A` that are invariant under all homeomorphisms are lifts
of combinations of the two measures on `B`. -/
lemma mem_segment (hA : Inv A) {ν₁ ν₂ : Measure (Spl A)}
    (h₁ : ∀ V, IsClopen V → ν₁ V = m false (pt '' V))
    (h₂ : ∀ V, IsClopen V → ν₂ V = m true (pt '' V))
    {ν : Measure (Spl A)} [IsProbabilityMeasure ν] [ν.Regular]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [ν₁.Regular] [ν₂.Regular]
    (hν : ∀ h : Spl A ≃ₜ Spl A, ν.map h = ν) : ν ∈ segment ℝ≥0 ν₁ ν₂ := by
  have h0 := singleton_of_invariant hA hν
  have hpt : Measurable (pt : Spl A → B) := continuous_pt.measurable
  have : IsProbabilityMeasure (ν.map pt) :=
    (Measure.isProbabilityMeasure_map_iff hpt.aemeasurable).2 inferInstance
  obtain ⟨p, q, hpq, hμ⟩ := exists_combination (μ := ν.map pt) fun g hg ↦ by
    conv_rhs => rw [← hν (hat hA hg)]
    rw [Measure.map_map g.continuous.measurable hpt,
      Measure.map_map hpt (hat hA hg).continuous.measurable]
    rfl
  have hlift : ∀ V, IsClopen V → ν V = ν.map pt (pt '' V) := by
    intro V hV
    rw [Measure.map_apply hpt (isClosed_image_pt hV.isClosed).measurableSet]
    have h1 : (⋃ y ∈ cut V, {z : Spl A | z.pt = y}).Finite :=
      (finite_cut hV).biUnion fun y _ ↦ finite_fiber y
    have h2 : pt ⁻¹' (pt '' V) ⊆ V ∪ ⋃ y ∈ cut V, {z : Spl A | z.pt = y} := by
      intro z hz
      by_cases hzV : z ∈ V
      · exact Or.inl hzV
      · exact Or.inr (mem_iUnion₂.2 ⟨z.pt, ⟨hz, z, hzV, rfl⟩, rfl⟩)
    refine le_antisymm (measure_mono (subset_preimage_image _ _)) ((measure_mono h2).trans ?_)
    refine (measure_union_le _ _).trans ?_
    rw [null_of_countable h0 h1.countable, add_zero]
  refine ⟨p, q, zero_le, zero_le, hpq, ?_⟩
  refine ext_of_clopen fun V hV ↦ ?_
  rw [hlift V hV, hμ, Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.smul_apply, h₁ V hV, h₂ V hV]

end Spl

/-- **Theorem 1.** There is a compact Hausdorff space `X` that is zero-dimensional, separable and
first countable, such that any two points of `X` are exchanged by a homeomorphism of `X`, and the
Radon (that is, regular Borel) probability measures on `X` that are invariant under all
homeomorphisms of `X` form a segment with two different end points. The space `X` is not metrizable;
this is part of Remark 1. -/
theorem theorem1 : ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X)
    (_ : BorelSpace X), CompactSpace X ∧ T2Space X ∧ ZeroDimensionalSpace X ∧ SeparableSpace X ∧
      FirstCountableTopology X ∧ ¬ MetrizableSpace X ∧
      (∀ x y : X, ∃ h : X ≃ₜ X, h x = y ∧ h y = x) ∧
      ∃ μ₁ μ₂ : Measure X, μ₁ ≠ μ₂ ∧
        {ν : Measure X | IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ h : X ≃ₜ X, ν.map h = ν} =
          segment ℝ≥0 μ₁ μ₂ := by
  obtain ⟨Q, hQc, hQ⟩ := exists_countable_dense B
  obtain ⟨A, hA, hAQ, hA1, hA2⟩ := exists_set hQc hQ
  obtain ⟨ν₁, hr₁, h₁⟩ := Spl.exists_lift A (m false) (measure_singleton_m false)
  obtain ⟨ν₂, hr₂, h₂⟩ := Spl.exists_lift A (m true) (measure_singleton_m true)
  have hp₁ := Spl.isProbabilityMeasure_lift h₁
  have hp₂ := Spl.isProbabilityMeasure_lift h₂
  have hi₁ : ∀ h : Spl A ≃ₜ Spl A, ν₁.map h = ν₁ := Spl.map_homeo hQ hA1 hA2
    (measure_singleton_m false) (fun g hg ↦ map_m false hg) h₁
  have hi₂ : ∀ h : Spl A ≃ₜ Spl A, ν₂.map h = ν₂ := Spl.map_homeo hQ hA1 hA2
    (measure_singleton_m true) (fun g hg ↦ map_m true hg) h₂
  have hhom : ∀ x y : Spl A, ∃ h : Spl A ≃ₜ Spl A, h x = y ∧ h y = x := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨Homeomorph.refl _, hxy, hxy.symm⟩
    · obtain ⟨h, h1, h2, -⟩ := Spl.exists_exchange hA hxy
      exact ⟨h, h1, h2⟩
  refine ⟨Spl A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨_, hQc.image _, Spl.dense_lift hQ⟩, inferInstance, ?_, hhom, ν₁, ν₂, ?_, ?_⟩
  · exact not_metrizable_of_invariant (fun x y ↦ (hhom x y).imp fun h hh ↦ hh.1) ν₁ hi₁
  · intro h
    exact m_ne (Spl.lift_injective h₁ (h ▸ h₂))
  · ext ν
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact Spl.mem_segment hA h₁ h₂ h3
    · rintro ⟨p, q, -, -, hpq, rfl⟩
      have hpq' : (p : ℝ≥0∞) + q = 1 := by exact_mod_cast hpq
      refine ⟨⟨?_⟩, inferInstance, fun h ↦ ?_⟩
      · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ]
        simpa [ENNReal.smul_def] using hpq'
      · rw [Measure.map_add _ _ h.continuous.measurable,
          Measure.map_smul _ h.continuous.measurable.aemeasurable,
          Measure.map_smul _ h.continuous.measurable.aemeasurable, hi₁, hi₂]

/-- The space `B` is homeomorphic to the Cantor set. -/
theorem nonempty_homeomorph_B : Nonempty (B ≃ₜ cantorSet) := by
  obtain ⟨h⟩ := nonempty_homeomorph_cantor (X := B) fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_cell_subset (hx.mem_nhds rfl)
    obtain ⟨y, hy, hy'⟩ := exists_mem_diff n x
    rw [hn hy] at hy'
    exact hy' (mem_cell_self _ _)
  exact ⟨h.trans cantorSetHomeomorphNatToBool.symm⟩

/-- For empty `A` the space `Spl A` is `B`. -/
theorem nonempty_homeomorph_spl : Nonempty (Spl ∅ ≃ₜ B) :=
  ⟨Spl.continuous_pt.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Spl.pt
    ⟨fun z w h ↦ by
      rw [Spl.eq_lift (notMem_empty z.pt), Spl.eq_lift (notMem_empty w.pt), h],
      fun x ↦ ⟨Spl.lift ∅ x, rfl⟩⟩)⟩

/-- **Theorem 2.** On the Cantor set (every space that is homeomorphic to Mathlib's `cantorSet`)
there are two different atomless Borel probability measures such that the group of all
homeomorphisms that preserve both measures is transitive. -/
theorem theorem2 {C : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    (hC : Nonempty (C ≃ₜ cantorSet)) :
    ∃ μ₁ μ₂ : Measure C, IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧ μ₁ ≠ μ₂ ∧
      (∀ x, μ₁ {x} = 0) ∧ (∀ x, μ₂ {x} = 0) ∧
      ∀ x y, ∃ h : C ≃ₜ C, μ₁.map h = μ₁ ∧ μ₂.map h = μ₂ ∧ h x = y := by
  obtain ⟨e₁⟩ := hC
  obtain ⟨e₂⟩ := nonempty_homeomorph_B
  obtain ⟨e₃⟩ := nonempty_homeomorph_spl
  let q : Spl ∅ ≃ₜ C := (e₃.trans e₂).trans e₁.symm
  have hA : Spl.Inv ∅ := fun _ _ _ h ↦ absurd h (notMem_empty _)
  obtain ⟨ν₁, hr₁, h₁⟩ := Spl.exists_lift ∅ (m false) (measure_singleton_m false)
  obtain ⟨ν₂, hr₂, h₂⟩ := Spl.exists_lift ∅ (m true) (measure_singleton_m true)
  have hp₁ := Spl.isProbabilityMeasure_lift h₁
  have hp₂ := Spl.isProbabilityMeasure_lift h₂
  have ha₁ := Spl.lift_singleton (measure_singleton_m false) h₁
  have ha₂ := Spl.lift_singleton (measure_singleton_m true) h₂
  have hC2 : T2Space C := q.t2Space
  have hqm := q.continuous.measurable
  have hatom : ∀ ν : Measure (Spl ∅), (∀ z, ν {z} = 0) → ∀ x, ν.map q {x} = 0 := by
    intro ν hν x
    rw [Measure.map_apply hqm (measurableSet_singleton x)]
    exact measure_mono_null (fun z hz ↦ q.eq_symm_apply.2 hz) (hν (q.symm x))
  refine ⟨ν₁.map q, ν₂.map q,
    (Measure.isProbabilityMeasure_map_iff hqm.aemeasurable).2 inferInstance,
    (Measure.isProbabilityMeasure_map_iff hqm.aemeasurable).2 inferInstance, fun h ↦ ?_,
    hatom _ ha₁, hatom _ ha₂, fun x y ↦ ?_⟩
  · have h3 : ν₁ = ν₂ := q.toMeasurableEquiv.map_measurableEquiv_injective h
    exact m_ne (Spl.lift_injective h₁ (h3 ▸ h₂))
  · by_cases hxy : x = y
    · exact ⟨Homeomorph.refl C, Measure.map_id, Measure.map_id, hxy⟩
    · obtain ⟨h, h3, -, h4⟩ := Spl.exists_exchange hA (x := q.symm x) (y := q.symm y)
        fun h ↦ hxy (q.symm.injective h)
      have key : ∀ ν : Measure (Spl ∅), ν.map h = ν →
          (ν.map q).map ((q.symm.trans h).trans q) = ν.map q := by
        intro ν hν
        conv_rhs => rw [← hν]
        rw [Measure.map_map (Homeomorph.continuous _).measurable hqm,
          Measure.map_map hqm h.continuous.measurable]
        congr 1
        funext z
        simp
      refine ⟨(q.symm.trans h).trans q, key ν₁ (h4 ν₁ hp₁ ha₁ fun g hg ↦ ?_),
        key ν₂ (h4 ν₂ hp₂ ha₂ fun g hg ↦ ?_), ?_⟩
      · exact Spl.map_hat_lift hA h₁ hg (map_m false hg)
      · exact Spl.map_hat_lift hA h₂ hg (map_m true hg)
      · change q (h (q.symm x)) = y
        rw [h3, q.apply_symm_apply]

/-- **The answer to Problem 442Z is no.** It is not true that on every compact Hausdorff space whose
homeomorphisms act transitively there is at most one Radon probability measure that is invariant
under all homeomorphisms. -/
theorem problem_442Z : ¬ ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X], (∀ x y : X, ∃ h : X ≃ₜ X, h x = y) →
      ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ.Regular → ν.Regular →
        (∀ h : X ≃ₜ X, μ.map h = μ) → (∀ h : X ≃ₜ X, ν.map h = ν) → μ = ν := by
  intro H
  obtain ⟨X, _, _, _, _, _, -, -, -, -, h1, μ₁, μ₂, h2, h3⟩ := theorem1
  obtain ⟨a1, a2, a3⟩ := h3.symm ▸ left_mem_segment ℝ≥0 μ₁ μ₂
  obtain ⟨b1, b2, b3⟩ := h3.symm ▸ right_mem_segment ℝ≥0 μ₁ μ₂
  exact h2 (H X (fun x y ↦ (h1 x y).imp fun h hh ↦ hh.1) μ₁ μ₂ a1 b1 a2 b2 a3 b3)

/-- **The answer to Problem FK is yes**, also for compact spaces: on the Cantor set there are a
transitive group `G` of homeomorphisms and two nonzero `G`-invariant Radon measures that are not
multiples of each other. -/
theorem problem_FK : ∃ (G : Subgroup (cantorSet ≃ₜ cantorSet)) (μ₁ μ₂ : Measure cantorSet),
    (∀ x y, ∃ g ∈ G, g x = y) ∧ μ₁.Regular ∧ μ₂.Regular ∧ μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧
      (∀ g ∈ G, μ₁.map g = μ₁) ∧ (∀ g ∈ G, μ₂.map g = μ₂) ∧
      ∀ c : ℝ≥0∞, μ₁ ≠ c • μ₂ ∧ μ₂ ≠ c • μ₁ := by
  obtain ⟨μ₁, μ₂, h1, h2, h3, -, -, h4⟩ := theorem2 ⟨Homeomorph.refl cantorSet⟩
  have key : ∀ (μ ν : Measure cantorSet), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      ∀ c : ℝ≥0∞, μ = c • ν → μ = ν := by
    intro μ ν _ _ c h
    have h5 : (1 : ℝ≥0∞) = c := by
      have := congrArg (fun ρ : Measure cantorSet ↦ ρ univ) h
      simpa using this
    rw [h, ← h5, one_smul]
  have hK : CompactSpace cantorSet := isCompact_iff_compactSpace.1 isCompact_cantorSet
  let G : Subgroup (cantorSet ≃ₜ cantorSet) :=
    { carrier := {g | μ₁.map g = μ₁ ∧ μ₂.map g = μ₂}
      one_mem' := ⟨Measure.map_id, Measure.map_id⟩
      mul_mem' := by
        have h5 : ∀ (μ : Measure cantorSet) (g g' : cantorSet ≃ₜ cantorSet), μ.map g = μ →
            μ.map g' = μ → μ.map (g * g' : cantorSet ≃ₜ cantorSet) = μ := by
          intro μ g g' hg hg'
          conv_rhs => rw [← hg, ← hg']
          rw [Measure.map_map g.continuous.measurable g'.continuous.measurable]
          rfl
        exact fun {g g'} hg hg' ↦ ⟨h5 _ _ _ hg.1 hg'.1, h5 _ _ _ hg.2 hg'.2⟩
      inv_mem' := by
        have h5 : ∀ (μ : Measure cantorSet) (g : cantorSet ≃ₜ cantorSet), μ.map g = μ →
            μ.map (g⁻¹ : cantorSet ≃ₜ cantorSet) = μ := by
          intro μ g hg
          conv_lhs => rw [← hg]
          rw [Measure.map_map (Homeomorph.continuous _).measurable g.continuous.measurable]
          refine Eq.trans ?_ Measure.map_id
          congr 1
          funext x
          exact g.symm_apply_apply x
        exact fun {g} hg ↦ ⟨h5 _ _ hg.1, h5 _ _ hg.2⟩ }
  refine ⟨G, μ₁, μ₂, fun x y ↦ ?_, inferInstance, inferInstance, IsProbabilityMeasure.ne_zero μ₁,
    IsProbabilityMeasure.ne_zero μ₂, fun g hg ↦ hg.1, fun g hg ↦ hg.2, fun c ↦
      ⟨fun h ↦ h3 (key _ _ h1 h2 c h), fun h ↦ h3 (key _ _ h2 h1 c h).symm⟩⟩
  obtain ⟨h, h5, h6, h7⟩ := h4 x y
  exact ⟨h, ⟨h5, h6⟩, h7⟩

/-- **Lemma 2(b).** The values of both halves at `x` lie in the group `Γ`. -/
theorem v_halves_mem_Gam (x : B) : v (Lft x) ∈ Gam ∧ v (Lft x ∪ {x})ᶜ ∈ Gam := by
  have key : ∀ S, Side x S → v S ∈ Gam := fun S h ↦ by
    rw [← v_inter_add_diff S (measurableSet_cell 0 x)]
    exact Gam.add_mem (h.val 0) (v_mem_Gam (h.clopen 0))
  exact ⟨key _ (side_left x), key _ (side_right x)⟩

namespace Spl

variable {A Q : Set B}

/-- Statement (7) of the written proof: the fibres of `limit δ` have at most two points. -/
theorem encard_limit_fiber_le_two (hQ : Dense Q) (h : Spl A ≃ₜ Spl A) (y : B) :
    {x ∈ Dom (del Q h) | limit (del Q h) x = y}.encard ≤ 2 := by
  have h1 : InjOn (fun x ↦ (h (lift A x)).sd) {x ∈ Dom (del Q h) | limit (del Q h) x = y} := by
    rintro x ⟨hx, hxy⟩ x' ⟨hx', hxy'⟩ hs
    refine congrArg pt (h.injective (Spl.ext ?_ hs))
    exact ((pt_homeo hQ h (lift A x) hx).trans hxy).trans
      ((pt_homeo hQ h (lift A x') hx').trans hxy').symm
  rw [← h1.encard_image]
  refine (encard_le_encard (t := {false, true}) fun b _ ↦ by cases b <;> simp).trans ?_
  exact (encard_pair Bool.false_ne_true).le

/-- **Lemma 4(b).** An atomless Borel probability measure on `B` has exactly one lift to a Radon
probability measure on `Spl A`. -/
theorem existsUnique_lift (A : Set B) (μ : Measure B) [IsProbabilityMeasure μ]
    (h0 : ∀ x, μ {x} = 0) : ∃! ν : Measure (Spl A), IsProbabilityMeasure ν ∧ ν.Regular ∧
      ∀ V, IsClopen V → ν V = μ (pt '' V) := by
  obtain ⟨ν, hr, hν⟩ := exists_lift A μ h0
  refine ⟨ν, ⟨isProbabilityMeasure_lift hν, hr, hν⟩, ?_⟩
  rintro ν' ⟨-, hr', hν'⟩
  exact ext_of_clopen fun V hV ↦ (hν' V hV).trans (hν V hV).symm

end Spl

end HomogeneousCompactTwoInvariantMeasures
