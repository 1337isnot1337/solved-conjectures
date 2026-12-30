import Conjectures.HomogeneousCompactTwoInvariantMeasures.Clopen
import Mathlib.Topology.ClopenBox

/-!
# Characterization of the Cantor set, and Remark 1

`nonempty_homeomorph_cantor` is Brouwer's theorem: a nonempty compact Hausdorff second countable
space with a basis of clopen sets and without isolated points is homeomorphic to `ℕ → Bool`. It is
used to transfer Theorem 2 to the Cantor set. The rest of the file proves Remark 1 of the written
proof: no probability measure on the Cantor set is invariant under all homeomorphisms, and so an
infinite homogeneous compact space with an invariant probability measure is not metrizable if it is
zero-dimensional.
-/

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal

namespace HomogeneousCompactTwoInvariantMeasures

section brouwer

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

omit [CompactSpace X] in
/-- One step of the scheme: a nonempty clopen set is divided into two nonempty clopen sets, and
according to `U` if this is possible. -/
lemma exists_split (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) {U D : Set X} (hU : IsClopen U)
    (hD : IsClopen D) (hD' : D.Nonempty) :
    ∃ S ⊆ D, IsClopen S ∧ S.Nonempty ∧ (D \ S).Nonempty ∧ (D ⊆ U ∨ D ∩ U = ∅ ∨ S = D ∩ U) := by
  by_cases h1 : D ⊆ U ∨ D ∩ U = ∅
  · obtain ⟨x, hx⟩ := hD'
    have h2 : ∃ y ∈ D, y ≠ x := by
      by_contra! h
      exact hX x ((eq_singleton_iff_unique_mem.2 ⟨hx, h⟩) ▸ hD.isOpen)
    obtain ⟨y, hy, hyx⟩ := h2
    obtain ⟨S, hS, hyS, hSD⟩ := exists_isClopen_mem_of_isOpen
      (hD.isOpen.inter (isOpen_compl_singleton (x := x))) ⟨hy, hyx⟩
    refine ⟨S, fun z hz ↦ (hSD hz).1, hS, ⟨y, hyS⟩, ⟨x, hx, fun h ↦ (hSD h).2 rfl⟩, ?_⟩
    rcases h1 with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  · rw [not_or] at h1
    refine ⟨D ∩ U, inter_subset_left, hD.inter hU, nonempty_iff_ne_empty.2 h1.2, ?_,
      Or.inr (Or.inr rfl)⟩
    obtain ⟨x, hx, hxU⟩ := not_subset.1 h1.1
    exact ⟨x, hx, fun h ↦ hxU h.2⟩

open Classical in
/-- **Brouwer's theorem.** A nonempty compact Hausdorff second countable zero-dimensional space
without isolated points is homeomorphic to the Cantor set. -/
theorem nonempty_homeomorph_cantor [SecondCountableTopology X] [Nonempty X]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) : Nonempty (X ≃ₜ (ℕ → Bool)) := by
  have : Countable (Clopens X) := Clopens.countable_iff_secondCountable.2 inferInstance
  obtain ⟨U, hU⟩ := exists_surjective_nat (Clopens X)
  have h1 : ∀ n (D : Set X), ∃ S, IsClopen D → D.Nonempty → S ⊆ D ∧ IsClopen S ∧ S.Nonempty ∧
      (D \ S).Nonempty ∧ (D ⊆ U n ∨ D ∩ U n = ∅ ∨ S = D ∩ U n) := by
    intro n D
    by_cases h : IsClopen D ∧ D.Nonempty
    · obtain ⟨S, h1, h2⟩ := exists_split hX (U n).isClopen h.1 h.2
      exact ⟨S, fun _ _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose S hS using h1
  let T : (ℕ → Bool) → ℕ → Set X := fun c n ↦
    Nat.rec univ (fun n D ↦ if c n = true then S n D else D \ S n D) n
  have hT : ∀ c n, T c (n + 1) = if c n = true then S n (T c n) else T c n \ S n (T c n) :=
    fun _ _ ↦ rfl
  have hTc : ∀ c n, IsClopen (T c n) ∧ (T c n).Nonempty := by
    intro c n
    induction n with
    | zero => exact ⟨isClopen_univ, univ_nonempty⟩
    | succ n ih =>
      obtain ⟨-, h1, h2, h3, -⟩ := hS n _ ih.1 ih.2
      rw [hT]
      split_ifs
      exacts [⟨h1, h2⟩, ⟨ih.1.diff h1, h3⟩]
  have hTs : ∀ c n, T c (n + 1) ⊆ T c n := by
    intro c n
    rw [hT]
    split_ifs
    exacts [(hS n _ (hTc c n).1 (hTc c n).2).1, sdiff_subset]
  have hTa : ∀ c, Antitone (T c) := fun c ↦ antitone_nat_of_succ_le (hTs c)
  have hTe : ∀ c c' n, (∀ i < n, c i = c' i) → T c n = T c' n := by
    intro c c' n h
    induction n with
    | zero => rfl
    | succ n ih => rw [hT, hT, ih fun i hi ↦ h i (by omega), h n n.lt_succ_self]
  have hTn : ∀ c, (⋂ n, T c n).Nonempty := fun c ↦
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (hTs c)
      (fun n ↦ (hTc c n).2) (hTc c 0).1.isClosed.isCompact fun n ↦ (hTc c n).1.isClosed
  choose f hf using hTn
  have hfm : ∀ c n, f c ∈ T c n := fun c n ↦ mem_iInter.1 (hf c) n
  have huniq : ∀ c x, (∀ n, x ∈ T c n) → x = f c := by
    intro c x hx
    by_contra hne
    obtain ⟨V, hV, hxV, hVf⟩ := exists_isClopen_mem_of_isOpen
      (isOpen_compl_singleton (x := f c)) hne
    obtain ⟨n, hn⟩ := hU ⟨V, hV⟩
    have hn' : (U n : Set X) = V := by rw [hn]; rfl
    obtain ⟨-, -, -, -, h1⟩ := hS n _ (hTc c n).1 (hTc c n).2
    rw [hn'] at h1
    rcases h1 with h1 | h1 | h1
    · exact hVf (h1 (hfm c n)) rfl
    · exact (h1 ▸ (⟨hx n, hxV⟩ : x ∈ T c n ∩ V) : x ∈ (∅ : Set X))
    · have h2 := hx (n + 1)
      have h3 := hfm c (n + 1)
      rw [hT, h1] at h2 h3
      split_ifs at h2 h3
      · exact hVf h3.2 rfl
      · exact h2.2 ⟨hx n, hxV⟩
  have hinj : Function.Injective f := by
    intro c c' h
    by_contra hne
    have h1 : ∃ n, c n ≠ c' n := by
      by_contra! h1
      exact hne (funext h1)
    have h2 := Nat.find_spec h1
    set n := Nat.find h1
    have h3 : T c n = T c' n := hTe c c' n fun i hi ↦ not_not.1 (Nat.find_min h1 hi)
    have h4 := hfm c (n + 1)
    have h5 := hfm c' (n + 1)
    rw [← h] at h5
    rw [hT] at h4 h5
    rw [← h3] at h5
    cases h6 : c n <;> cases h7 : c' n <;> simp only [h6, h7, ite_true, Bool.false_eq_true,
      ite_false, ne_eq, not_true_eq_false] at h2 h4 h5
    · exact h4.2 h5
    · exact h5.2 h4
  have hsurj : Function.Surjective f := by
    intro x
    let E : ℕ → Set X := fun n ↦
      Nat.rec univ (fun n D ↦ if x ∈ S n D then S n D else D \ S n D) n
    have hE : ∀ n, E (n + 1) = if x ∈ S n (E n) then S n (E n) else E n \ S n (E n) := fun _ ↦ rfl
    have hxE : ∀ n, x ∈ E n := by
      intro n
      induction n with
      | zero => exact mem_univ x
      | succ n ih =>
        rw [hE]
        split_ifs with h
        exacts [h, ⟨ih, h⟩]
    let c : ℕ → Bool := fun n ↦ decide (x ∈ S n (E n))
    have hET : ∀ n, T c n = E n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [hT, hE, ih]; simp only [c, decide_eq_true_eq]
    exact ⟨c, (huniq c x fun n ↦ hET n ▸ hxE n).symm⟩
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun c ↦ ?_
    refine tendsto_def.2 fun O hO ↦ ?_
    have h1 : ⋂ n, T c n = {f c} := by
      ext x
      exact ⟨fun hx ↦ huniq c x (mem_iInter.1 hx), fun hx ↦ by
        rw [mem_singleton_iff.1 hx]
        exact hf c⟩
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_compactSpace (V := T c)
      (directed_of_isDirected_le fun _ _ h ↦ hTa c h) (fun n ↦ (hTc c n).1.isClosed) (U := O) (by
        rw [h1, nhdsSet_singleton]
        exact hO)
    have h2 : ∀ᶠ c' in 𝓝 c, ∀ i ∈ Finset.range n, c' i = c i :=
      (Finset.eventually_all _).2 fun i _ ↦
        (continuous_apply i).continuousAt.eventually_mem ((isOpen_discrete {c i}).mem_nhds rfl)
    filter_upwards [h2] with c' hc'
    refine hn ?_
    rw [hTe c c' n fun i hi ↦ (hc' i (Finset.mem_range.2 hi)).symm]
    exact hfm c' n
  exact ⟨(hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm⟩

end brouwer

/-! ### Remark 1 -/

/-- A homeomorphism between disjoint clopen sets extends to a homeomorphism of the space that maps
one set to the other. -/
lemma exists_homeomorph_of_clopen {X : Type*} [TopologicalSpace X] {U V : Set X} (hU : IsClopen U)
    (hV : IsClopen V) (hUV : Disjoint U V) (e : U ≃ₜ V) : ∃ h : X ≃ₜ X, h ⁻¹' V = U := by
  classical
  let f : X → X := fun x ↦
    if hx : x ∈ U then (e ⟨x, hx⟩).1 else if hx : x ∈ V then (e.symm ⟨x, hx⟩).1 else x
  have h1 : ∀ x (hx : x ∈ U), f x = (e ⟨x, hx⟩).1 := fun x hx ↦ dite_eq_left hx
  have h2 : ∀ x (hx : x ∈ V), f x = (e.symm ⟨x, hx⟩).1 := fun x hx ↦
    (dite_eq_right fun h ↦ disjoint_left.1 hUV h hx).trans (dite_eq_left hx)
  have h3 : ∀ x, x ∉ U → x ∉ V → f x = x := fun x hx hx' ↦
    (dite_eq_right hx).trans (dite_eq_right hx')
  have hinv : ∀ x, f (f x) = x := by
    intro x
    by_cases hx : x ∈ U
    · rw [h1 x hx, h2 _ (e ⟨x, hx⟩).2]
      simp
    · by_cases hx' : x ∈ V
      · rw [h2 x hx', h1 _ (e.symm ⟨x, hx'⟩).2]
        simp
      · rw [h3 x hx hx', h3 x hx hx']
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : x ∈ U
    · refine (hU.isOpen.continuousOn_iff.1 ?_) hx
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp e.continuous).congr fun y ↦ (h1 y.1 y.2).symm
    · by_cases hx' : x ∈ V
      · refine (hV.isOpen.continuousOn_iff.1 ?_) hx'
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp e.symm.continuous).congr fun y ↦ (h2 y.1 y.2).symm
      · refine continuousAt_id.congr ?_
        filter_upwards [hU.compl.isOpen.mem_nhds hx, hV.compl.isOpen.mem_nhds hx'] with y hy hy'
        exact (h3 y hy hy').symm
  refine ⟨⟨⟨f, f, hinv, hinv⟩, hcont, hcont⟩, ?_⟩
  ext x
  change f x ∈ V ↔ x ∈ U
  by_cases hx : x ∈ U
  · rw [h1 x hx]
    exact iff_of_true (e ⟨x, hx⟩).2 hx
  · refine iff_of_false (fun h ↦ ?_) hx
    by_cases hx' : x ∈ V
    · rw [h2 x hx'] at h
      exact disjoint_left.1 hUV (e.symm ⟨x, hx'⟩).2 h
    · rw [h3 x hx hx'] at h
      exact hx' h

section remark

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

/-- No probability measure on a compact metrizable zero-dimensional space without isolated points
is invariant under all homeomorphisms. -/
theorem not_invariant_of_perfect [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ h : X ≃ₜ X, μ.map h ≠ μ := by
  by_contra! hμ
  have hc : ∀ U : Set X, IsClopen U → U.Nonempty → Nonempty (U ≃ₜ (ℕ → Bool)) := by
    intro U hU hU'
    have := hU'.to_subtype
    have := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
    refine nonempty_homeomorph_cantor fun x hx ↦ hX x.1 ?_
    have := hU.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hx
    rwa [image_singleton] at this
  have heq : ∀ U V : Set X, IsClopen U → IsClopen V → U.Nonempty → V.Nonempty → Disjoint U V →
      μ U = μ V := by
    intro U V hU hV hU' hV' hUV
    obtain ⟨e⟩ := hc U hU hU'
    obtain ⟨e'⟩ := hc V hV hV'
    obtain ⟨h, hh⟩ := exists_homeomorph_of_clopen hU hV hUV (e.trans e'.symm)
    rw [← hh, ← Measure.map_apply h.continuous.measurable hV.isOpen.measurableSet, hμ]
  obtain ⟨x⟩ := Measure.nonempty_of_neZero μ
  obtain ⟨U, -, hU, hU1, hU2, -⟩ := exists_split hX isClopen_univ isClopen_univ ⟨x, mem_univ x⟩
  have hV : IsClopen (univ \ U) := isClopen_univ.diff hU
  obtain ⟨V, hVU, hV1, hV2, hV3, -⟩ := exists_split hX isClopen_univ hV hU2
  set W := (univ \ U) \ V
  have h1 := heq U V hU hV1 hU1 hV2 (disjoint_left.2 fun x hx hx' ↦ (hVU hx').2 hx)
  have h2 := heq U W hU (hV.diff hV1) hU1 hV3 (disjoint_left.2 fun x hx hx' ↦ hx'.1.2 hx)
  have h3 := heq U (univ \ U) hU hV hU1 hU2 disjoint_sdiff_self_right
  have h4 : μ (univ \ U) = μ V + μ W := by
    rw [← measure_union disjoint_sdiff_self_right (hV.diff hV1).isOpen.measurableSet,
      union_sdiff_cancel hVU]
  rw [← h3, ← h1, ← h2] at h4
  have h5 : μ U = 0 := by
    have h6 : μ U + 0 = μ U + μ U := by rw [add_zero]; exact h4
    exact ((ENNReal.add_right_inj (measure_ne_top μ U)).1 h6).symm
  have h6 : μ univ = μ U + μ (univ \ U) := by
    rw [← measure_union disjoint_sdiff_self_right hV.isOpen.measurableSet,
      union_sdiff_cancel (subset_univ U)]
  rw [← h3, h5, measure_univ, add_zero] at h6
  exact one_ne_zero h6

/-- **Remark 1.** An infinite homogeneous zero-dimensional compact Hausdorff space with a
probability measure that is invariant under all homeomorphisms is not metrizable. This applies to
the space of Theorem 1. -/
theorem not_metrizable_of_invariant [Infinite X] [MeasurableSpace X] [BorelSpace X]
    (hh : ∀ x y : X, ∃ h : X ≃ₜ X, h x = y) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : ∀ h : X ≃ₜ X, μ.map h = μ) : ¬ MetrizableSpace X := by
  intro _
  let := metrizableSpaceMetric X
  have hX : ∀ x : X, ¬ IsOpen ({x} : Set X) := by
    intro x hx
    have h1 : ∀ y : X, IsOpen ({y} : Set X) := by
      intro y
      obtain ⟨h, rfl⟩ := hh x y
      rw [← image_singleton]
      exact h.isOpenMap _ hx
    have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 h1
    have : Finite X := finite_of_compact_of_discrete
    exact _root_.not_finite X
  obtain ⟨h, h1⟩ := not_invariant_of_perfect hX μ
  exact h1 (hμ h)

end remark

end HomogeneousCompactTwoInvariantMeasures
