import Conjectures.PositiveOperatorRange.Circle
import Conjectures.PositiveOperatorRange.RegularOpen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A positive operator on `L0` of the regular open algebra whose range is not order-closed

D. H. Fremlin asks in *Measure Theory*, Volume 3, Problem 375Z: let `𝔊` be the regular open algebra
of `ℝ` and `L0 = L0(𝔊)`. If `T : L0 → L0` is a positive linear operator, must `T[L0]` be
order-closed? The answer is no.

* `exists_monotone_seq`, `range_ne_univ`: the two parts of the theorem for the operator
  `T f = f + f ∘ φ` on the circle, where `φ` is the rotation by an irrational `α`.
* `exists_operator_real`: such an operator on the space of real functions on `ℝ` with the Baire
  property modulo meager sets.
* `exists_operator_regularOpen`, `fremlin_375Z`: such an operator on `L0(𝔊)` in Fremlin's
  definition, and the negative answer to the problem.
-/

namespace PositiveOperatorRange

open Set Filter Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Restriction to a dense open subspace -/

/-- A property that holds on a comeager set of a dense open subspace holds on a comeager set of the
space. -/
theorem eventually_of_isOpenEmbedding {i : Y → X} (hi : IsOpenEmbedding i) (hd : DenseRange i)
    {p : X → Prop} (hp : ∀ᶠ y in residual Y, p (i y)) : ∀ᶠ x in residual X, p x := by
  obtain ⟨S, hSo, hSd, hSc, hS⟩ := mem_residual_iff.1 hp
  have h1 : ∀ᶠ x in residual X, ∀ t ∈ S, x ∈ i '' t :=
    (eventually_countable_ball hSc).2 fun t ht => residual_of_dense_open
      (hi.isOpenMap t (hSo t ht)) (hd.dense_image hi.continuous (hSd t ht))
  have h2 : ∀ᶠ x in residual X, x ∈ range i := residual_of_dense_open hi.isOpen_range hd
  filter_upwards [h1, h2] with x hx hxi
  obtain ⟨y, rfl⟩ := hxi
  refine hS fun t ht => ?_
  obtain ⟨z, hz, hzy⟩ := hx t ht
  exact hi.injective hzy ▸ hz

/-- Restriction to a dense open subspace does not change the order. -/
theorem comp_le_comp {i : Y → X} (hi : IsOpenEmbedding i) (hd : DenseRange i) {u v : L0 X} :
    comp i hi.continuous hi.isOpenMap u ≤ comp i hi.continuous hi.isOpenMap v ↔ u ≤ v := by
  refine ⟨fun h => ?_, fun h => comp_mono _ _ h⟩
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  obtain ⟨g, hg, rfl⟩ := exists_rep v
  rw [comp_mk, comp_mk, mk_le] at h
  exact mk_le.2 (eventually_of_isOpenEmbedding hi hd h)

/-- Every function with the Baire property on a dense open subspace extends to one on the space. -/
theorem comp_surjective {i : Y → X} (hi : IsOpenEmbedding i) (hd : DenseRange i) :
    Function.Surjective (comp i hi.continuous hi.isOpenMap) := by
  intro u
  obtain ⟨g, hg, rfl⟩ := exists_rep u
  have hext : ∀ y, Function.extend i g 0 (i y) = g y := fun y => hi.injective.extend_apply g 0 y
  have hf : BP (Function.extend i g 0) := BP.of_Ioi fun α => by
    obtain ⟨O, hO, hgO⟩ := (hg.preimage (measurableSet_Ioi (a := α))).residualEq_isOpen
    refine (hi.isOpenMap O hO).baireMeasurableSet.congr (Filter.eventuallyEqSet_iff.2 ?_)
    refine eventually_of_isOpenEmbedding hi hd
      ((Filter.eventuallyEqSet_iff.1 hgO).mono fun y hy => ?_)
    rw [hi.injective.mem_set_image, ← hy]
    simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, hext]
  refine ⟨mk _ hf, ?_⟩
  rw [comp_mk]
  exact mk_eq.2 (.of_forall hext)

/-- The space `L0` does not change if the space is replaced by a dense open subspace. -/
noncomputable def restrictEquiv {i : Y → X} (hi : IsOpenEmbedding i) (hd : DenseRange i) :
    L0 X ≃ₗ[ℝ] L0 Y :=
  LinearEquiv.ofBijective (comp i hi.continuous hi.isOpenMap)
    ⟨fun _ _ h => le_antisymm ((comp_le_comp hi hd).1 h.le) ((comp_le_comp hi hd).1 h.ge),
      comp_surjective hi hd⟩

/-! ### The line as a dense open subspace of the circle -/

/-- An embedding of the line into the circle. Its image is the circle without the point `1/2`. -/
noncomputable def lineToCircle (x : ℝ) : Circle1 := ((Real.arctan x / Real.pi : ℝ) : Circle1)

theorem arctan_div_pi_mem (x : ℝ) : Real.arctan x / Real.pi ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  have h1 := Real.neg_pi_div_two_lt_arctan x
  have h2 := Real.arctan_lt_pi_div_two x
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

theorem range_lineToCircle :
    range lineToCircle = ((↑) : ℝ → Circle1) '' Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, arctan_div_pi_mem x, rfl⟩
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    refine ⟨Real.tan (t * Real.pi), ?_⟩
    have hpi := Real.pi_pos
    rw [lineToCircle, Real.arctan_tan (by nlinarith) (by nlinarith),
      mul_div_cancel_right₀ _ hpi.ne']

theorem isOpenEmbedding_lineToCircle : IsOpenEmbedding lineToCircle := by
  have h1 : IsOpenEmbedding Real.arctan :=
    Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl
  have h2 : IsOpenMap fun x : ℝ => x / Real.pi :=
    by
    simp only [div_eq_mul_inv]
    exact (Homeomorph.mulRight₀ Real.pi⁻¹ (inv_ne_zero Real.pi_ne_zero)).isOpenMap
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (AddCircle.continuous_mk' 1).comp (h1.continuous.div_const _)
  · intro x y h
    have h3 := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-(1 / 2))).injOn
      (x₁ := Real.arctan x / Real.pi) (x₂ := Real.arctan y / Real.pi)
      (by have := arctan_div_pi_mem x; simp only [AddCircle.openPartialHomeomorphCoe_source]
          norm_num at this ⊢; exact this)
      (by have := arctan_div_pi_mem y; simp only [AddCircle.openPartialHomeomorphCoe_source]
          norm_num at this ⊢; exact this) h
    exact Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 h3)
  · exact QuotientAddGroup.isOpenMap_coe.comp (h2.comp h1.isOpenMap)

theorem denseRange_lineToCircle : DenseRange lineToCircle := by
  rw [DenseRange, range_lineToCircle, dense_iff_closure_eq, eq_univ_iff_forall]
  intro z
  have h : z ∈ ((↑) : ℝ → Circle1) '' Icc (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
    rw [AddCircle.coe_image_Icc_eq]; exact mem_univ z
  rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num,
    ← closure_Ioo (show (-(1 / 2) : ℝ) ≠ 1 / 2 by norm_num)] at h
  exact image_closure_subset_closure_image (AddCircle.continuous_mk' 1) h

/-! ### Transfer along isomorphisms -/

section Transfer

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

theorem SeqOrderClosed.preimage {C : Set Q} (h : SeqOrderClosed C) (e : P ≃o Q) :
    SeqOrderClosed (e ⁻¹' C) := by
  refine ⟨fun u hu hC a ha => ?_, fun u hu hC a ha => ?_⟩
  · refine h.1 (fun n => e (u n)) (e.monotone.comp hu) hC (e a) ?_
    have := e.isLUB_image'.2 ha
    rwa [← range_comp] at this
  · refine h.2 (fun n => e (u n)) (e.monotone.comp_antitone hu) hC (e a) ?_
    have := e.isGLB_image'.2 ha
    rwa [← range_comp] at this

end Transfer

/-- The properties of the operator that the theorem states: it is linear, positive and
order-continuous, every `g ≥ 0` is the supremum of a nondecreasing sequence in its range, its range
is not the whole space, it is not sequentially order-closed, and the whole space is the only
sequentially order-closed linear subspace that contains it. -/
structure IsCounterexample {P : Type*} [AddCommGroup P] [Module ℝ P] [PartialOrder P]
    (T : P →ₗ[ℝ] P) : Prop where
  nonneg : ∀ u, 0 ≤ u → 0 ≤ T u
  orderContinuous : ∀ A : Set P, DirectedOn (· ≤ ·) A → ∀ s, IsLUB A s → IsLUB (T '' A) (T s)
  exists_monotone_seq : ∀ g, 0 ≤ g →
    ∃ u : ℕ → P, Monotone u ∧ (∀ n, u n ∈ range T) ∧ IsLUB (range u) g
  range_ne_univ : range T ≠ univ
  not_seqOrderClosed : ¬ SeqOrderClosed (range T)
  eq_top : ∀ S : Submodule ℝ P, SeqOrderClosed (S : Set P) → LinearMap.range T ≤ S → S = ⊤

/-- The range of such an operator is not order-closed. -/
theorem IsCounterexample.not_orderClosed {P : Type*} [AddCommGroup P] [Module ℝ P] [PartialOrder P]
    {T : P →ₗ[ℝ] P} (hT : IsCounterexample T) : ¬ OrderClosed (range T) :=
  fun h => hT.not_seqOrderClosed h.seqOrderClosed

/-- The operator `T f = f + f ∘ φ` on the circle has all these properties. -/
theorem isCounterexample_rotSum {α : ℝ} (hα : Irrational α) : IsCounterexample (rotSum α) where
  nonneg _ hu := rotSum_nonneg α hu
  orderContinuous _ hA _ hs := rotSum_orderContinuous α hA hs
  exists_monotone_seq _ hg := exists_monotone_seq hα hg
  range_ne_univ := range_ne_univ hα
  not_seqOrderClosed := not_seqOrderClosed_range hα
  eq_top _ hS hT := eq_top_of_seqOrderClosed hα hS hT

/-- The properties are preserved by linear order isomorphisms. -/
theorem IsCounterexample.conj {P Q : Type*} [AddCommGroup P] [Module ℝ P] [PartialOrder P]
    [AddCommGroup Q] [Module ℝ Q] [PartialOrder Q] {T : P →ₗ[ℝ] P} (hT : IsCounterexample T)
    (E : P ≃ₗ[ℝ] Q) (hE : ∀ u v, E u ≤ E v ↔ u ≤ v) : IsCounterexample (E.conj T) := by
  let e : P ≃o Q := { E.toEquiv with map_rel_iff' := hE _ _ }
  have he : ∀ u, e u = E u := fun _ => rfl
  have hc : ∀ u, E.conj T (e u) = e (T u) := fun u => by simp [he, LinearEquiv.conj_apply]
  have hr : range T = e ⁻¹' range (E.conj T) := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨e u, hc u⟩
    · rintro ⟨w, hw⟩
      obtain ⟨u, rfl⟩ := e.surjective w
      exact ⟨u, e.injective ((hc u).symm.trans hw)⟩
  have h0 : ∀ u, 0 ≤ e u ↔ 0 ≤ u := fun u => by
    have := hE 0 u
    rwa [map_zero] at this
  refine ⟨fun w hw => ?_, fun A hA s hs => ?_, fun g hg => ?_, fun h => ?_, fun h => ?_,
    fun S hS hTS => ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective w
    rw [hc, h0]
    exact hT.nonneg u ((h0 u).1 hw)
  · obtain ⟨s, rfl⟩ := e.surjective s
    obtain ⟨B, rfl⟩ := e.surjective.image_surjective A
    have hB : DirectedOn (· ≤ ·) B := by
      intro x hx y hy
      obtain ⟨_, ⟨z, hz, rfl⟩, h1, h2⟩ := hA _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨z, hz, e.le_iff_le.1 h1, e.le_iff_le.1 h2⟩
    have h := e.isLUB_image'.2 (hT.orderContinuous B hB s (e.isLUB_image'.1 hs))
    rw [hc, image_image]
    simp only [hc]
    rwa [image_image] at h
  · obtain ⟨g, rfl⟩ := e.surjective g
    obtain ⟨u, hu, hur, hlub⟩ := hT.exists_monotone_seq g ((h0 g).1 hg)
    refine ⟨fun n => e (u n), e.monotone.comp hu, fun n => ?_, ?_⟩
    · have := hur n
      rwa [hr] at this
    · have := e.isLUB_image'.2 hlub
      rwa [← range_comp] at this
  · exact hT.range_ne_univ (by rw [hr, h, preimage_univ])
  · exact hT.not_seqOrderClosed (hr ▸ h.preimage e)
  · have h1 := hT.eq_top (S.comap E.toLinearMap) (hS.preimage e) (by
      rintro _ ⟨u, rfl⟩
      exact hTS ⟨e u, hc u⟩)
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨u, rfl⟩ := e.surjective w
    have : u ∈ S.comap E.toLinearMap := h1 ▸ Submodule.mem_top
    exact this

/-! ### The answer to Fremlin's question -/

/-- There is such an operator on the space of real functions on the line with the Baire property,
modulo equality on a comeager set. -/
theorem exists_operator_real : ∃ T : L0 ℝ →ₗ[ℝ] L0 ℝ, IsCounterexample T :=
  ⟨_, (isCounterexample_rotSum irrational_sqrt_two).conj
    (restrictEquiv isOpenEmbedding_lineToCircle denseRange_lineToCircle)
    fun _ _ => comp_le_comp isOpenEmbedding_lineToCircle denseRange_lineToCircle⟩

/-- There is such an operator on `L0(𝔊)` in Fremlin's definition, where `𝔊` is the regular open
algebra of the line. -/
theorem exists_operator_regularOpen :
    ∃ T : FremlinL0 (RO ℝ) →ₗ[ℝ] FremlinL0 (RO ℝ), IsCounterexample T := by
  obtain ⟨T, hT⟩ := exists_operator_real
  exact ⟨_, hT.conj (toFremlinLinear ℝ) fun _ _ => (toFremlin ℝ).le_iff_le⟩

/-- **Fremlin's Problem 375Z has a negative answer.** Let `𝔊` be the regular open algebra of `ℝ`.
It is not true that the range of every positive linear operator `T : L0(𝔊) → L0(𝔊)` is
order-closed. -/
theorem fremlin_375Z :
    ¬ ∀ T : FremlinL0 (RO ℝ) →ₗ[ℝ] FremlinL0 (RO ℝ),
      (∀ u, 0 ≤ u → 0 ≤ T u) → OrderClosed (range T) := by
  intro h
  obtain ⟨T, hT⟩ := exists_operator_regularOpen
  exact hT.not_orderClosed (h T hT.nonneg)

section Order

variable {X : Type*} [TopologicalSpace X] [BaireSpace X]

/-- The order of `L0` of the regular open algebra is compatible with the addition. -/
instance : IsOrderedAddMonoid (FremlinL0 (RO X)) where
  add_le_add_left u v h w := by
    have key : ∀ a b : L0 X, toFremlinLinear X a ≤ toFremlinLinear X b ↔ a ≤ b :=
      fun _ _ => (toFremlin X).le_iff_le
    obtain ⟨u, rfl⟩ := (toFremlinLinear X).surjective u
    obtain ⟨v, rfl⟩ := (toFremlinLinear X).surjective v
    obtain ⟨w, rfl⟩ := (toFremlinLinear X).surjective w
    rw [← map_add, ← map_add, key]
    exact add_le_add_left ((key u v).1 h) w

open Classical in
/-- The zero of `L0` of the regular open algebra: `⟦0 > α⟧` is `1` for `α < 0` and `0` for
`α ≥ 0`. -/
theorem gt_zero (α : ℝ) : (0 : FremlinL0 (RO X)).gt α = if α < 0 then ⊤ else ⊥ := by
  rw [← map_zero (toFremlinLinear X), ← mk_zero, toFremlinLinear_apply, toFremlin_mk, ofFun_gt]
  refine ro_eq ((BP.const 0).preimage measurableSet_Ioi) (.of_forall fun y => ?_)
  split_ifs with h <;> simp [h, RO.toSet_top, RO.toSet_bot]

/-- An operator as in the theorem also preserves the infimum of every downwards-directed set that
has one, so it is order-continuous in the sense of Fremlin, 313Ha. -/
theorem IsCounterexample.isGLB_image {P : Type*} [AddCommGroup P] [Module ℝ P] [PartialOrder P]
    [IsOrderedAddMonoid P] {T : P →ₗ[ℝ] P} (hT : IsCounterexample T) {A : Set P}
    (hA : DirectedOn (· ≥ ·) A) {s : P} (hs : IsGLB A s) : IsGLB (T '' A) (T s) := by
  have h := hT.orderContinuous (-A) (by
    intro x hx y hy
    obtain ⟨z, hz, h1, h2⟩ := hA _ hx _ hy
    exact ⟨-z, by simpa using hz, le_neg_of_le_neg h1, le_neg_of_le_neg h2⟩) (-s)
    (isLUB_neg'.2 (by simpa using hs))
  have h2 : T '' (-A) = -(T '' A) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hx, map_neg T x⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨-x, by simpa using hx, by rw [map_neg, hxy, neg_neg]⟩
  rw [h2, map_neg] at h
  simpa using isLUB_neg'.1 h

end Order

end PositiveOperatorRange
