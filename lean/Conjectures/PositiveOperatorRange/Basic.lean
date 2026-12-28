import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Order.Filter.Germ.OrderedMonoid
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Functions with the Baire property modulo meager sets

Order-closed sets, the ordered vector space `L0 X` of real functions with the Baire property on a
topological space `X`, where functions that agree on a comeager set are identified, and composition
with continuous open maps.
-/

namespace PositiveOperatorRange

open Set Filter Topology

/-! ### Order-closed sets -/

section Order

variable {P : Type*} [PartialOrder P]

/-- A set `C` is order-closed if it contains the supremum of every nonempty upwards-directed subset
of `C` that has a supremum in `P`, and the infimum of every nonempty downwards-directed subset of
`C` that has an infimum in `P` (Fremlin, 313Da). -/
def OrderClosed (C : Set P) : Prop :=
  (∀ A ⊆ C, A.Nonempty → DirectedOn (· ≤ ·) A → ∀ a, IsLUB A a → a ∈ C) ∧
    (∀ A ⊆ C, A.Nonempty → DirectedOn (· ≥ ·) A → ∀ a, IsGLB A a → a ∈ C)

/-- A set `C` is sequentially order-closed if it contains the supremum of every nondecreasing
sequence in `C` that has a supremum in `P`, and the infimum of every nonincreasing sequence in `C`
that has an infimum in `P` (Fremlin, 313Db). -/
def SeqOrderClosed (C : Set P) : Prop :=
  (∀ u : ℕ → P, Monotone u → (∀ n, u n ∈ C) → ∀ a, IsLUB (range u) a → a ∈ C) ∧
    (∀ u : ℕ → P, Antitone u → (∀ n, u n ∈ C) → ∀ a, IsGLB (range u) a → a ∈ C)

/-- An order-closed set is sequentially order-closed. -/
theorem OrderClosed.seqOrderClosed {C : Set P} (h : OrderClosed C) : SeqOrderClosed C := by
  refine ⟨fun u hu hC a ha => h.1 _ (range_subset_iff.2 hC) (range_nonempty u) ?_ a ha,
    fun u hu hC a ha => h.2 _ (range_subset_iff.2 hC) (range_nonempty u) ?_ a ha⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨_, ⟨max m n, rfl⟩, hu (le_max_left _ _), hu (le_max_right _ _)⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨_, ⟨max m n, rfl⟩, hu (le_max_left _ _), hu (le_max_right _ _)⟩

end Order

/-! ### The space `L0 X` -/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A real function has the Baire property if the preimages of Borel sets have it. -/
def BP (f : X → ℝ) : Prop := EventuallyMeasurable (borel X) (residual X) f

theorem BP.preimage {f : X → ℝ} (hf : BP f) {s : Set ℝ} (hs : MeasurableSet s) :
    BaireMeasurableSet (f ⁻¹' s) := hf hs

theorem BP.congr {f g : X → ℝ} (hf : BP f) (h : g =ᶠ[residual X] f) : BP g :=
  EventuallyMeasurable.congr hf h

theorem BP.of_Ioi {f : X → ℝ} (h : ∀ α, BaireMeasurableSet {x | α < f x}) : BP f := by
  let _ : MeasurableSpace X := eventuallyMeasurableSpace (borel X) (residual X)
  exact measurable_of_Ioi h

theorem BP.const (c : ℝ) : BP (fun _ : X => c) := by
  let _ : MeasurableSpace X := eventuallyMeasurableSpace (borel X) (residual X)
  exact measurable_const (a := c)

theorem BP.add {f g : X → ℝ} (hf : BP f) (hg : BP g) : BP (fun x => f x + g x) := by
  let _ : MeasurableSpace X := eventuallyMeasurableSpace (borel X) (residual X)
  exact Measurable.add (f := f) (g := g) hf hg

theorem BP.sub {f g : X → ℝ} (hf : BP f) (hg : BP g) : BP (fun x => f x - g x) := by
  let _ : MeasurableSpace X := eventuallyMeasurableSpace (borel X) (residual X)
  exact Measurable.sub (f := f) (g := g) hf hg

theorem BP.const_mul {f : X → ℝ} (hf : BP f) (c : ℝ) : BP (fun x => c * f x) := by
  let _ : MeasurableSpace X := eventuallyMeasurableSpace (borel X) (residual X)
  exact Measurable.const_mul (f := f) hf c

theorem BP.max {f g : X → ℝ} (hf : BP f) (hg : BP g) : BP (fun x => max (f x) (g x)) := by
  let _ : MeasurableSpace X := eventuallyMeasurableSpace (borel X) (residual X)
  exact Measurable.max (f := f) (g := g) hf hg

theorem BP.iSup {f : ℕ → X → ℝ} (hf : ∀ n, BP (f n)) : BP (fun x => ⨆ n, f n x) := by
  let _ : MeasurableSpace X := eventuallyMeasurableSpace (borel X) (residual X)
  exact Measurable.iSup (f := f) hf

theorem BP.of_continuous {f : X → ℝ} (hf : Continuous f) : BP f := by
  borelize X
  exact hf.measurable.eventuallyMeasurable

theorem BP.comp {f : X → ℝ} (hf : BP f) {i : Y → X} (hc : Continuous i) (ho : IsOpenMap i) :
    BP (fun y => f (i y)) :=
  fun _ hs => BaireMeasurableSet.preimage hc ho (hf hs)

theorem BP.lt {f g : X → ℝ} (hf : BP f) (hg : BP g) : BaireMeasurableSet {x | f x < g x} := by
  let _ : MeasurableSpace X := eventuallyMeasurableSpace (borel X) (residual X)
  exact measurableSet_lt (f := f) (g := g) hf hg

variable (X) in
/-- The space of real functions on `X` with the Baire property, where functions that agree on a
comeager set are identified. It has the linear structure and the order (`f ≤ g` on a comeager set)
of the space of all germs along the filter of comeager sets. -/
def L0 : Submodule ℝ ((residual X).Germ ℝ) where
  carrier := {u | ∃ f : X → ℝ, BP f ∧ (f : (residual X).Germ ℝ) = u}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.add hg, rfl⟩
  zero_mem' := ⟨_, BP.const 0, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨_, hf.const_mul c, rfl⟩

/-- The class of a function with the Baire property. -/
def mk (f : X → ℝ) (hf : BP f) : L0 X := ⟨f, f, hf, rfl⟩

theorem exists_rep (u : L0 X) : ∃ f hf, mk f hf = u := by
  obtain ⟨_, f, hf, rfl⟩ := u
  exact ⟨f, hf, rfl⟩

theorem mk_le {f g : X → ℝ} {hf : BP f} {hg : BP g} :
    mk f hf ≤ mk g hg ↔ ∀ᶠ x in residual X, f x ≤ g x := Germ.coe_le

theorem mk_eq {f g : X → ℝ} {hf : BP f} {hg : BP g} :
    mk f hf = mk g hg ↔ ∀ᶠ x in residual X, f x = g x :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem mk_zero : mk (fun _ : X => 0) (BP.const 0) = 0 := rfl

theorem mk_add {f g : X → ℝ} (hf : BP f) (hg : BP g) :
    mk f hf + mk g hg = mk (fun x => f x + g x) (hf.add hg) := rfl

theorem mk_sub {f g : X → ℝ} (hf : BP f) (hg : BP g) :
    mk f hf - mk g hg = mk (fun x => f x - g x) (hf.sub hg) := rfl

theorem mk_smul {f : X → ℝ} (hf : BP f) (c : ℝ) :
    c • mk f hf = mk (fun x => c * f x) (hf.const_mul c) := rfl

/-- The supremum in `L0 X` of a sequence that is bounded above is represented by the pointwise
supremum. -/
theorem isLUB_mk_iSup {f : ℕ → X → ℝ} (hf : ∀ n, BP (f n))
    (hb : BddAbove (range fun n => mk (f n) (hf n))) :
    IsLUB (range fun n => mk (f n) (hf n)) (mk (fun x => ⨆ n, f n x) (BP.iSup hf)) := by
  obtain ⟨w, hw⟩ := hb
  obtain ⟨w, hw', rfl⟩ := exists_rep w
  have hw := eventually_countable_forall.2 fun n => mk_le.1 (hw ⟨n, rfl⟩)
  constructor
  · rintro _ ⟨n, rfl⟩
    refine mk_le.2 (hw.mono fun x hx => ?_)
    exact le_ciSup (f := fun n => f n x) ⟨w x, by rintro _ ⟨m, rfl⟩; exact hx m⟩ n
  · intro v hv
    obtain ⟨v, hv', rfl⟩ := exists_rep v
    have hv := eventually_countable_forall.2 fun n => mk_le.1 (hv ⟨n, rfl⟩)
    exact mk_le.2 (hv.mono fun x hx => ciSup_le hx)

/-- Every element of `L0 X` is a difference of two nonnegative elements. -/
theorem exists_nonneg_sub (u : L0 X) : ∃ v w : L0 X, 0 ≤ v ∧ 0 ≤ w ∧ u = v - w := by
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  have hf' : BP fun x => 0 - f x := (BP.const 0).sub hf
  refine ⟨mk _ (hf.max (BP.const 0)), mk _ (hf'.max (BP.const 0)), ?_, ?_, ?_⟩
  · exact (mk_le (hf := BP.const 0)).2 (.of_forall fun x => le_max_right _ _)
  · exact (mk_le (hf := BP.const 0)).2 (.of_forall fun x => le_max_right _ _)
  · rw [mk_sub]
    refine mk_eq.2 (.of_forall fun x => ?_)
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Composition with a continuous open map, as a linear map between the `L0` spaces. -/
def comp (i : Y → X) (hc : Continuous i) (ho : IsOpenMap i) : L0 X →ₗ[ℝ] L0 Y where
  toFun u := ⟨u.1.compTendsto i (tendsto_residual_of_isOpenMap hc ho), by
    obtain ⟨_, f, hf, rfl⟩ := u
    exact ⟨_, hf.comp hc ho, rfl⟩⟩
  map_add' u v := by
    obtain ⟨f, hf, rfl⟩ := exists_rep u
    obtain ⟨g, hg, rfl⟩ := exists_rep v
    rfl
  map_smul' c u := by
    obtain ⟨f, hf, rfl⟩ := exists_rep u
    rfl

theorem comp_mk {i : Y → X} (hc : Continuous i) (ho : IsOpenMap i) {f : X → ℝ} (hf : BP f) :
    comp i hc ho (mk f hf) = mk (fun y => f (i y)) (hf.comp hc ho) := rfl

theorem comp_mono {i : Y → X} (hc : Continuous i) (ho : IsOpenMap i) : Monotone (comp i hc ho) := by
  intro u v h
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  obtain ⟨g, hg, rfl⟩ := exists_rep v
  exact (mk_le (hf := hf.comp hc ho) (hg := hg.comp hc ho)).2
    (tendsto_residual_of_isOpenMap hc ho (mk_le.1 h))

/-! ### Baire category -/

/-- A set with the Baire property that is not comeager in any nonempty open set is meager. -/
theorem eventually_notMem {A : Set X} (hA : BaireMeasurableSet A)
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ ∀ᶠ y in residual X, y ∈ U → y ∈ A) :
    ∀ᶠ y in residual X, y ∉ A := by
  obtain ⟨O, hO, hAO⟩ := hA.residualEq_isOpen
  rw [Filter.eventuallyEqSet_iff] at hAO
  rcases O.eq_empty_or_nonempty with rfl | hne
  · exact hAO.mono fun y hy hyA => (hy.1 hyA).elim
  · exact (h O hO hne (hAO.mono fun y hy => hy.2)).elim

variable [BaireSpace X]

/-- A property that holds on a comeager set holds somewhere in every nonempty open set. -/
theorem exists_mem_of_eventually {p : X → Prop} (hp : ∀ᶠ y in residual X, p y) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ y ∈ U, p y :=
  (dense_of_mem_residual hp).inter_open_nonempty U hU hne

/-- If countably many sets with the Baire property cover a comeager part of a nonempty open set
`W`, then one of them is comeager in some nonempty open subset of `W`. -/
theorem exists_open_of_cover {ι : Type*} [Countable ι] {A : ι → Set X}
    (hA : ∀ i, BaireMeasurableSet (A i)) {W : Set X} (hW : IsOpen W) (hne : W.Nonempty)
    (hc : ∀ᶠ y in residual X, y ∈ W → ∃ i, y ∈ A i) :
    ∃ i, ∃ U ⊆ W, IsOpen U ∧ U.Nonempty ∧ ∀ᶠ y in residual X, y ∈ U → y ∈ A i := by
  by_contra hcon
  have key : ∀ i, ∀ᶠ y in residual X, y ∉ A i ∩ W := fun i =>
    eventually_notMem ((hA i).inter hW.baireMeasurableSet) fun U hU hUne hUA => by
      obtain ⟨y, hyU, hy⟩ := exists_mem_of_eventually hUA hU hUne
      exact hcon ⟨i, U ∩ W, inter_subset_right, hU.inter hW, ⟨y, hyU, (hy hyU).2⟩,
        hUA.mono fun z hz hzU => (hz hzU.1).1⟩
  obtain ⟨y, hyW, hy, hy'⟩ :=
    exists_mem_of_eventually (hc.and (eventually_countable_forall.2 key)) hW hne
  obtain ⟨i, hi⟩ := hy hyW
  exact hy' i ⟨hi, hyW⟩

end PositiveOperatorRange
