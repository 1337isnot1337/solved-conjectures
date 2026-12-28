import Conjectures.OrderedGroupSuitableSets.Topology
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sequences

/-!
# Closedness, a failing lemma, and groups with an `ω^ω`-base

This file has the auxiliary results behind Section 4 of the written proof: `G` is closed in the
linear product, a lemma on enumerated generators fails for `G`, the bounding number `𝔟` is regular
and uncountable, and a base indexed by the points of `𝔟` gives an `ω^ω`-base.
-/

universe u v

open Cardinal Order Set Filter Topology

namespace OrderedGroupSuitableSets

section Closed

variable {I : Type u} [LinearOrder I]

theorem mem_closure_linearProduct [Nonempty I] {s : Set (I → ℤ)} {f : I → ℤ} :
    f ∈ @_root_.closure _ (linearProductTopology fun _ : I => ℤ) s ↔
      ∀ β, ∃ g ∈ s, ∀ α < β, g α = f α := by
  let := linearProductTopology fun _ : I => ℤ
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_linearProduct (fun _ : I => ℤ) f)]
  simp

/-- If `f` is in the closure of `G`, then every truncation of `f` is in `G`. -/
theorem trunc_mem_of_mem_closure [Nonempty I] {a : I → ℕ → I} (ha : IsLadderSystem a) {f : I → ℤ}
    (hf : f ∈ @_root_.closure _ (linearProductTopology fun _ : I => ℤ) (ladderGroup a : Set _))
    (β : I) : trunc β f ∈ ladderGroup a := by
  obtain ⟨g, hg, h⟩ := mem_closure_linearProduct.1 hf β
  have : trunc β f = trunc β g := by
    ext α
    rcases lt_or_ge α β with hα | hα
    · rw [trunc_of_lt _ hα, trunc_of_lt _ hα, h α hα]
    · rw [trunc_of_ge _ hα, trunc_of_ge _ hα]
  rw [this]
  exact trunc_mem ha β hg

/-- `G` is closed in the group of functions with countable support. -/
theorem mem_of_mem_closure_of_countable [WellFoundedLT I] (hI : ℵ₀ < cof I) {a : I → ℕ → I}
    (ha : IsLadderSystem a) {f : I → ℤ}
    (hf : f ∈ @_root_.closure _ (linearProductTopology fun _ : I => ℤ) (ladderGroup a : Set _))
    (hc : (Function.support f).Countable) : f ∈ ladderGroup a := by
  have := noMaxOrder_of_cof hI
  have : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI).ne'
  obtain ⟨b, hb⟩ := bddAbove_of_card_lt (hc.le_aleph0.trans_lt hI)
  obtain ⟨β, hβ⟩ := exists_gt b
  have h := trunc_mem_of_mem_closure ha hf β
  rwa [trunc_eq_self] at h
  intro α hα
  by_contra hne
  exact (hb hne).not_gt (hβ.trans_le hα)

/-- For regular cardinals above `ω₁` the group `G` is closed in the whole linear product. -/
theorem isClosed_ladderGroup [WellFoundedLT I] (hI : ℵ₁ < cof I) {a : I → ℕ → I}
    (ha : IsLadderSystem a) :
    @IsClosed _ (linearProductTopology fun _ : I => ℤ) (ladderGroup a : Set (I → ℤ)) := by
  let := linearProductTopology fun _ : I => ℤ
  have hI0 : ℵ₀ < cof I := aleph0_lt_aleph_one.trans hI
  have := noMaxOrder_of_cof hI0
  have : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI0).ne'
  refine isClosed_of_closure_subset fun f hf => mem_of_mem_closure_of_countable hI0 ha hf ?_
  by_contra hunc
  rw [← le_aleph0_iff_set_countable, not_le, ← succ_le_iff, succ_aleph0] at hunc
  obtain ⟨t, ht, hts⟩ := (le_mk_iff_exists_subset (s := Function.support f)).1 hunc
  obtain ⟨b, hb⟩ := bddAbove_of_card_lt (hts.trans_lt hI)
  obtain ⟨β, hβ⟩ := exists_gt b
  have h : t.Countable := (countable_support (trunc_mem_of_mem_closure ha hf β)).mono fun α hα => by
    rw [Function.mem_support, trunc_of_lt _ ((hb hα).trans_lt hβ)]
    exact ht hα
  rw [← le_aleph0_iff_set_countable, hts] at h
  exact h.not_gt aleph0_lt_aleph_one

end Closed

section Enumeration

variable {I : Type u} [LinearOrder I]

/-- Let `γ` have cofinality `ω` and be a limit of points `α` such that all `d β` with `β < α` have
support in `α`. Then the `d β` with `β < γ` do not generate the ladder function at `γ`, not even
topologically. -/
theorem ladderFn_notMem_closure {a : I → ℕ → I} (ha : IsLadderSystem a) {d : I → I → ℤ} {γ : I}
    (hγ : cof (Iio γ) = ℵ₀)
    (hlim : IsLimitOf {α | ∀ β < α, Function.support (d β) ⊆ Iio α} γ) :
    ladderFn a γ ∉ @_root_.closure _ (linearProductTopology fun _ : I => ℤ)
      (AddSubgroup.closure (d '' Iio γ) : Set (I → ℤ)) := by
  have : Nonempty I := ⟨γ⟩
  intro hmem
  obtain ⟨g, hg, h⟩ := mem_closure_linearProduct.1 hmem γ
  have h0 : FollowsAt a γ g 0 := by
    clear h
    induction hg using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨β, hβ, rfl⟩ := hx
      obtain ⟨ξ, hξ, hβξ, hξγ⟩ := hlim β hβ
      refine ⟨ξ, hξγ, fun α hα _ => ?_⟩
      by_contra hne
      rw [zero_mul] at hne
      exact (mem_Iio.1 (hξ β hβξ hne)).not_ge hα
    | zero => exact followsAt_zero ha hγ
    | add y z _ _ hy hz => exact hy.add hz
    | neg y _ hy => exact hy.neg
  have h1 : FollowsAt a γ g 1 :=
    ⟨a γ 0, lt_of_ladder (ha γ hγ).1 (ha γ hγ).2 0, fun α _ hα => by rw [h α hα, one_mul]⟩
  exact one_ne_zero (h1.unique ha hγ h0)

/-- For no enumeration `d` of generators of `G` is there a club `B` such that for all `α ∈ B`
(a) the `d β` with `β < α` have support in `α` and (b) they generate, at least topologically, all
restrictions to `α` of elements of `G`. -/
theorem no_club_of_generation [WellFoundedLT I] (hI : ℵ₀ < cof I) {a : I → ℕ → I}
    (ha : IsLadderSystem a) (d : I → I → ℤ) {B : Set I} (hB : IsClub B) :
    ¬ ∀ α ∈ B, (∀ β < α, Function.support (d β) ⊆ Iio α) ∧
      ∀ h ∈ ladderGroup a, trunc α h ∈ @_root_.closure _ (linearProductTopology fun _ : I => ℤ)
        (AddSubgroup.closure (d '' Iio α) : Set (I → ℤ)) := by
  intro hcon
  have hne : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI).ne'
  obtain ⟨c, γ, hc, hγl, hcB, -⟩ := exists_ladder_subset hI hB.isCofinal hne.some
  have hγ := cof_Iio_of_ladder hc hγl
  have hγB : γ ∈ B := hB.isLUB_mem (by rintro _ ⟨n, rfl⟩; exact hcB n) (range_nonempty c) hγl
  have h := (hcon γ hγB).2 _ (ladderFn_mem hγ)
  rw [trunc_eq_self fun α hα => ladderFn_of_ge ha hγ hα] at h
  refine ladderFn_notMem_closure ha hγ (fun β hβ => ?_) h
  obtain ⟨n, hn⟩ := exists_ladder_gt hγl hβ
  exact ⟨c n, (hcon _ (hcB n)).1, hn, lt_of_ladder hc hγl n⟩

/-- `G` has an enumeration by `I`. -/
theorem exists_enumeration (hI : ℵ₀ ≤ #I) (a : I → ℕ → I) :
    ∃ d : I → I → ℤ, range d = ladderGroup a := by
  obtain ⟨e⟩ := Cardinal.eq.1 (card_ladderGroup (a := a) hI)
  exact ⟨fun α => e.symm α, by
    ext g
    exact ⟨by rintro ⟨α, rfl⟩; exact (e.symm α).2, fun hg => ⟨e ⟨g, hg⟩, by simp⟩⟩⟩

end Enumeration

section Sequences

variable {I : Type u} [LinearOrder I]

/-- With a base `U_β` indexed by a type of uncountable cofinality, convergent sequences are
eventually constant. -/
theorem eventually_eq_of_tendsto (hI : ℵ₀ < cof I) {H : Type v} [TopologicalSpace H]
    {φ : H → I → ℤ} (hinj : Function.Injective φ) (hb : HasLinearBasis φ) {u : ℕ → H} {x : H}
    (h : Tendsto u atTop (𝓝 x)) : ∀ᶠ n in atTop, u n = x := by
  have := noMaxOrder_of_cof hI
  have hne : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI).ne'
  have hex : ∀ n, ∃ α, u n ≠ x → φ (u n) α ≠ φ x α := fun n => by
    by_cases hn : u n = x
    · exact ⟨hne.some, fun h => (h hn).elim⟩
    · obtain ⟨α, hα⟩ := Function.ne_iff.1 (hinj.ne hn)
      exact ⟨α, fun _ => hα⟩
  choose c hc using hex
  obtain ⟨b, hb'⟩ := bddAbove_range_nat hI c
  obtain ⟨β, hβ⟩ := exists_gt b
  filter_upwards [h ((hb x).mem_of_mem (i := β) trivial)] with n hn
  by_contra hne
  exact hc n hne (hn _ ((hb' ⟨n, rfl⟩).trans_lt hβ))

/-- Such a topology is not metrizable if all functions `pointFn α` are present. -/
theorem not_metrizableSpace (hI : ℵ₀ < cof I) {H : Type v} [TopologicalSpace H] [AddCommGroup H]
    (φ : H →+ (I → ℤ)) (hinj : Function.Injective φ) (hb : HasLinearBasis φ)
    (he : ∀ α, ∃ h, φ h = pointFn α) : ¬ TopologicalSpace.MetrizableSpace H := by
  intro hmet
  have hne : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI).ne'
  -- `0` is not isolated, but is the limit of no sequence of other points
  have h0 : (0 : H) ∈ _root_.closure {(0 : H)}ᶜ := by
    rw [mem_closure_iff_nhds_basis (hb 0)]
    intro β _
    obtain ⟨h, hh⟩ := he β
    refine ⟨h, fun h0 => ?_, fun α hα => ?_⟩
    · have := congrFun hh β
      rw [show h = 0 from h0, map_zero, pointFn_self] at this
      exact zero_ne_one this
    · rw [hh, map_zero, pointFn_of_ne hα.ne]; rfl
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 h0
  obtain ⟨n, hn⟩ := (eventually_eq_of_tendsto hI hinj hb hlim).exists
  exact hu n hn

end Sequences

/-! ### The bounding number -/

/-- A family of functions is bounded if some function eventually dominates each member. -/
def EventuallyBounded (B : Set (ℕ → ℕ)) : Prop :=
  ∃ f : ℕ → ℕ, ∀ g ∈ B, ∀ᶠ n in atTop, g n ≤ f n

/-- The bounding number `𝔟`: the least cardinality of an unbounded family of functions. -/
noncomputable def boundingNumber : Cardinal.{0} :=
  sInf {c | ∃ B : Set (ℕ → ℕ), #B = c ∧ ¬ EventuallyBounded B}

theorem exists_unbounded : ∃ B : Set (ℕ → ℕ), #B = boundingNumber ∧ ¬ EventuallyBounded B := by
  refine csInf_mem (s := {c | ∃ B : Set (ℕ → ℕ), #B = c ∧ ¬ EventuallyBounded B})
    ⟨_, univ, rfl, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := (hf (fun n => f n + 1) (mem_univ _)).exists
  omega

theorem eventuallyBounded_of_lt {B : Set (ℕ → ℕ)} (h : #B < boundingNumber) :
    EventuallyBounded B := by
  by_contra hB
  exact h.not_ge (csInf_le' ⟨B, rfl, hB⟩)

theorem eventuallyBounded_of_countable {B : Set (ℕ → ℕ)} (h : B.Countable) :
    EventuallyBounded B := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun g hg => hg.elim⟩
  obtain ⟨b, rfl⟩ := h.exists_eq_range hne
  refine ⟨fun n => (Finset.range (n + 1)).sup fun i => b i n, ?_⟩
  rintro _ ⟨i, rfl⟩
  filter_upwards [eventually_ge_atTop i] with n hn
  exact Finset.le_sup (f := fun i => b i n) (Finset.mem_range.2 (by omega))

theorem aleph0_lt_boundingNumber : ℵ₀ < boundingNumber := by
  obtain ⟨B, hB, hu⟩ := exists_unbounded
  rw [← hB]
  by_contra h
  exact hu (eventuallyBounded_of_countable (le_aleph0_iff_set_countable.1 (not_lt.1 h)))

/-- An unbounded family indexed by the ordinals below `𝔟`. -/
theorem exists_unbounded_family : ∃ b : boundingNumber.ord.ToType → ℕ → ℕ,
    ¬ EventuallyBounded (range b) := by
  obtain ⟨B, hB, hu⟩ := exists_unbounded
  have : #boundingNumber.ord.ToType = #B := by rw [mk_toType, card_ord, hB]
  obtain ⟨e⟩ := Cardinal.eq.1 this
  refine ⟨fun i => e i, ?_⟩
  rwa [show range (fun i => (e i : ℕ → ℕ)) = B by
    ext g; exact ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hg => ⟨e.symm ⟨g, hg⟩, by simp⟩⟩]

theorem card_Iic_lt_boundingNumber (i : boundingNumber.ord.ToType) :
    #(Iic i) < boundingNumber := by
  have := noMaxOrder aleph0_lt_boundingNumber.le
  obtain ⟨j, hj⟩ := exists_gt i
  refine (mk_le_mk_of_subset (Iic_subset_Iio.2 hj)).trans_lt ?_
  exact card_Iio_lt_of_type (Ordinal.type_toType _).le j

/-- `𝔟` is a regular cardinal. -/
theorem isRegular_boundingNumber : boundingNumber.IsRegular := by
  refine ⟨aleph0_lt_boundingNumber.le, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb⟩ := exists_unbounded_family
  obtain ⟨s, hs, hs'⟩ := exists_cof_eq boundingNumber.ord.ToType
  rw [Ordinal.cof_toType] at hs'
  have h1 : ∀ i, EventuallyBounded (b '' Iic i) := fun i =>
    eventuallyBounded_of_lt (mk_image_le.trans_lt (card_Iic_lt_boundingNumber i))
  choose f hf using h1
  obtain ⟨g, hg⟩ := eventuallyBounded_of_lt ((mk_image_le (f := f) (s := s)).trans_lt (hs' ▸ hlt))
  refine hb ⟨g, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj, hij⟩ := hs i
  filter_upwards [hf j _ ⟨i, hij, rfl⟩, hg _ ⟨j, hj, rfl⟩] with n h1 h2
  exact h1.trans h2

/-- There is a monotone map with cofinal range from `ω^ω` with the pointwise order to `𝔟`. -/
theorem exists_monotone_cofinal : ∃ β : (ℕ → ℕ) → boundingNumber.ord.ToType,
    Monotone β ∧ ∀ i, ∃ f, i < β f := by
  obtain ⟨b, hb⟩ := exists_unbounded_family
  have h : ∀ f : ℕ → ℕ, ∃ i, (¬ ∀ᶠ n in atTop, b i n ≤ f n) ∧
      ∀ j, (¬ ∀ᶠ n in atTop, b j n ≤ f n) → i ≤ j := by
    intro f
    have hne : {i | ¬ ∀ᶠ n in atTop, b i n ≤ f n}.Nonempty := by
      by_contra hcon
      refine hb ⟨f, ?_⟩
      rintro _ ⟨i, rfl⟩
      by_contra hi
      exact hcon ⟨i, hi⟩
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min _ hne
    exact ⟨i, hi, fun j hj => not_lt.1 (hmin j hj)⟩
  choose β hβ hmin using h
  refine ⟨β, fun f g hfg => hmin f _ fun hcon => hβ g ?_, fun i => ?_⟩
  · filter_upwards [hcon] with n hn
    exact hn.trans (hfg n)
  · obtain ⟨f, hf⟩ := eventuallyBounded_of_lt
      ((mk_image_le (f := b)).trans_lt (card_Iic_lt_boundingNumber i))
    refine ⟨f, ?_⟩
    by_contra hle
    exact hβ f (hf _ ⟨β f, not_lt.1 hle, rfl⟩)

/-- A topological additive group has an `ω^ω`-base if there is a base `U f`, `f ∈ ω^ω`, of
neighborhoods of `0` with `U g ⊆ U f` whenever `f ≤ g` pointwise. -/
def HasOmegaOmegaBase (G : Type v) [AddGroup G] [TopologicalSpace G] : Prop :=
  ∃ U : (ℕ → ℕ) → Set G, (𝓝 (0 : G)).HasBasis (fun _ => True) U ∧ ∀ f g, f ≤ g → U g ⊆ U f

theorem hasOmegaOmegaBase_of_hasLinearBasis {H : Type v} [AddGroup H] [TopologicalSpace H]
    {φ : H → boundingNumber.ord.ToType → ℤ} (hb : HasLinearBasis φ) : HasOmegaOmegaBase H := by
  obtain ⟨β, hmono, hcof⟩ := exists_monotone_cofinal
  refine ⟨fun f => {h | ∀ α < β f, φ h α = φ 0 α}, ?_, fun f g hfg h hh α hα =>
    hh α (hα.trans_le (hmono hfg))⟩
  refine (hb 0).to_hasBasis (fun i _ => ?_) fun f _ => ⟨β f, trivial, subset_rfl⟩
  obtain ⟨f, hf⟩ := hcof i
  exact ⟨f, trivial, fun h hh α hα => hh α (hα.trans hf)⟩

end OrderedGroupSuitableSets
