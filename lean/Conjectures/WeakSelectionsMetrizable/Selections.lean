import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Constructions
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Set.Card

/-!
# Weak selections and weakly orderable spaces

Families of subsets of a space carry the subspace topology of the Vietoris topology
`TopologicalSpace.vietoris` of Mathlib.
-/

open Set Topology

namespace WeakSelectionsMetrizable

universe u v

/-- `σ` is a continuous selection for the family `F` of subsets of `X`: `σ S ∈ S` for all
`S ∈ F`, and `σ` is continuous for the Vietoris topology on `F`. -/
def IsContSelection {X : Type u} [TopologicalSpace X] (F : Set (Set X)) (σ : F → X) : Prop :=
  (∀ S : F, σ S ∈ S.1) ∧
    @Continuous F X (.induced Subtype.val (TopologicalSpace.vietoris X)) _ σ

/-- The sets with one or two points. -/
def TwoSets (X : Type u) : Set (Set X) := {S | 1 ≤ S.encard ∧ S.encard ≤ 2}

/-- A continuous weak selection for `X`. -/
def IsContWeakSelection {X : Type u} [TopologicalSpace X] (σ : TwoSets X → X) : Prop :=
  IsContSelection (TwoSets X) σ

/-- `X` is weakly orderable: there is a linear order on `X` whose order topology is contained in
the topology of `X`. (In Mathlib `t ≤ s` means that the topology `t` contains `s`.) -/
def WeaklyOrderable (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ o : LinearOrder X, t ≤ @Preorder.topology X o.toPreorder

/-- A strict linear order that is an open subset of `X × X`. -/
structure OpenOrder (X : Type u) [TopologicalSpace X] where
  /-- the strict order -/
  r : X → X → Prop
  irrefl : ∀ x, ¬ r x x
  trans : ∀ x y z, r x y → r y z → r x z
  total : ∀ x y, x ≠ y → r x y ∨ r y x
  isOpen : IsOpen {p : X × X | r p.1 p.2}

namespace OpenOrder
variable {X : Type u} [TopologicalSpace X]

theorem isOpen_lt (o : OpenOrder X) (q : X) : IsOpen {x | o.r x q} :=
  o.isOpen.preimage (continuous_id.prodMk continuous_const)

theorem isOpen_gt (o : OpenOrder X) (q : X) : IsOpen {x | o.r q x} :=
  o.isOpen.preimage (continuous_const.prodMk continuous_id)

theorem asymm (o : OpenOrder X) {x y : X} (h : o.r x y) (h' : o.r y x) : False :=
  o.irrefl x (o.trans _ _ _ h h')

theorem weaklyOrderable (o : OpenOrder X) : WeaklyOrderable X := by
  classical
  let l : LinearOrder X :=
    { le := fun x y => x = y ∨ o.r x y
      lt := o.r
      le_refl := fun x => Or.inl rfl
      le_trans := by
        rintro x y z (rfl | h) (rfl | h')
        exacts [Or.inl rfl, Or.inr h', Or.inr h, Or.inr (o.trans _ _ _ h h')]
      le_antisymm := by
        rintro x y (rfl | h) (h' | h')
        exacts [rfl, rfl, h'.symm, (o.asymm h h').elim]
      lt_iff_le_not_ge := by
        intro x y
        constructor
        · refine fun h => ⟨Or.inr h, ?_⟩
          rintro (rfl | h')
          exacts [o.irrefl _ h, o.asymm h h']
        · rintro ⟨rfl | h, h'⟩
          exacts [(h' (Or.inl rfl)).elim, h]
      le_total := by
        intro x y
        by_cases h : x = y
        · exact Or.inl (Or.inl h)
        · exact (o.total x y h).imp Or.inr Or.inr
      toDecidableLE := Classical.decRel _ }
  refine ⟨l, le_generateFrom ?_⟩
  rintro _ ⟨a, rfl | rfl⟩
  exacts [o.isOpen_gt a, o.isOpen_lt a]

/-- The order of a weakly orderable space is open in the square. -/
theorem _root_.WeakSelectionsMetrizable.WeaklyOrderable.nonempty_openOrder
    (h : WeaklyOrderable X) : Nonempty (OpenOrder X) := by
  obtain ⟨l, hl⟩ := h
  have hIio : ∀ a : X, IsOpen {x | x < a} := fun a =>
    hl _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inr rfl⟩)
  have hIoi : ∀ a : X, IsOpen {x | a < x} := fun a =>
    hl _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inl rfl⟩)
  refine ⟨⟨(· < ·), lt_irrefl, fun _ _ _ => lt_trans, fun _ _ => lt_or_gt_of_ne, ?_⟩⟩
  rw [isOpen_prod_iff]
  intro x y hxy
  have hxy : x < y := hxy
  by_cases h : ∃ z, x < z ∧ z < y
  · obtain ⟨z, h1, h2⟩ := h
    refine ⟨_, _, hIio z, hIoi z, h1, h2, fun p hp => ?_⟩
    exact lt_trans (mem_ofPred.1 hp.1) (mem_ofPred.1 hp.2)
  · refine ⟨_, _, hIio y, hIoi x, hxy, hxy, fun p hp => ?_⟩
    have h1 : p.1 < y := hp.1
    have h2 : x < p.2 := hp.2
    have h3 : ¬ x < p.1 := fun h' => h ⟨_, h', h1⟩
    exact lt_of_le_of_lt (not_lt.1 h3) h2

/-- The reversed order. -/
def flip (o : OpenOrder X) : OpenOrder X where
  r x y := o.r y x
  irrefl := o.irrefl
  trans _ _ _ h h' := o.trans _ _ _ h' h
  total _ _ h := (o.total _ _ h).symm
  isOpen := o.isOpen.preimage continuous_swap

/-- The order induced by a continuous injective map. -/
def comap (o : OpenOrder X) {Y : Type v} [TopologicalSpace Y] {g : Y → X} (hg : Continuous g)
    (hi : Function.Injective g) : OpenOrder Y where
  r x y := o.r (g x) (g y)
  irrefl _ := o.irrefl _
  trans _ _ _ h h' := o.trans _ _ _ h h'
  total _ _ h := o.total _ _ (hi.ne h)
  isOpen := o.isOpen.preimage ((hg.comp continuous_fst).prodMk (hg.comp continuous_snd))

/-- The order in which every point of the clopen set `C` precedes every point of its complement,
and which agrees with `o` on `C` and on the complement. -/
def split (o : OpenOrder X) {C : Set X} (hC : IsClopen C) : OpenOrder X where
  r x y := (x ∈ C ∧ y ∉ C) ∨ ((x ∈ C ↔ y ∈ C) ∧ o.r x y)
  irrefl x := by
    rintro (h | h)
    exacts [h.2 h.1, o.irrefl x h.2]
  trans x y z := by
    rintro (h | h) (h' | h')
    · exact absurd h'.1 h.2
    · exact Or.inl ⟨h.1, fun hz => h.2 (h'.1.2 hz)⟩
    · exact Or.inl ⟨h.1.2 h'.1, h'.2⟩
    · exact Or.inr ⟨h.1.trans h'.1, o.trans _ _ _ h.2 h'.2⟩
  total x y h := by
    have := o.total x y h
    tauto
  isOpen := by
    have e : {p : X × X | (p.1 ∈ C ∧ p.2 ∉ C) ∨ ((p.1 ∈ C ↔ p.2 ∈ C) ∧ o.r p.1 p.2)} =
        C ×ˢ Cᶜ ∪ ((C ×ˢ C ∪ Cᶜ ×ˢ Cᶜ) ∩ {p | o.r p.1 p.2}) := by
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_inter_iff]
      tauto
    rw [e]
    have h1 := hC.isOpen
    have h2 := hC.compl.isOpen
    exact (h1.prod h2).union (((h1.prod h1).union (h2.prod h2)).inter o.isOpen)

/-- The lexicographic order on `D^ℕ` for a discrete space `D`. -/
theorem nonempty_lex (D : Type u) [TopologicalSpace D] [DiscreteTopology D] :
    Nonempty (OpenOrder (ℕ → D)) := by
  classical
  let : LinearOrder D := linearOrderOfSTO WellOrderingRel
  refine ⟨⟨fun y z => ∃ m, (∀ i < m, y i = z i) ∧ y m < z m, ?_, ?_, ?_, ?_⟩⟩
  · rintro y ⟨m, -, h⟩
    exact lt_irrefl _ h
  · rintro x y z ⟨m, h1, h2⟩ ⟨n, h3, h4⟩
    rcases lt_trichotomy m n with h | rfl | h
    · exact ⟨m, fun i hi => (h1 i hi).trans (h3 i (hi.trans h)), by rwa [← h3 m h]⟩
    · exact ⟨m, fun i hi => (h1 i hi).trans (h3 i hi), h2.trans h4⟩
    · exact ⟨n, fun i hi => (h1 i (hi.trans h)).trans (h3 i hi), by rwa [h1 n h]⟩
  · intro y z hyz
    have hex : ∃ m, y m ≠ z m := Function.ne_iff.1 hyz
    have h1 : ∀ i < Nat.find hex, y i = z i := fun i hi => not_not.1 (Nat.find_min hex hi)
    rcases lt_or_gt_of_ne (Nat.find_spec hex) with h | h
    · exact Or.inl ⟨_, h1, h⟩
    · exact Or.inr ⟨_, fun i hi => (h1 i hi).symm, h⟩
  · have e : {p : (ℕ → D) × (ℕ → D) | ∃ m, (∀ i < m, p.1 i = p.2 i) ∧ p.1 m < p.2 m} =
        ⋃ m, (⋂ i ∈ Finset.range m, {p : (ℕ → D) × (ℕ → D) | p.1 i = p.2 i}) ∩
          {p | p.1 m < p.2 m} := by
      ext p; simp
    rw [e]
    have hc : ∀ i, Continuous fun p : (ℕ → D) × (ℕ → D) => (p.1 i, p.2 i) := fun i =>
      ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
    exact isOpen_iUnion fun m => (isOpen_biInter_finset fun i _ =>
      (isOpen_discrete {q : D × D | q.1 = q.2}).preimage (hc i)).inter
      ((isOpen_discrete {q : D × D | q.1 < q.2}).preimage (hc m))

/-- Nonempty compact sets have a least element. -/
theorem exists_least (o : OpenOrder X) {S : Set X} (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ s ∈ S, s = m ∨ o.r m s := by
  by_contra hn
  push Not at hn
  have h1 : ∀ m ∈ S, ∃ s ∈ S, o.r s m := fun m hm => by
    obtain ⟨s, hs, h1, h2⟩ := hn m hm
    exact ⟨s, hs, (o.total s m h1).resolve_right h2⟩
  -- a finite subcover by the rays above points of `S`
  choose! g hgS hg using h1
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun s : S => {x | o.r s.1 x})
    (fun s => o.isOpen_gt s.1) (fun m hm => mem_iUnion.2 ⟨⟨g m, hgS m hm⟩, hg m hm⟩)
  have hfin : ∀ T : Finset S, T.Nonempty → ∃ m ∈ T, ∀ s ∈ T, ¬ o.r s.1 m.1 := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨a, by simp, by simpa using o.irrefl a.1⟩
    | cons a T ha hT ih =>
      obtain ⟨m, hm, hmin⟩ := ih
      by_cases h : o.r a.1 m.1
      · refine ⟨a, by simp, fun s hs => ?_⟩
        rcases Finset.mem_cons.1 hs with rfl | hs
        · exact o.irrefl _
        · exact fun h' => hmin s hs (o.trans _ _ _ h' h)
      · refine ⟨m, by simp [hm], fun s hs => ?_⟩
        rcases Finset.mem_cons.1 hs with rfl | hs
        exacts [h, hmin s hs]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s0, hs0, -⟩ := mem_iUnion₂.1 (hT hx)
  obtain ⟨m, hm, hmin⟩ := hfin T ⟨s0, hs0⟩
  obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 (hT m.2)
  exact hmin s hs h

/-- The minimum is a continuous selection on every family of nonempty compact sets. -/
theorem exists_selection (o : OpenOrder X) (F : Set (Set X))
    (hF : ∀ S ∈ F, IsCompact S ∧ S.Nonempty) :
    ∃ σ : F → X, IsContSelection F σ ∧ ∀ S : F, ∀ s ∈ S.1, s = σ S ∨ o.r (σ S) s := by
  have h1 : ∀ S : F, ∃ m ∈ S.1, ∀ s ∈ S.1, s = m ∨ o.r m s := fun S =>
    o.exists_least (hF S S.2).1 (hF S S.2).2
  choose σ hσ hmin using h1
  refine ⟨σ, ⟨hσ, ?_⟩, hmin⟩
  let := TopologicalSpace.vietoris X
  change Continuous σ
  refine continuous_def.2 fun O hO => isOpen_iff_mem_nhds.2 fun S hSO => ?_
  have hK : IsCompact (S.1 \ O) := (hF S S.2).1.diff hO
  -- disjoint neighbourhoods of the minimum and of the points outside `O`
  have hpt : ∀ s : X, ∃ P Q : Set X, IsOpen P ∧ IsOpen Q ∧ σ S ∈ P ∧ (s ∈ S.1 \ O → s ∈ Q) ∧
      ∀ p ∈ P, ∀ q ∈ Q, o.r p q := by
    intro s
    by_cases hs : s ∈ S.1 \ O
    · have hr : o.r (σ S) s := (hmin S s hs.1).resolve_left fun h => hs.2 (h ▸ hSO)
      obtain ⟨P, Q, h1, h2, h3, h4, h5⟩ := isOpen_prod_iff.1 o.isOpen _ _ hr
      exact ⟨P, Q, h1, h2, h3, fun _ => h4, fun p hp q hq => h5 (mk_mem_prod hp hq)⟩
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, mem_univ _, fun h => absurd h hs, by simp⟩
  choose P Q hP hQ hσP hsQ hPQ using hpt
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover Q hQ fun s hs => mem_iUnion.2 ⟨s, hsQ s hs⟩
  let V : Set X := O ∪ ⋃ s ∈ T, Q s
  let O' : Set X := O ∩ ⋂ s ∈ T, P s
  have hV : IsOpen V := hO.union (isOpen_biUnion fun s _ => hQ s)
  have hO' : IsOpen O' := hO.inter (isOpen_biInter_finset fun s _ => hP s)
  have hN : IsOpen {S' : F | S'.1 ⊆ V ∧ (S'.1 ∩ O').Nonempty} :=
    (hV.powerset_vietoris.inter (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen
      hO')).preimage continuous_subtype_val
  refine Filter.mem_of_superset (hN.mem_nhds ⟨fun s hs => ?_, σ S, hσ S, hSO,
    mem_iInter₂.2 fun s _ => hσP s⟩) ?_
  · by_cases h : s ∈ O
    · exact Or.inl h
    · exact Or.inr (hT ⟨hs, h⟩)
  · rintro S' ⟨h1, z, hz, hzO⟩
    rcases h1 (hσ S') with h | h
    · exact h
    · obtain ⟨s, hs, hq⟩ := mem_iUnion₂.1 h
      have h2 := hPQ s z (mem_iInter₂.1 hzO.2 s hs) _ hq
      rcases hmin S' z hz with h3 | h3
      · exact (o.irrefl _ (h3 ▸ h2)).elim
      · exact (o.asymm h2 h3).elim

end OpenOrder

section Pairs
variable {X : Type u}

theorem TwoSets.nonempty {S : Set X} (h : S ∈ TwoSets X) : S.Nonempty :=
  one_le_encard_iff_nonempty.1 h.1

theorem TwoSets.finite {S : Set X} (h : S ∈ TwoSets X) : S.Finite :=
  finite_of_encard_le_coe (k := 2) h.2

/-- The set `{x, y}`, which has one or two points. -/
def pair (x y : X) : TwoSets X :=
  ⟨{x, y}, one_le_encard_iff_nonempty.2 (insert_nonempty _ _),
    (encard_insert_le _ _).trans (by rw [encard_singleton, one_add_one_eq_two])⟩

theorem image_mem_twoSets {Y : Type v} {g : X → Y} (S : TwoSets X) : g '' S.1 ∈ TwoSets Y :=
  ⟨one_le_encard_iff_nonempty.2 ((TwoSets.nonempty S.2).image g),
    (encard_image_le g _).trans S.2.2⟩

variable [TopologicalSpace X]

theorem continuous_pair (q : X) :
    @Continuous X (TwoSets X) _ (.induced Subtype.val (TopologicalSpace.vietoris X))
      fun x => pair x q := by
  let := TopologicalSpace.vietoris X
  change Continuous fun x => pair x q
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun x : X => (({x} : Set X), ({q} : Set X)) :=
    TopologicalSpace.vietoris.continuous_singleton.prodMk continuous_const
  exact (TopologicalSpace.vietoris.continuous_union.comp h).congr fun x => rfl

/-- `x <_σ y`: `x ≠ y` and `σ {x, y} = x`. -/
def SelLT (σ : TwoSets X → X) (x y : X) : Prop := x ≠ y ∧ σ (pair x y) = x

omit [TopologicalSpace X] in
theorem pair_comm (x y : X) : pair x y = pair y x := Subtype.ext (Set.pair_comm x y)

theorem IsContWeakSelection.continuous_pair {σ : TwoSets X → X} (hσ : IsContWeakSelection σ)
    (q : X) : Continuous fun x => σ (pair x q) := by
  let := TopologicalSpace.vietoris X
  have h1 : Continuous σ := hσ.2
  have h2 : Continuous fun x : X => pair x q := WeakSelectionsMetrizable.continuous_pair q
  exact h1.comp h2

variable [T2Space X]

theorem IsContWeakSelection.isOpen_lt {σ : TwoSets X → X} (hσ : IsContWeakSelection σ) (q : X) :
    IsOpen {x | SelLT σ x q} := by
  have hc : Continuous fun x => σ (pair x q) := hσ.continuous_pair q
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨U, V, hU, hV, hxU, hqV, hUV⟩ := t2_separation hx.1
  have h1 : (fun x => σ (pair x q)) ⁻¹' U ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds (by rw [show σ (pair x q) = x from hx.2]
                                          exact hU.mem_nhds hxU)
  filter_upwards [h1, hU.mem_nhds hxU] with y hy hyU
  refine ⟨fun e => hUV.le_bot ⟨hyU, e ▸ hqV⟩, ?_⟩
  rcases hσ.1 (pair y q) with h | h
  · exact h
  · rw [mem_singleton_iff] at h
    exact (hUV.le_bot ⟨h ▸ hy, hqV⟩).elim

theorem IsContWeakSelection.isOpen_gt {σ : TwoSets X → X} (hσ : IsContWeakSelection σ) (q : X) :
    IsOpen {x | SelLT σ q x} := by
  have hc : Continuous fun x => σ (pair x q) := hσ.continuous_pair q
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨U, V, hU, hV, hxU, hqV, hUV⟩ := t2_separation hx.1.symm
  have h1 : (fun x => σ (pair x q)) ⁻¹' V ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds (by rw [pair_comm, show σ (pair q x) = q from hx.2]
                                          exact hV.mem_nhds hqV)
  filter_upwards [h1, hU.mem_nhds hxU] with y hy hyU
  refine ⟨fun e => hUV.le_bot ⟨hyU, e ▸ hqV⟩, ?_⟩
  rw [pair_comm]
  rcases hσ.1 (pair y q) with h | h
  · have hy' : σ (pair y q) ∈ V := hy
    rw [h] at hy'
    exact (hUV.le_bot ⟨hyU, hy'⟩).elim
  · exact h

end Pairs

/-- The minimum weak selection of an open order. -/
theorem OpenOrder.exists_weakSelection {X : Type u} [TopologicalSpace X] (o : OpenOrder X) :
    ∃ σ : TwoSets X → X, IsContWeakSelection σ ∧ ∀ x y, SelLT σ x y ↔ o.r x y := by
  obtain ⟨σ, h1, h2⟩ := o.exists_selection (TwoSets X)
    fun S hS => ⟨(TwoSets.finite hS).isCompact, TwoSets.nonempty hS⟩
  refine ⟨σ, h1, fun x y => ?_⟩
  constructor
  · rintro ⟨hne, he⟩
    have := h2 (pair x y) y (Or.inr rfl)
    rw [he] at this
    exact this.resolve_left hne.symm
  · intro h
    have hne : x ≠ y := fun e => o.irrefl y (e ▸ h)
    refine ⟨hne, (h1.1 (pair x y)).resolve_right fun hy => ?_⟩
    have := h2 (pair x y) x (Or.inl rfl)
    rw [mem_singleton_iff.1 hy] at this
    exact this.elim hne (o.asymm h)

/-- A weakly orderable space has a continuous weak selection. -/
theorem WeaklyOrderable.exists_weakSelection {X : Type u} [TopologicalSpace X]
    (h : WeaklyOrderable X) : ∃ σ : TwoSets X → X, IsContWeakSelection σ := by
  obtain ⟨o⟩ := h.nonempty_openOrder
  obtain ⟨σ, hσ, -⟩ := o.exists_weakSelection
  exact ⟨σ, hσ⟩

/-- A weakly orderable space has a continuous selection for the family of all nonempty compact
subsets. -/
theorem WeaklyOrderable.exists_compactSelection {X : Type u} [TopologicalSpace X]
    (h : WeaklyOrderable X) :
    ∃ σ : {S : Set X | IsCompact S ∧ S.Nonempty} → X, IsContSelection _ σ := by
  obtain ⟨o⟩ := h.nonempty_openOrder
  obtain ⟨σ, hσ, -⟩ := o.exists_selection {S : Set X | IsCompact S ∧ S.Nonempty} fun _ h => h
  exact ⟨σ, hσ⟩

/-- A weakly orderable space has a continuous selection for the family of all nonempty finite
subsets. -/
theorem WeaklyOrderable.exists_finiteSelection {X : Type u} [TopologicalSpace X]
    (h : WeaklyOrderable X) :
    ∃ σ : {S : Set X | S.Finite ∧ S.Nonempty} → X, IsContSelection _ σ := by
  obtain ⟨o⟩ := h.nonempty_openOrder
  obtain ⟨σ, hσ, -⟩ := o.exists_selection {S : Set X | S.Finite ∧ S.Nonempty}
    fun _ h => ⟨h.1.isCompact, h.2⟩
  exact ⟨σ, hσ⟩

end WeakSelectionsMetrizable
