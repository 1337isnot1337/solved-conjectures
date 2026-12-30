import Conjectures.NonElementaryGroupWithoutUrs.Limit
import Conjectures.NonElementaryGroupWithoutUrs.PropThree
import Conjectures.NonElementaryGroupWithoutUrs.Start

/-!
# The sequence of groups and the group `S`

The file proves statement (6) of the written proof and the general form of the Theorem in Remark 4.
-/

namespace NonElementaryGroupWithoutUrs

open Topology Set Filter SimpleElementaryGroupsRank
open AmenableNonElementaryGroup hiding map_mul
open SimpleElementaryGroupsRank.NN

universe u

section Next

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} {Q : Type} [Group Q]
  {τ : Q →* (Λ ≃o Λ)}

/-- The data for the next step: `H'` acts on `Ω`, the point is `0`, and the subgroup is `W`. -/
noncomputable def nextBase (D : Base H) [Nonempty Λ] (hτ : GoodShift τ) : Base (HH D τ) where
  Z := Om Λ D
  faithful := faithful_hh hτ.injective
  o := 0
  U := WW D τ
  fix := by
    rintro _ ⟨w, hw, rfl⟩
    rw [inl_smul]
    exact Om.ext fun l => D.fix _ (hw _)

variable [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ]
  [TopologicalSpace Q] [DiscreteTopology Q]

instance [Countable Q] : TDLCSC (HH D τ) := by
  have := tdlcsc_of_discrete Q
  exact tdlcsc_semidirect continuous_action

instance compactOpen_nextBase [Nonempty Λ] (hτ : GoodShift τ) : (nextBase D hτ).CompactOpen :=
  ⟨isOpen_WW, isCompact_WW⟩

omit [DiscreteTopology Q] in
/-- **Statement (6)** of the written proof, except for property (F), which is Lemma 2. -/
theorem layer_next [Nonempty Λ] [NoMinOrder Λ] (hτ : GoodShift τ) (hp : TopPerfect H) :
    Layer (nextBase D hτ) (SemidirectProduct.inl : NN Λ D →* HH D τ).range
      (SemidirectProduct.inr : Q →* HH D τ).range where
  noFin := by
    intro M hM
    have h1 := hτ.noFin _ (finiteIndex_comap (SemidirectProduct.inr : Q →* HH D τ).rangeRestrict hM)
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨q, rfl⟩ := MonoidHom.rangeRestrict_surjective _ x
    have : q ∈ M.comap (SemidirectProduct.inr : Q →* HH D τ).rangeRestrict := by rw [h1]; trivial
    exact this
  perfect := by
    have := hτ.perfect
    exact Group.IsPerfect.range _
  nontrivial := by
    have := hτ.infinite
    exact (MonoidHom.ofInjective (SemidirectProduct.inr_injective
      (φ := (shN (D := D)).comp τ))).injective.nontrivial
  conj_mem := by
    rintro _ ⟨q, rfl⟩ _ ⟨w, hw, rfl⟩
    exact ⟨shN (τ q) w, shN_mem_wU _ hw, by rw [inr_inl, mul_inv_cancel_right]⟩
  eq_one := by
    rintro _ ⟨q, rfl⟩ ⟨w, -, h⟩
    have h1 : 1 = q := congrArg SemidirectProduct.right h
    rw [← h1, map_one]
  le := by
    rintro _ ⟨w, -, rfl⟩
    exact ⟨w, rfl⟩
  sup := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ⟨_, rfl⟩)
  le_normal R hRn hR hR1 := proposition_5_2 hτ.injective
    (fun k l => (hτ.move k l ∅ finite_empty (by simp)).imp fun _ h => h.1) hp hRn hR hR1

variable (D τ) in
/-- The group `L_i` as a subgroup of `H'`. -/
noncomputable def LH (l : Λ) : Subgroup (HH D τ) := (LL D l).map SemidirectProduct.inl

variable (D τ) in
/-- The homomorphism `π_i : L_i → H` on the subgroup `L_i` of `H'`. -/
noncomputable def piH (l : Λ) : LH D τ l →* H where
  toFun x := x.1.left (zi D l)
  map_one' := rfl
  map_mul' := by
    rintro ⟨_, g, hg, rfl⟩ ⟨_, h, hh, rfl⟩
    change ((SemidirectProduct.inl g : HH D τ) * SemidirectProduct.inl h).left (zi D l) = _
    rw [← map_mul]
    exact map_mul (piL D l) ⟨g, hg⟩ ⟨h, hh⟩

theorem isOpen_LH (l : Λ) : IsOpen (LH D τ l : Set (HH D τ)) :=
  isOpenEmbedding_inl.isOpenMap _ (isOpen_LL l)

omit [DiscreteTopology Q] in
theorem continuous_piH (l : Λ) : Continuous (piH D τ l) := by
  have h1 : Continuous fun x : LH D τ l => (⟨x.1.left, by
      obtain ⟨g, hg, h⟩ := x.2
      rw [← h]; exact hg⟩ : LL D l) :=
    (continuous_left.comp continuous_subtype_val).subtype_mk _
  exact (continuous_piL l).comp h1

theorem isOpenQuotientMap_piH [Countable Q] (l : Λ) : IsOpenQuotientMap (piH D τ l) := by
  have := TDLCSC.of_isOpen (isOpen_LH (D := D) (τ := τ) l)
  have hs : Function.Surjective (piH D τ l) := fun h =>
    ⟨⟨_, sg (zi D l) h, sg_mem_LL l h, rfl⟩, sg_same _ h⟩
  exact ⟨hs, continuous_piH l, MonoidHom.isOpenMap_of_sigmaCompact _ hs (continuous_piH l)⟩

omit [DiscreteTopology Q] in
theorem isCompact_ker_piH (l : Λ) : IsCompact ((piH D τ l).ker : Set (LH D τ l)) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert ((isCompact_ker_piL (D := D) l).image continuous_subtype_val).image
    (continuous_inl (φ := (shN (D := D)).comp τ))
  ext x
  constructor
  · rintro ⟨⟨_, g, hg, rfl⟩, h, rfl⟩
    exact ⟨g, ⟨⟨g, hg⟩, h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨g, hg⟩, h, rfl⟩, rfl⟩
    exact ⟨⟨_, g, hg, rfl⟩, h, rfl⟩

end Next

/-! ### The sequence -/

local instance : TopologicalSpace thompsonQ := ⊥

local instance : DiscreteTopology thompsonQ := ⟨rfl⟩

/-- A group with the data and the hypotheses of Lemma 2. -/
structure Node where
  G : Type u
  [group : Group G]
  [top : TopologicalSpace G]
  [tdlcsc : TDLCSC G]
  D : Base G
  [compactOpen : D.CompactOpen]
  topPerfect : TopPerfect G
  good : PropF G ∨ ∃ K, CondB D K

attribute [instance] Node.group Node.top Node.tdlcsc Node.compactOpen

/-- The step from `H n` to `H (n + 1)`. -/
noncomputable def Node.next (A : Node.{u}) : Node.{u} where
  G := HH A.D tauQ
  D := nextBase A.D goodShift_tauQ
  compactOpen := compactOpen_nextBase goodShift_tauQ
  topPerfect := by
    have := goodShift_tauQ.perfect
    exact topPerfect_semidirect continuous_action (topPerfect_nn A.topPerfect) topPerfect_of_isPerfect
  good := .inl (lemma_2 goodShift_tauQ A.good)

/-- The sequence of the groups `H n` with the starting group `A`. -/
noncomputable def Node.seq (A : Node.{u}) : ℕ → Node.{u}
  | 0 => A
  | n + 1 => (A.seq n).next

/-- The tower of the groups `H n` with the homomorphisms `π n : L n → H n`, for a level `l`. -/
noncomputable def Node.tower (A : Node.{u}) (l : Dy01) : Tower.{u} where
  H n := (A.seq n).G
  L n := LH (A.seq n).D tauQ l
  isOpen_L _ := isOpen_LH l
  p n := piH (A.seq n).D tauQ l
  hp _ := isOpenQuotientMap_piH l
  isCompact_ker _ := isCompact_ker_piH l

/-- Proposition 3 for the groups `H (n + 1)` with `n ≥ 1`. -/
theorem Node.full (A : Node.{u}) (l : Dy01) {n : ℕ} (hn : n ≥ 1) : (A.tower l).Full n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro 𝒳 hne hcl hinv h1
  obtain ⟨X, hX, h⟩ := proposition_3 (lemma_2 goodShift_tauQ (A.seq n).good)
    (layer_next goodShift_tauQ (A.seq n).topPerfect) goodShift_tauQ (τ := tauQ) hne hcl hinv h1 l
  refine ⟨X, hX, fun a => ?_⟩
  obtain ⟨g, hg, hgX, hga⟩ := h a
  exact ⟨⟨_, g, hg, rfl⟩, hgX, hga⟩

theorem Node.L_ne_top (A : Node.{u}) (l : Dy01) (n : ℕ) : (A.tower l).L n ≠ ⊤ := by
  intro h
  have := goodShift_tauQ.infinite
  obtain ⟨q, hq⟩ := exists_ne (1 : thompsonQ)
  have h1 : (SemidirectProduct.inr q : HH (A.seq n).D tauQ) ∈ LH (A.seq n).D tauQ l := by
    change _ ∈ (A.tower l).L n
    rw [h]; trivial
  obtain ⟨g, -, h2⟩ := h1
  exact hq (congrArg SemidirectProduct.right h2).symm

/-- **The Theorem in the generality of Remark 4**, together with Remark 2.  Let `P` be a topologically perfect
t.d.l.c.s.c. group without proper closed subgroups of finite index, and let `U ≤ K` be compact open subgroups
such that `U` is normal in `K`, `K / U` is perfect, and every closed subgroup `C ≤ K` with `C U = K` equals
`K`.  Then there is a topologically simple t.d.l.c.s.c. group `S` whose only uniformly recurrent subgroups are
`{1}` and `{S}`, and `P` is a quotient of a closed subgroup of `S`.  The group `S` is not compactly
generated. -/
theorem exists_group {P : Type u} [Group P] [TopologicalSpace P] [TDLCSC P] {U K : Subgroup P}
    (h : StartPair U K) : ∃ (S : Type u) (_ : Group S) (_ : TopologicalSpace S) (_ : TDLCSC S),
      TopologicallySimple S ∧
      (∀ 𝒳 : Set (ClosedSubgroup S), IsURS 𝒳 ↔ 𝒳 = {botC S} ∨ 𝒳 = {topC S}) ∧
      (∀ C : Set S, IsCompact C → Subgroup.closure C ≠ ⊤) ∧
      ∃ (C : Subgroup S) (q : C →* P), IsClosed (C : Set S) ∧ IsOpenQuotientMap q := by
  obtain ⟨H, _, _, _, D, _, K', i, q, hp, hK, hi, hq, hqi⟩ := exists_start h
  let A : Node.{u} := { G := H, D := D, topPerfect := hp, good := .inr ⟨K', hK⟩ }
  obtain ⟨l⟩ : Nonempty Dy01 := inferInstance
  let T := A.tower l
  obtain ⟨S, _, _, e, hS, he⟩ := T.exists_isLimit
  have hurs : ∀ 𝒳 : Set (ClosedSubgroup S), IsURS 𝒳 → 𝒳 = {botC S} ∨ 𝒳 = {topC S} := fun 𝒳 h𝒳 =>
    h𝒳.eq_or_eq fun _ h1 h2 h3 h4 => he.topC_mem (fun n hn => A.full l hn) h1 h2 h3 h4
  have hnt : Nontrivial S := by
    have : Nontrivial H := by
      obtain ⟨a, ha⟩ := exists_ne D.o
      obtain ⟨x, hx⟩ := MulAction.exists_smul_eq H D.o a
      exact ⟨x, 1, by rintro rfl; exact ha (by rw [← hx, one_smul])⟩
    have : Nontrivial (T.H 0) := this
    have := (T.rho_surjective 0).nontrivial
    exact (he.isOpenEmbedding 0).injective.nontrivial
  refine ⟨S, _, _, hS, topologicallySimple_of_urs hurs, fun 𝒳 => ⟨hurs 𝒳, ?_⟩,
    fun C hC => he.closure_ne_top (A.L_ne_top l) hC, ?_⟩
  · rintro (rfl | rfl)
    exacts [isURS_botC, isURS_topC]
  -- the closed subgroup with quotient `P`
  let C₀ : Subgroup (T.S 0) := i.range.comap (T.rho 0)
  have hC₀ : IsClosed (C₀ : Set (T.S 0)) := hi.isClosed_range.preimage (T.continuous_coord 0 0)
  have hr : IsClosedEmbedding (e 0) := by
    refine ⟨(he.isOpenEmbedding 0).isEmbedding, ?_⟩
    exact Subgroup.isClosed_of_isOpen (e 0).range (he.isOpenEmbedding 0).isOpen_range
  let C : Subgroup S := C₀.map (e 0)
  have hC : IsClosed (C : Set S) := hr.isClosedMap _ hC₀
  have := TDLCSC.of_isClosed hC
  have hCr : ∀ x : C, ∃ y : T.S 0, e 0 y = x := fun x => by
    obtain ⟨y, -, hy⟩ := x.2
    exact ⟨y, hy⟩
  obtain ⟨g, hg, hg'⟩ := exists_lift (e 0) (he.isOpenEmbedding 0).isInducing
    (he.isOpenEmbedding 0).injective C.subtype continuous_subtype_val hCr
  let q' : C →* P := q.comp ((T.rho 0).comp g)
  have hq' : Continuous q' := hq.comp ((T.continuous_coord 0 0).comp hg)
  have hs : Function.Surjective q' := by
    intro p
    obtain ⟨y, hy⟩ := T.rho_surjective 0 (i p)
    have hyC : e 0 y ∈ C := ⟨y, ⟨p, hy.symm⟩, rfl⟩
    refine ⟨⟨_, hyC⟩, ?_⟩
    have h1 : g ⟨_, hyC⟩ = y := (he.isOpenEmbedding 0).injective (hg' _)
    change q (T.rho 0 (g _)) = p
    rw [h1, hy]
    exact hqi p
  exact ⟨C, q', hC, hs, hq', MonoidHom.isOpenMap_of_sigmaCompact _ hs hq'⟩

/-- The class of elementary groups is closed under closed subgroups and quotients. -/
theorem not_elementary_of_quotient {S P : Type u} [Group S] [TopologicalSpace S] [Group P]
    [TopologicalSpace P] [TDLCSC P] (hP : ¬ Elementary P) {C : Subgroup S} (hC : IsClosed (C : Set S))
    (q : C →* P) (hq : IsOpenQuotientMap q) : ¬ Elementary S := by
  intro hS
  have := hS.tdlcsc
  have := TDLCSC.of_isClosed hC
  have h1 : Ranked C := hS.ranked.of_injective C.subtype continuous_subtype_val Subtype.val_injective
  exact hP (h1.of_quotient q hq).elementary

end NonElementaryGroupWithoutUrs
