import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Tactic

/-!
# Almost disjoint families at singular cardinals and Hajnal's Problem 37(A)

Formalization of Theorems 1 and 2 of
`results/hajnal-singular-cardinal-threshold/PROOF.md`.

* `sharp_ordinal_threshold` is Theorem 1: for singular `μ`, under `2 ^ μ = μ⁺`
  there is an almost disjoint family on `μ⁺` with members of order type `μ`
  such that every set of order type at least `μ * cf μ` (ordinal product)
  contains exactly `μ⁺` members; and, without the arithmetic hypothesis, every
  almost disjoint family fails for some set of each smaller order type.
* `containment_of_two_power` is the resulting answer to Problem 37(A).
* `countable_cofinality_family` is Theorem 2.

The independence statement (Theorem 3) is not formalized.
-/

namespace HajnalSingularCardinalThreshold

open Cardinal Ordinal Order Set

/-- The ground set: the initial ordinal of `μ⁺`. -/
abbrev Ground (μ : Cardinal.{0}) := (Order.succ μ).ord.ToType

/-- The ordinal product `μ · cf μ`. -/
noncomputable def ordinalThreshold (μ : Cardinal.{0}) : Ordinal.{0} :=
  μ.ord * μ.ord.cof.ord

/-- The order type of a subset in the inherited order. -/
noncomputable def subsetOrderType {α : Type} [LinearOrder α] [WellFoundedLT α]
    (S : Set α) : Ordinal.{0} :=
  Ordinal.type (α := S) (· < ·)

/-- Members have size `μ` and distinct members meet in fewer than `μ` points. -/
def IsAlmostDisjointFamily (μ : Cardinal.{0}) (F : Set (Set (Ground μ))) : Prop :=
  (∀ A ∈ F, Cardinal.mk A = μ) ∧
    ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Cardinal.mk (A ∩ B : Set (Ground μ)) < μ

/-! ## Order types of subsets -/

section OrderTypes

variable {α G : Type} [LinearOrder α] [WellFoundedLT α] [LinearOrder G] [WellFoundedLT G]

lemma exists_strictMono_of_le_type (S : Set G)
    (h : Ordinal.type (α := α) (· < ·) ≤ subsetOrderType S) :
    ∃ f : α → G, StrictMono f ∧ ∀ a, f a ∈ S := by
  obtain ⟨e⟩ := Ordinal.type_le_iff'.1 h
  exact ⟨fun a => (e a).1, fun a b hab => Subtype.coe_lt_coe.2 (e.map_rel_iff.2 hab),
    fun a => (e a).2⟩

lemma subsetOrderType_range (f : α → G) (hf : StrictMono f) :
    subsetOrderType (range f) = Ordinal.type (α := α) (· < ·) :=
  (RelIso.ordinalType_congr (hf.orderIso f).toRelIsoLT).symm

lemma card_subsetOrderType (S : Set G) : (subsetOrderType S).card = #S :=
  Ordinal.card_type _

/-- A set of size at least `μ` contains a strictly increasing copy of `μ`. -/
lemma exists_strictMono_toType (μ : Cardinal.{0}) (S : Set G) (h : μ ≤ #S) :
    ∃ f : μ.ord.ToType → G, StrictMono f ∧ ∀ a, f a ∈ S := by
  apply exists_strictMono_of_le_type
  rw [type_toType, ord_le, card_subsetOrderType]
  exact h

/-- A set of size `μ` whose proper initial segments are smaller has order type `μ`. -/
lemma subsetOrderType_eq_ord (μ : Cardinal.{0}) (S : Set G) (h : #S = μ)
    (hseg : ∀ x ∈ S, #(S ∩ Iio x : Set G) < μ) : subsetOrderType S = μ.ord := by
  refine le_antisymm (le_of_not_gt fun hlt => ?_) ?_
  · obtain ⟨x, hx⟩ := typein_surj (α := S) (· < ·) hlt
    have h1 : #{y : S // y < x} = μ := by
      have := card_typein (α := S) (r := (· < ·)) x
      rw [hx, card_ord] at this
      exact this.symm
    have h2 : #{y : S // y < x} ≤ #(S ∩ Iio x.1 : Set G) :=
      mk_le_of_injective (f := fun y => ⟨y.1.1, y.1.2, y.2⟩) fun a b hab => by
        have := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext this)
    exact (hseg x.1 x.2).not_ge (h1 ▸ h2)
  · rw [ord_le, card_subsetOrderType, h]

end OrderTypes

/-! ## Cardinal bookkeeping -/

lemma mk_union_lt {β : Type} {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) {S T : Set β}
    (hS : #S < μ) (hT : #T < μ) : #(S ∪ T : Set β) < μ :=
  (mk_union_le S T).trans_lt (add_lt_of_lt hμ hS hT)

/-- A union of fewer than `cf μ` sets of size below `μ` has size below `μ`. -/
lemma mk_biUnion_lt_of_lt_cof {β ι : Type} {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (S : Set ι) (s : ι → Set β) (hS : #S < μ.ord.cof) (hs : ∀ i ∈ S, #(s i) < μ) :
    #(⋃ i ∈ S, s i : Set β) < μ := by
  have h1 : (⨆ i : S, #(s i.1)) < μ :=
    iSup_lt_of_lt_cof_ord hS fun i => hs i.1 i.2
  exact (mk_biUnion_le s S).trans_lt
    (mul_lt_of_lt hμ (hS.trans_le (cof_ord_le μ)) h1)

/-- There is a cofinal monotone sequence of infinite cardinals below a singular `μ`. -/
lemma exists_cardinal_sequence (μ : Cardinal.{0}) (hμ : ℵ₀ < μ) :
    ∃ m : μ.ord.cof.ord.ToType → Cardinal.{0},
      Monotone m ∧ (∀ i, ℵ₀ ≤ m i) ∧ (∀ i, m i < μ) ∧ ∀ κ < μ, ∃ i, κ ≤ m i := by
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := μ.ord) (a := μ.ord.cof.ord) rfl
  let e : μ.ord.cof.ord.ToType ≃o Iio μ.ord.cof.ord := (ToType.mk).symm
  refine ⟨fun i => max ℵ₀ (f (e i)).1.card, ?_, fun i => le_max_left _ _, ?_, ?_⟩
  · intro i j hij
    exact max_le_max le_rfl (card_le_card (hf.strictMono.monotone (e.monotone hij)))
  · intro i
    exact max_lt hμ (lt_ord.1 (f (e i)).2)
  · intro κ hκ
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hf.isCofinal_range ⟨κ.ord, ord_lt_ord.2 hκ⟩
    refine ⟨e.symm a, le_max_of_le_right ?_⟩
    have := card_le_card (Subtype.coe_le_coe.2 ha)
    simpa using this

lemma mk_Iio_toType {c : Cardinal.{0}} (i : c.ord.ToType) : #(Iio i) < c := by
  have h := mk_Iio_lt (α := c.ord.ToType) i (by rw [mk_ord_toType, type_toType])
  rwa [mk_ord_toType] at h

/-- A singular cardinal is a limit. -/
lemma succ_lt_of_singular {μ κ : Cardinal.{0}} (hμ : μ.IsSingular) (h : κ < μ) :
    succ κ < μ :=
  (succ_le_of_lt h).lt_of_ne fun he => not_isSingular_succ κ (he ▸ hμ)

/-! ## The ground set -/

section Ground

variable {μ : Cardinal.{0}}

lemma mk_ground : #(Ground μ) = succ μ := mk_ord_toType _

lemma mk_Iio_ground (x : Ground μ) : #(Iio x) ≤ μ :=
  lt_succ_iff.1 (mk_Iio_toType x)

lemma mk_Iic_ground (hμ : ℵ₀ ≤ μ) (x : Ground μ) : #(Iic x) ≤ μ := by
  rw [← Iio_insert]
  exact mk_insert_le.trans (add_le_of_le hμ (mk_Iio_ground x) (one_le_aleph0.trans hμ))

/-- Sets of size at most `μ` are bounded in `μ⁺`. -/
lemma exists_gt_of_card_le (hμ : ℵ₀ ≤ μ) (S : Set (Ground μ)) (hS : #S ≤ μ) :
    ∃ y : Ground μ, ∀ x ∈ S, x < y := by
  by_contra h
  push Not at h
  have hcover : (univ : Set (Ground μ)) ⊆ ⋃ x ∈ S, Iic x := fun y _ => by
    obtain ⟨x, hx, hyx⟩ := h y
    exact mem_iUnion₂.2 ⟨x, hx, hyx⟩
  have h1 : (⨆ x : S, #(Iic x.1)) ≤ μ := ciSup_le' fun x => mk_Iic_ground hμ x.1
  have h2 : #(Ground μ) ≤ μ := by
    rw [← mk_univ]
    exact (mk_le_mk_of_subset hcover).trans ((mk_biUnion_le _ S).trans (mul_le_of_le hμ hS h1))
  rw [mk_ground] at h2
  exact (lt_succ μ).not_ge h2

end Ground

/-! ## Part 1: the family -/

section Construction

variable (μ : Cardinal.{0})

/-- The index set of type `cf μ`. -/
abbrev Idx := μ.ord.cof.ord.ToType

lemma mk_blocks_le (hμ : ℵ₀ ≤ μ) : #(Lex (Idx μ × μ.ord.ToType)) ≤ μ := by
  have h : #(Lex (Idx μ × μ.ord.ToType)) = #(Idx μ × μ.ord.ToType) := mk_congr ofLex
  rw [h, mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType, mk_ord_toType]
  exact mul_le_of_le hμ (cof_ord_le μ) le_rfl

/-- A test is an increasing enumeration in order type `μ · cf μ`. -/
abbrev Test := {f : Lex (Idx μ × μ.ord.ToType) → Ground μ // StrictMono f}

lemma type_blocks : Ordinal.type (α := Lex (Idx μ × μ.ord.ToType)) (· < ·) =
    ordinalThreshold μ := by
  have : Ordinal.type (α := Lex (Idx μ × μ.ord.ToType)) (· < ·) =
      Ordinal.type (α := μ.ord.ToType) (· < ·) * Ordinal.type (α := Idx μ) (· < ·) :=
    type_prod_lex _ _
  rw [this, type_toType, type_toType]
  rfl

variable {μ}

lemma exists_test (Y : Set (Ground μ)) (hY : ordinalThreshold μ ≤ subsetOrderType Y) :
    ∃ t : Test μ, range t.1 ⊆ Y := by
  rw [← type_blocks] at hY
  obtain ⟨f, hf, hfY⟩ := exists_strictMono_of_le_type Y hY
  exact ⟨⟨f, hf⟩, range_subset_iff.2 hfY⟩

lemma aleph0_le_cof_of_singular (hμ : μ.IsSingular) : ℵ₀ ≤ μ.ord.cof :=
  Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hμ.aleph0_le))

lemma noMaxOrder_idx (hμ : μ.IsSingular) : NoMaxOrder (Idx μ) :=
  Cardinal.noMaxOrder (aleph0_le_cof_of_singular hμ)

lemma nonempty_idx (hμ : μ.IsSingular) : Nonempty (Idx μ) := by
  rw [← mk_ne_zero_iff, mk_ord_toType]
  exact (aleph0_pos.trans_le (aleph0_le_cof_of_singular hμ)).ne'

lemma nonempty_members (hμ : μ.IsSingular) : Nonempty μ.ord.ToType := by
  rw [← mk_ne_zero_iff, mk_ord_toType]
  exact (aleph0_pos.trans_le hμ.aleph0_le).ne'

lemma aleph0_lt_of_singular (hμ : μ.IsSingular) : ℵ₀ < μ :=
  hμ.aleph0_le.lt_of_ne fun h => not_isSingular_aleph0 (h ▸ hμ)

lemma mk_Iic_idx (hμ : μ.IsSingular) (j : Idx μ) : #(Iic j) < μ.ord.cof := by
  rw [← Iio_insert]
  have h := aleph0_le_cof_of_singular hμ
  exact mk_insert_le.trans_lt
    (add_lt_of_lt h (mk_Iio_toType j) (one_lt_aleph0.trans_le h))

/-- `c` enumerates an increasing cofinal sequence below `δ`. -/
def IsCofSeq (δ : Ground μ) (c : Idx μ → Ground μ) : Prop :=
  StrictMono c ∧ (∀ i, c i < δ) ∧ ∀ y < δ, ∃ i, y < c i

/-- A fixed cofinal sequence below each `δ` which has one. -/
noncomputable def cofSeq (δ : Ground μ) : Idx μ → Ground μ :=
  open Classical in if h : ∃ c, IsCofSeq δ c then h.choose else fun _ => δ

/-- The `i`-th interval below `δ`. -/
def interval (δ : Ground μ) (i : Idx μ) : Set (Ground μ) :=
  {x | x < δ ∧ x < cofSeq δ i ∧ ∀ j < i, cofSeq δ j ≤ x}

lemma interval_unique {δ x : Ground μ} {i j : Idx μ} (hi : x ∈ interval δ i)
    (hj : x ∈ interval δ j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.2.1 (hj.2.2 i h).not_gt
  · exact h
  · exact absurd hj.2.1 (hi.2.2 j h).not_gt

lemma exists_interval {δ x : Ground μ} (h : IsCofSeq δ (cofSeq δ)) (hx : x < δ) :
    ∃ i, x ∈ interval δ i := by
  have hne : {i | x < cofSeq δ i}.Nonempty := h.2.2 x hx
  refine ⟨wellFounded_lt.min _ hne, hx, wellFounded_lt.min_mem _ hne, fun j hj => ?_⟩
  exact le_of_not_gt fun h' => wellFounded_lt.not_lt_min (s := {i | x < cofSeq δ i}) h' hj

/-- A test has a supremum `δ` with a cofinal sequence, and `μ` points in
arbitrarily late intervals below it. -/
lemma test_sup (hμ : μ.IsSingular) (t : Test μ) :
    ∃ δ : Ground μ, range t.1 ⊆ Iio δ ∧ (∀ y < δ, ∃ x ∈ range t.1, y ≤ x) ∧
      IsCofSeq δ (cofSeq δ) ∧
      ∀ j : Idx μ, ∃ i, j < i ∧ μ ≤ #(range t.1 ∩ interval δ i : Set (Ground μ)) := by
  have hω := hμ.aleph0_le
  have := noMaxOrder_idx hμ
  obtain ⟨m₀⟩ := nonempty_members hμ
  have hcard : #(range t.1) ≤ μ := mk_range_le.trans (mk_blocks_le μ hω)
  have hne : {y : Ground μ | ∀ x ∈ range t.1, x < y}.Nonempty := exists_gt_of_card_le hω _ hcard
  set δ := wellFounded_lt.min _ hne with hδ
  have hub : ∀ x ∈ range t.1, x < δ := wellFounded_lt.min_mem _ hne
  have hleast : ∀ y < δ, ∃ x ∈ range t.1, y ≤ x := by
    intro y hy
    by_contra h
    push Not at h
    exact wellFounded_lt.not_lt_min (s := {y : Ground μ | ∀ x ∈ range t.1, x < y}) h hy
  have hblock : ∀ {i j : Idx μ}, i < j → ∀ a b : μ.ord.ToType,
      t.1 (toLex (i, a)) < t.1 (toLex (j, b)) := fun hij a b =>
    t.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl hij))
  have hcof : IsCofSeq δ (cofSeq δ) := by
    have hex : ∃ c : Idx μ → Ground μ, IsCofSeq δ c := by
      refine ⟨fun i => t.1 (toLex (i, m₀)), fun i j hij => hblock hij _ _,
        fun i => hub _ (mem_range_self _), fun y hy => ?_⟩
      obtain ⟨x, ⟨⟨k, a⟩, rfl⟩, hyx⟩ := hleast y hy
      obtain ⟨k', hk'⟩ := exists_gt k
      exact ⟨k', hyx.trans_lt (hblock hk' a m₀)⟩
    unfold cofSeq
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  refine ⟨δ, hub, hleast, hcof, fun j => ?_⟩
  obtain ⟨x, ⟨⟨k₀, a₀⟩, rfl⟩, hx⟩ := hleast _ (hcof.2.1 j)
  obtain ⟨k, hk⟩ := exists_gt k₀
  obtain ⟨k', hk'⟩ := exists_gt k
  set B : Set (Ground μ) := range fun a => t.1 (toLex (k, a)) with hB
  have hBsub : B ⊆ range t.1 := by
    rintro _ ⟨a, rfl⟩
    exact mem_range_self _
  have hBcard : #B = μ := by
    rw [hB, mk_range_eq, mk_ord_toType]
    intro a b hab
    have := t.2.injective hab
    exact (Prod.ext_iff.1 (toLex.injective this)).2
  obtain ⟨j', hj'⟩ := hcof.2.2 _ (hub _ (mem_range_self (toLex (k', m₀))))
  have hBcover : B ⊆ ⋃ i ∈ Iic j', B ∩ interval δ i := by
    intro x hxB
    obtain ⟨i, hi⟩ := exists_interval hcof (hub x (hBsub hxB))
    refine mem_iUnion₂.2 ⟨i, show i ≤ j' from le_of_not_gt fun h => ?_, hxB, hi⟩
    obtain ⟨a, rfl⟩ := hxB
    exact ((hi.2.2 j' h).trans_lt ((hblock hk' a m₀).trans hj')).false
  have hex : ∃ i ∈ Iic j', μ ≤ #(B ∩ interval δ i : Set (Ground μ)) := by
    by_contra h
    push Not at h
    have := mk_biUnion_lt_of_lt_cof hω (Iic j') (fun i => B ∩ interval δ i)
      (mk_Iic_idx hμ j') h
    exact ((mk_le_mk_of_subset hBcover).trans_lt this).ne hBcard
  obtain ⟨i, -, hi⟩ := hex
  have hne' : (B ∩ interval δ i).Nonempty := by
    rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
    exact ((aleph0_pos.trans_le hω).trans_le hi).ne'
  obtain ⟨_, ⟨a, rfl⟩, hai⟩ := hne'
  refine ⟨i, lt_of_not_ge fun hij => ?_,
    hi.trans (mk_le_mk_of_subset (inter_subset_inter_left _ hBsub))⟩
  have h1 : t.1 (toLex (k, a)) < cofSeq δ j :=
    hai.2.1.trans_le (hcof.1.monotone hij)
  exact (h1.trans_le (hx.trans (hblock hk a₀ a).le)).false

variable (m : Idx μ → Cardinal.{0})

/-- The properties of a member with supremum `δ`. -/
structure IsMember (δ : Ground μ) (A : Set (Ground μ)) : Prop where
  lt : A ⊆ Iio δ
  cofinal : ∀ y < δ, ∃ x ∈ A, y ≤ x
  card : #A = μ
  seg : ∀ y < δ, #(A ∩ Iio y : Set (Ground μ)) < μ
  small : ∀ i, #(A ∩ interval δ i : Set (Ground μ)) ≤ m i

variable {m}

/-- One step of the recursion. -/
lemma exists_member (hμ : μ.IsSingular) (hmono : Monotone m) (hinf : ∀ i, ℵ₀ ≤ m i)
    (hlt : ∀ i, m i < μ) (hcofm : ∀ κ < μ, ∃ i, κ ≤ m i) (t : Test μ) (δ : Ground μ)
    (hub : range t.1 ⊆ Iio δ) (hcof : IsCofSeq δ (cofSeq δ))
    (hJ : ∀ j : Idx μ, ∃ i, j < i ∧ μ ≤ #(range t.1 ∩ interval δ i : Set (Ground μ)))
    (P : Set (Set (Ground μ))) (hP : #P ≤ μ) (hPm : ∀ B ∈ P, IsMember m δ B) :
    ∃ A ⊆ range t.1, IsMember m δ A ∧
      ∀ B ∈ P, #(A ∩ B : Set (Ground μ)) < μ := by
  classical
  have hω := hμ.aleph0_le
  obtain ⟨h⟩ : Nonempty (P ↪ μ.ord.ToType) := by
    rw [← Cardinal.le_def, mk_ord_toType]
    exact hP
  set J : Set (Idx μ) := {i | μ ≤ #(range t.1 ∩ interval δ i : Set (Ground μ))} with hJdef
  -- the previous members which must be avoided on interval `i`
  set R : Idx μ → Set (Ground μ) := fun i =>
    ⋃ B ∈ {B : P | (typein (α := μ.ord.ToType) (· < ·) (h B)) < (m i).ord},
      (B.1 ∩ interval δ i) with hR
  have hRcard : ∀ i, #(R i) ≤ m i := by
    intro i
    have h1 : #{B : P | (typein (α := μ.ord.ToType) (· < ·) (h B)) < (m i).ord} ≤ m i := by
      have hlt' : (m i).ord < Ordinal.type (α := μ.ord.ToType) (· < ·) := by
        rw [type_toType]
        exact ord_lt_ord.2 (hlt i)
      set a := enum (α := μ.ord.ToType) (· < ·) ⟨(m i).ord, hlt'⟩ with ha
      have ha' : typein (α := μ.ord.ToType) (· < ·) a = (m i).ord := typein_enum _ hlt'
      have h2 : #(Iio a) = m i := by
        have := card_typein (α := μ.ord.ToType) (r := (· < ·)) a
        rw [ha', card_ord] at this
        exact this.symm
      refine le_trans ?_ h2.le
      refine mk_le_of_injective (f := fun B => (⟨h B.1, ?_⟩ : Iio a)) fun B C hBC => ?_
      · have hB : typein (α := μ.ord.ToType) (· < ·) (h B.1) < (m i).ord := B.2
        exact (typein_lt_typein (α := μ.ord.ToType) (· < ·)).1 (hB.trans_eq ha'.symm)
      · exact Subtype.ext (h.injective (congrArg Subtype.val hBC))
    exact (mk_biUnion_le _ _).trans (mul_le_of_le (hinf i) h1
      (ciSup_le' fun B => (hPm _ B.1.2).small i))
  have hchoose : ∀ i, ∃ Ai ⊆ (range t.1 ∩ interval δ i) \ R i,
      (i ∈ J → #Ai = m i) ∧ (i ∉ J → Ai = ∅) := by
    intro i
    by_cases hi : i ∈ J
    · have hle : m i ≤ #((range t.1 ∩ interval δ i) \ R i : Set (Ground μ)) := by
        by_contra hc
        push Not at hc
        have h1 : #((range t.1 ∩ interval δ i) \ R i : Set (Ground μ)) < μ := hc.trans (hlt i)
        have h2 := mk_union_lt hω h1 ((hRcard i).trans_lt (hlt i))
        rw [sdiff_union_self] at h2
        exact ((hi.trans (mk_le_mk_of_subset subset_union_left)).trans_lt h2).false
      obtain ⟨p, hp, hpc⟩ := le_mk_iff_exists_subset.1 hle
      exact ⟨p, hp, fun _ => hpc, fun h => absurd hi h⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hi, fun _ => rfl⟩
  choose Ai hAi hAicard hAiempty using hchoose
  set A : Set (Ground μ) := ⋃ i, Ai i with hA
  have hAsub : A ⊆ range t.1 := iUnion_subset fun i => (hAi i).trans
    (sdiff_subset.trans inter_subset_left)
  have hAiI : ∀ i, Ai i ⊆ interval δ i := fun i => (hAi i).trans
    (sdiff_subset.trans inter_subset_right)
  have hAlt : A ⊆ Iio δ := hAsub.trans hub
  have hsmall : ∀ i, #(A ∩ interval δ i : Set (Ground μ)) ≤ m i := by
    intro i
    have hs : A ∩ interval δ i ⊆ Ai i := by
      rintro x ⟨hxA, hxI⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hxA
      rwa [interval_unique (hAiI k hk) hxI] at hk
    refine (mk_le_mk_of_subset hs).trans ?_
    by_cases hi : i ∈ J
    · exact (hAicard i hi).le
    · simp [hAiempty i hi]
  have hAcard : #A = μ := by
    refine le_antisymm ?_ (le_of_forall_lt fun κ hκ => ?_)
    · exact (mk_le_mk_of_subset hAsub).trans (mk_range_le.trans (mk_blocks_le μ hω))
    · obtain ⟨j, hj⟩ := hcofm (succ κ) (succ_lt_of_singular hμ hκ)
      obtain ⟨i, hji, hi⟩ := hJ j
      exact (lt_succ κ).trans_le (hj.trans ((hmono hji.le).trans
        ((hAicard i hi).ge.trans (mk_le_mk_of_subset (subset_iUnion Ai i)))))
  have hseg : ∀ y < δ, #(A ∩ Iio y : Set (Ground μ)) < μ := by
    intro y hy
    obtain ⟨j, hj⟩ := hcof.2.2 y hy
    have hs : A ∩ Iio y ⊆ ⋃ i ∈ Iic j, A ∩ interval δ i := by
      rintro x ⟨hxA, hxy⟩
      obtain ⟨i, hi⟩ := exists_interval hcof (hAlt hxA)
      refine mem_iUnion₂.2 ⟨i, show i ≤ j from le_of_not_gt fun h => ?_, hxA, hi⟩
      exact ((hi.2.2 j h).trans_lt (lt_trans hxy hj)).false
    exact (mk_le_mk_of_subset hs).trans_lt (mk_biUnion_lt_of_lt_cof hω _ _
      (mk_Iic_idx hμ j) fun i _ => (hsmall i).trans_lt (hlt i))
  have hAcof : ∀ y < δ, ∃ x ∈ A, y ≤ x := by
    intro y hy
    obtain ⟨j, hj⟩ := hcof.2.2 y hy
    obtain ⟨i, hji, hi⟩ := hJ j
    have hne : (Ai i).Nonempty := by
      rw [← nonempty_coe_sort, ← mk_ne_zero_iff, hAicard i hi]
      exact (aleph0_pos.trans_le (hinf i)).ne'
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, mem_iUnion.2 ⟨i, hx⟩, hj.le.trans ((hAiI i hx).2.2 j hji)⟩
  refine ⟨A, hAsub, ⟨hAlt, hAcof, hAcard, hseg, hsmall⟩, fun B hB => ?_⟩
  obtain ⟨i₀, hi₀⟩ := hcofm (succ (typein (α := μ.ord.ToType) (· < ·) (h ⟨B, hB⟩)).card)
    (succ_lt_of_singular hμ (by
      have := typein_lt_type (α := μ.ord.ToType) (· < ·) (h ⟨B, hB⟩)
      rw [type_toType] at this
      exact lt_ord.1 this))
  have hs : A ∩ B ⊆ A ∩ Iio (cofSeq δ i₀) := by
    rintro x ⟨hxA, hxB⟩
    refine ⟨hxA, ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxA
    have hii : i < i₀ := by
      refine lt_of_not_ge fun hge => (hAi i hi).2 (mem_iUnion₂.2 ⟨⟨B, hB⟩, ?_, hxB, hAiI i hi⟩)
      rw [mem_ofPred_eq, lt_ord]
      exact (lt_succ _).trans_le (hi₀.trans (hmono hge))
    exact (hAiI i hi).2.1.trans (hcof.1 hii)
  exact (mk_le_mk_of_subset hs).trans_lt (hseg _ (hcof.2.1 i₀))

end Construction

/-! ## Theorem 1 -/

section Theorem1

variable {μ : Cardinal.{0}}

/-- There are at most `μ⁺` pairs of a test and an ordinal below `μ⁺` when `2 ^ μ = μ⁺`. -/
lemma mk_pairs_le (hμ : ℵ₀ ≤ μ) (hpow : (2 : Cardinal) ^ μ = succ μ) :
    #(Test μ × Ground μ) ≤ succ μ := by
  have hω : ℵ₀ ≤ succ μ := hμ.trans (le_succ μ)
  have h1 : #(Test μ) ≤ succ μ := by
    have h : #(Lex (Idx μ × μ.ord.ToType) → Ground μ) =
        succ μ ^ #(Lex (Idx μ × μ.ord.ToType)) := by
      rw [← power_def, mk_ground]
    refine (mk_subtype_le _).trans (h.le.trans ?_)
    refine (power_le_power_left (succ_pos μ).ne' (mk_blocks_le μ hμ)).trans ?_
    rw [← hpow, ← power_mul, mul_eq_self hμ]
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ground]
  exact mul_le_of_le hω h1 le_rfl

/-- **Theorem 1, part 1.** -/
theorem exists_family (hμ : μ.IsSingular) (hpow : (2 : Cardinal) ^ μ = succ μ) :
    ∃ F : Set (Set (Ground μ)), IsAlmostDisjointFamily μ F ∧
      (∀ A ∈ F, subsetOrderType A = μ.ord) ∧
      ∀ Y : Set (Ground μ), ordinalThreshold μ ≤ subsetOrderType Y →
        #{A : Set (Ground μ) // A ∈ F ∧ A ⊆ Y} = succ μ := by
  classical
  have hω := hμ.aleph0_le
  obtain ⟨m, hmono, hinf, hlt, hcofm⟩ := exists_cardinal_sequence μ (aleph0_lt_of_singular hμ)
  have hP := mk_pairs_le hω hpow
  obtain ⟨ι⟩ : Nonempty (Test μ × Ground μ ↪ Ground μ) := by
    rw [← Cardinal.le_def, mk_ground]
    exact hP
  choose δ hub hleast hcof hJ using fun t : Test μ => test_sup hμ t
  have hwf : WellFounded (InvImage (· < ·) ι : Test μ × Ground μ → Test μ × Ground μ → Prop) :=
    InvImage.wf ι wellFounded_lt
  -- the members chosen before stage `p` which have the same supremum
  let prevSet : (p : Test μ × Ground μ) → (∀ q, ι q < ι p → Set (Ground μ)) →
      Set (Set (Ground μ)) :=
    fun p prev => {B | (∃ q, ∃ h : ι q < ι p, B = prev q h) ∧ IsMember m (δ p.1) B}
  have hprev : ∀ p prev, #(prevSet p prev) ≤ μ := by
    intro p prev
    have h1 : #{q | ι q < ι p} ≤ μ :=
      (mk_le_of_injective (f := fun q : {q | ι q < ι p} => (⟨ι q.1, q.2⟩ : Iio (ι p)))
        fun a b hab => Subtype.ext (ι.injective (congrArg Subtype.val hab))).trans
        (mk_Iio_ground _)
    have h2 : prevSet p prev ⊆ range fun q : {q | ι q < ι p} => prev q.1 q.2 := by
      rintro B ⟨⟨q, h, rfl⟩, -⟩
      exact ⟨⟨q, h⟩, rfl⟩
    exact (mk_le_mk_of_subset h2).trans (mk_range_le.trans h1)
  have step : ∀ p prev, ∃ A ⊆ range p.1.1, IsMember m (δ p.1) A ∧
      ∀ B ∈ prevSet p prev, #(A ∩ B : Set (Ground μ)) < μ := fun p prev =>
    exists_member hμ hmono hinf hlt hcofm p.1 (δ p.1) (hub _) (hcof _) (hJ _)
      (prevSet p prev) (hprev p prev) fun B hB => hB.2
  let A : Test μ × Ground μ → Set (Ground μ) :=
    hwf.fix fun p prev => (step p prev).choose
  have hA : ∀ p, A p ⊆ range p.1.1 ∧ IsMember m (δ p.1) (A p) ∧
      ∀ q, ι q < ι p → IsMember m (δ p.1) (A q) → #(A p ∩ A q : Set (Ground μ)) < μ := by
    intro p
    have he : A p = (step p fun q _ => A q).choose :=
      hwf.fix_eq (fun p prev => (step p prev).choose) p
    obtain ⟨h1, h2, h3⟩ := (step p fun q _ => A q).choose_spec
    rw [← he] at h1 h2 h3
    exact ⟨h1, h2, fun q hq hm => h3 _ ⟨⟨q, hq, rfl⟩, hm⟩⟩
  have hdiff : ∀ p q, δ q.1 < δ p.1 → #(A p ∩ A q : Set (Ground μ)) < μ := by
    intro p q h
    exact (mk_le_mk_of_subset (inter_subset_inter_right _ (hA q).2.1.lt)).trans_lt
      ((hA p).2.1.seg _ h)
  have had : ∀ p q, ι q < ι p → #(A p ∩ A q : Set (Ground μ)) < μ := by
    intro p q h
    rcases lt_trichotomy (δ q.1) (δ p.1) with hd | hd | hd
    · exact hdiff p q hd
    · exact (hA p).2.2 q h (hd ▸ (hA q).2.1)
    · rw [inter_comm]
      exact hdiff q p hd
  have had' : ∀ p q, p ≠ q → #(A p ∩ A q : Set (Ground μ)) < μ := by
    intro p q h
    rcases lt_trichotomy (ι q) (ι p) with h' | h' | h'
    · exact had p q h'
    · exact absurd (ι.injective h').symm h
    · rw [inter_comm]
      exact had q p h'
  have hinj : Function.Injective A := by
    intro p q hpq
    by_contra h
    have := had' p q h
    rw [hpq, inter_self, (hA q).2.1.card] at this
    exact this.false
  refine ⟨range A, ⟨?_, ?_⟩, ?_, fun Y hY => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (hA p).2.1.card
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    exact had' p q fun hpq => h (hpq ▸ rfl)
  · rintro _ ⟨p, rfl⟩
    exact subsetOrderType_eq_ord μ _ (hA p).2.1.card fun x hx =>
      (hA p).2.1.seg x ((hA p).2.1.lt hx)
  · obtain ⟨t, ht⟩ := exists_test Y hY
    refine le_antisymm ?_ ?_
    · have h : {B | B ∈ range A ∧ B ⊆ Y} ⊆ range A := fun B hB => hB.1
      exact (mk_le_mk_of_subset h).trans (mk_range_le.trans hP)
    · rw [← mk_ground (μ := μ)]
      refine mk_le_of_injective (f := fun η : Ground μ =>
        (⟨A (t, η), mem_range_self _, (hA (t, η)).1.trans ht⟩ :
          {B : Set (Ground μ) // B ∈ range A ∧ B ⊆ Y})) fun a b hab => ?_
      exact (Prod.ext_iff.1 (hinj (congrArg Subtype.val hab))).2

lemma card_lt_ordinalThreshold {γ : Ordinal.{0}} (hμ : ℵ₀ ≤ μ) (hγ : γ < ordinalThreshold μ) :
    γ.card ≤ μ := by
  refine (card_le_card hγ.le).trans ?_
  rw [ordinalThreshold, card_mul, card_ord, card_ord]
  exact mul_le_of_le hμ le_rfl (cof_ord_le μ)

lemma lt_ord_succ_of_lt_ordinalThreshold {γ : Ordinal.{0}} (hμ : ℵ₀ ≤ μ)
    (hγ : γ < ordinalThreshold μ) : γ < (succ μ).ord :=
  lt_ord.2 (lt_succ_iff.2 (card_lt_ordinalThreshold hμ hγ))

/-- To find a set of order type `γ` it suffices to find one of order type at least `γ`. -/
lemma exists_subset_of_le {F : Set (Set (Ground μ))} (hF : ∀ B ∈ F, #B = μ) {γ : Ordinal.{0}}
    (C : Set (Ground μ)) (hC : γ ≤ subsetOrderType C)
    (h : ∀ B ∈ F, μ ≤ #(B \ C : Set (Ground μ))) :
    ∃ Y : Set (Ground μ), subsetOrderType Y = γ ∧
      ∀ B ∈ F, #(B \ Y : Set (Ground μ)) = μ := by
  obtain ⟨f, hf, hfC⟩ := exists_strictMono_of_le_type (α := γ.ToType) C
    (by rwa [type_toType])
  refine ⟨range f, by rw [subsetOrderType_range f hf, type_toType], fun B hB => ?_⟩
  refine le_antisymm ((mk_le_mk_of_subset sdiff_subset).trans (hF B hB).le) ?_
  exact (h B hB).trans (mk_le_mk_of_subset
    (sdiff_subset_sdiff_right (range_subset_iff.2 hfC)))

/-- **Theorem 1, part 2.** No hypothesis on `2 ^ μ` is needed. -/
theorem exists_set_avoiding (hμ : μ.IsSingular) (F : Set (Set (Ground μ)))
    (hF : IsAlmostDisjointFamily μ F) (γ : Ordinal.{0}) (hγ : γ < ordinalThreshold μ) :
    ∃ Y : Set (Ground μ), subsetOrderType Y = γ ∧
      ∀ B ∈ F, #(B \ Y : Set (Ground μ)) = μ := by
  classical
  have hω := hμ.aleph0_le
  have hγ' := lt_ord_succ_of_lt_ordinalThreshold hω hγ
  have htail : ∀ C : Set (Ground μ), #C = succ μ → γ ≤ subsetOrderType C := by
    intro C hC
    refine hγ'.le.trans ?_
    rw [ord_le, card_subsetOrderType, hC]
  have hsplit : ∀ B ∈ F, ∀ C : Set (Ground μ), #(B ∩ C : Set (Ground μ)) < μ →
      μ ≤ #(B \ C : Set (Ground μ)) := by
    intro B hB C h
    by_contra h'
    have := mk_union_lt hω h (lt_of_not_ge h')
    rw [inter_union_sdiff, hF.1 B hB] at this
    exact this.false
  by_cases hsmall : γ < μ.ord
  · obtain ⟨f, hf, -⟩ := exists_strictMono_of_le_type (α := γ.ToType) (univ : Set (Ground μ))
      (by
        rw [type_toType]
        exact htail _ (by rw [mk_univ, mk_ground]))
    refine ⟨range f, by rw [subsetOrderType_range f hf, type_toType], fun B hB => ?_⟩
    refine le_antisymm ((mk_le_mk_of_subset sdiff_subset).trans (hF.1 B hB).le)
      (hsplit B hB _ ?_)
    refine (mk_le_mk_of_subset inter_subset_right).trans_lt (mk_range_le.trans_lt ?_)
    rw [mk_toType]
    exact lt_ord.1 hsmall
  by_cases hbounded : ∃ β : Ground μ, ∀ B ∈ F, #(B ∩ Ici β : Set (Ground μ)) < μ
  · obtain ⟨β, hβ⟩ := hbounded
    refine exists_subset_of_le hF.1 (Ici β) (htail _ ?_) fun B hB => hsplit B hB _ (hβ B hB)
    refine le_antisymm ((mk_set_le _).trans mk_ground.le) (succ_le_of_lt (lt_of_not_ge fun h => ?_))
    have h1 := (mk_union_le (Iio β) (Ici β)).trans (add_le_of_le hω (mk_Iio_ground β) h)
    rw [Iio_union_Ici, mk_univ, mk_ground] at h1
    exact (lt_succ μ).not_ge h1
  push Not at hbounded
  obtain ⟨ρ, hρ, hγρ⟩ := (lt_mul_iff_of_isSuccLimit
    (isSuccLimit_ord (aleph0_le_cof_of_singular hμ))).1 hγ
  have hρc : #ρ.ToType < μ.ord.cof := by
    rw [mk_toType]
    exact lt_ord.1 hρ
  have hwf : WellFounded ((· < ·) : ρ.ToType → ρ.ToType → Prop) := wellFounded_lt
  have step : ∀ j : ρ.ToType, ∀ prev : ∀ k, k < j → F, ∃ B : F,
      ∃ β : Ground μ, (∀ k, ∀ h : k < j, ∀ x ∈ (prev k h).1, x < β) ∧
        μ ≤ #(B.1 ∩ Ici β : Set (Ground μ)) := by
    intro j prev
    have hU : #(⋃ k : Iio j, (prev k.1 k.2).1 : Set (Ground μ)) ≤ μ := by
      refine (mk_iUnion_le _).trans (mul_le_of_le hω ?_
        (ciSup_le' fun k => (hF.1 _ (prev k.1 k.2).2).le))
      exact (mk_set_le _).trans (hρc.le.trans (cof_ord_le μ))
    obtain ⟨β, hβ⟩ := exists_gt_of_card_le hω _ hU
    obtain ⟨B, hB, hBβ⟩ := hbounded β
    exact ⟨⟨B, hB⟩, β, fun k h x hx => hβ x (mem_iUnion.2 ⟨⟨k, h⟩, hx⟩), hBβ⟩
  let B : ρ.ToType → F := hwf.fix fun j prev => (step j prev).choose
  have hB : ∀ j, ∃ β : Ground μ, (∀ k < j, ∀ x ∈ (B k).1, x < β) ∧
      μ ≤ #((B j).1 ∩ Ici β : Set (Ground μ)) := by
    intro j
    have he : B j = (step j fun k _ => B k).choose :=
      hwf.fix_eq (fun j prev => (step j prev).choose) j
    rw [he]
    exact (step j fun k _ => B k).choose_spec
  choose β hβ hβcard using hB
  choose g hg hgmem using fun j => exists_strictMono_toType μ _ (hβcard j)
  -- split `μ` into two halves
  obtain ⟨e⟩ : Nonempty (μ.ord.ToType ⊕ μ.ord.ToType ≃ μ.ord.ToType) := by
    rw [← Cardinal.eq, mk_sum, Cardinal.lift_id, mk_ord_toType, add_eq_self hω]
  have hhalf : ∀ f : μ.ord.ToType → μ.ord.ToType ⊕ μ.ord.ToType, Function.Injective f →
      #(range (e ∘ f)) = μ := fun f hf => by
    rw [mk_range_eq _ (e.injective.comp hf), mk_ord_toType]
  obtain ⟨φ, hφ, hφmem⟩ := exists_strictMono_toType μ (range (e ∘ Sum.inl))
    (hhalf _ Sum.inl_injective).ge
  let G : Lex (ρ.ToType × μ.ord.ToType) → Ground μ :=
    fun x => g (ofLex x).1 (φ (ofLex x).2)
  have hcross : ∀ k j : ρ.ToType, k < j → ∀ a, ∀ x ∈ (B k).1, x < g j a := fun k j h a x hx =>
    (hβ j k h x hx).trans_le (hgmem j a).2
  have hG : StrictMono G := by
    intro x y hxy
    rcases Prod.Lex.lt_iff.1 hxy with h | ⟨h1, h2⟩
    · exact hcross _ _ h _ _ (hgmem _ _).1
    · simp only [G, h1]
      exact hg _ (hφ h2)
  refine exists_subset_of_le hF.1 (range G) ?_ fun B' hB' => ?_
  · rw [subsetOrderType_range G hG]
    have h : Ordinal.type (α := Lex (ρ.ToType × μ.ord.ToType)) (· < ·) =
        Ordinal.type (α := μ.ord.ToType) (· < ·) * Ordinal.type (α := ρ.ToType) (· < ·) :=
      type_prod_lex _ _
    rw [h, type_toType, type_toType]
    exact hγρ.le
  by_cases hmem : ∃ j, (B j).1 = B'
  · obtain ⟨j, rfl⟩ := hmem
    have hsub : g j '' range (e ∘ Sum.inr) ⊆ (B j).1 \ range G := by
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨(hgmem j _).1, ?_⟩
      rintro ⟨x, hx⟩
      rcases lt_trichotomy (ofLex x).1 j with h | h | h
      · exact (hcross _ _ h _ _ (hgmem _ _).1).ne hx
      · simp only [G, h] at hx
        obtain ⟨a, ha⟩ := hφmem (ofLex x).2
        have := (hg j).injective hx
        rw [← ha] at this
        exact Sum.inl_ne_inr (e.injective this)
      · exact (hcross _ _ h _ _ (hgmem j _).1).ne' hx
    refine le_trans ?_ (mk_le_mk_of_subset hsub)
    rw [mk_image_eq (hg j).injective, hhalf _ Sum.inr_injective]
  · refine hsplit B' hB' _ ?_
    have hsub : B' ∩ range G ⊆ ⋃ j ∈ (univ : Set ρ.ToType), B' ∩ (B j).1 := by
      rintro _ ⟨hx, x, rfl⟩
      exact mem_iUnion₂.2 ⟨(ofLex x).1, mem_univ _, hx, (hgmem _ _).1⟩
    refine (mk_le_mk_of_subset hsub).trans_lt (mk_biUnion_lt_of_lt_cof hω _ _
      (by rwa [mk_univ]) fun j _ => ?_)
    exact hF.2 B' hB' _ (B j).2 fun h => hmem ⟨j, h.symm⟩

/-- **Theorem 1**: the sharp ordinal threshold. -/
theorem sharp_ordinal_threshold :
    ∀ μ : Cardinal.{0}, μ.IsSingular →
      ((2 : Cardinal.{0}) ^ μ = Order.succ μ →
        ∃ F : Set (Set (Ground μ)), IsAlmostDisjointFamily μ F ∧
          (∀ A ∈ F, subsetOrderType A = μ.ord) ∧
          ∀ Y : Set (Ground μ), ordinalThreshold μ ≤ subsetOrderType Y →
            Cardinal.mk {A : Set (Ground μ) // A ∈ F ∧ A ⊆ Y} = Order.succ μ) ∧
      (∀ F : Set (Set (Ground μ)), IsAlmostDisjointFamily μ F →
        ∀ γ : Ordinal.{0}, γ < ordinalThreshold μ →
          ∃ Y : Set (Ground μ), subsetOrderType Y = γ ∧
            ∀ B ∈ F, Cardinal.mk (B \ Y : Set (Ground μ)) = μ) :=
  fun _ hμ => ⟨exists_family hμ, exists_set_avoiding hμ⟩

/-- The containment property `Φ(μ)`: on every set of size `μ⁺` there is an almost
disjoint family of sets of size `μ` with a member inside every subset of full size. -/
def Containment (μ : Cardinal.{0}) : Prop :=
  ∀ S : Type, #S = succ μ → ∃ F : Set (Set S), (∀ A ∈ F, #A = μ) ∧
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B : Set S) < μ) ∧
    ∀ Y : Set S, #Y = succ μ → ∃ A ∈ F, A ⊆ Y

/-- **Problem 37(A).** For singular `μ`, `2 ^ μ = μ⁺` implies `Φ(μ)`. -/
theorem containment_of_two_power (hμ : μ.IsSingular) (hpow : (2 : Cardinal) ^ μ = succ μ) :
    Containment μ := by
  intro S hS
  have hω := hμ.aleph0_le
  obtain ⟨F, hF, -, hcount⟩ := exists_family hμ hpow
  obtain ⟨e⟩ : Nonempty (S ≃ Ground μ) := by
    rw [← Cardinal.eq, hS, mk_ground]
  refine ⟨(fun A => e ⁻¹' A) '' F, ?_, ?_, fun Y hY => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    rw [mk_preimage_equiv, hF.1 A hA]
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ h
    rw [← preimage_inter, mk_preimage_equiv]
    exact hF.2 A hA B hB fun he => h (he ▸ rfl)
  · have hthr : ordinalThreshold μ ≤ subsetOrderType (e '' Y) := by
      have h1 : ordinalThreshold μ < (succ μ).ord := by
        rw [lt_ord, lt_succ_iff, ordinalThreshold, card_mul, card_ord, card_ord]
        exact mul_le_of_le hω le_rfl (cof_ord_le μ)
      refine h1.le.trans ?_
      rw [ord_le, card_subsetOrderType, mk_image_eq e.injective, hY]
    have hne : #{A : Set (Ground μ) // A ∈ F ∧ A ⊆ e '' Y} ≠ 0 := by
      rw [hcount _ hthr]
      exact (succ_pos μ).ne'
    obtain ⟨⟨A, hA, hAY⟩⟩ := mk_ne_zero_iff.1 hne
    refine ⟨_, ⟨A, hA, rfl⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hAY hx
    exact e.injective hxy ▸ hy

/-- Problem 37(A) as posed: `2 ^ ℵ_ω = ℵ_{ω+1}` implies `Φ(ℵ_ω)`. -/
theorem containment_aleph_omega0
    (hpow : (2 : Cardinal.{0}) ^ (ℵ_ ω : Cardinal.{0}) = ℵ_ (ω + 1)) :
    Containment (ℵ_ ω) := by
  refine containment_of_two_power (isSingular_aleph_iff.2 ⟨isSuccLimit_omega0, ?_⟩)
    (by rwa [succ_aleph])
  rw [cof_omega0, ← aleph_zero, aleph_lt_aleph]
  exact omega0_pos

end Theorem1

/-! ## Theorem 2: countable cofinality -/

section Theorem2

variable {μ : Cardinal.{0}}

/-- The first `n` values of a sequence. -/
def pre {M : Type} (f : ℕ → M) (n : ℕ) : List M := (List.range n).map f

@[simp] lemma length_pre {M : Type} (f : ℕ → M) (n : ℕ) : (pre f n).length = n := by
  simp [pre]

lemma take_pre {M : Type} (f : ℕ → M) {n k : ℕ} (h : n ≤ k) : (pre f k).take n = pre f n := by
  simp [pre, ← List.map_take, List.take_range, min_eq_left h]

lemma pre_eq_of_prefix {M : Type} {f : ℕ → M} {s t : List M} (h : t <+: s)
    (hs : pre f s.length = s) : pre f t.length = t := by
  conv_rhs => rw [List.prefix_iff_eq_take.1 h, ← hs]
  exact (take_pre f h.length_le).symm

/-- Neither list is an initial segment of the other. -/
def Inc {M : Type} (s t : List M) : Prop := ¬ s <+: t ∧ ¬ t <+: s

lemma Inc.symm {M : Type} {s t : List M} (h : Inc s t) : Inc t s := And.symm h

lemma Inc.mono_right {M : Type} {s t t' : List M} (h : Inc s t) (ht : t <+: t') : Inc s t' := by
  refine ⟨fun hs => ?_, fun hs => h.2 (ht.trans hs)⟩
  rcases List.prefix_or_prefix_of_prefix hs ht with h' | h'
  exacts [h.1 h', h.2 h']

lemma inc_of_length_eq {M : Type} {s t : List M} (h : s.length = t.length) (hne : s ≠ t) :
    Inc s t :=
  ⟨fun h' => hne (h'.eq_of_length h), fun h' => hne (h'.eq_of_length h.symm).symm⟩

/-- The tree counting argument.  Label the points of the ground set by sequences `d x`.
If `Y` has size `μ⁺`, then at least `2 ^ μ` sequences `f` have every finite prefix
shared by the labels of `μ⁺` points of `Y`. -/
lemma two_power_le_branches {M : Type} (hM : #M = μ) (hμ : ℵ₀ ≤ μ)
    (hpow : μ ^ ℵ₀ = 2 ^ μ) (d : Ground μ ↪ (ℕ → M)) (Y : Set (Ground μ))
    (hY : #Y = succ μ) :
    2 ^ μ ≤ #{f : ℕ → M | ∀ n,
      succ μ ≤ #(Y ∩ {x | pre (d x) (pre f n).length = pre f n} : Set (Ground μ))} := by
  classical
  set N : List M → Set (Ground μ) := fun s => {x | pre (d x) s.length = s} with hN
  set T : Set (List M) := {s | succ μ ≤ #(Y ∩ N s : Set (Ground μ))} with hT
  change 2 ^ μ ≤ #{f : ℕ → M | ∀ n, pre f n ∈ T}
  have hMne : Nonempty M := by
    rw [← mk_ne_zero_iff, hM]
    exact (aleph0_pos.trans_le hμ).ne'
  have : Infinite M := by rwa [infinite_iff, hM]
  have hL : #(List M) = μ := by rw [mk_list_eq_mk, hM]
  have hclosed : ∀ s t : List M, t <+: s → s ∈ T → t ∈ T := by
    intro s t h hs
    exact le_trans hs (mk_le_mk_of_subset
      (inter_subset_inter_right _ fun x hx => pre_eq_of_prefix h hx))
  set Y' : Set (Ground μ) := {x | x ∈ Y ∧ ∀ n, pre (d x) n ∈ T} with hY'
  have hbad : #(Y \ Y' : Set (Ground μ)) ≤ μ := by
    have hsub : Y \ Y' ⊆ ⋃ s ∈ Tᶜ, Y ∩ N s := by
      rintro x ⟨hxY, hx⟩
      obtain ⟨n, hn⟩ : ∃ n, pre (d x) n ∉ T := by
        by_contra h
        push Not at h
        exact hx ⟨hxY, h⟩
      exact mem_iUnion₂.2 ⟨_, hn, hxY, by simp [hN]⟩
    refine (mk_le_mk_of_subset hsub).trans ((mk_biUnion_le _ _).trans
      (mul_le_of_le hμ ((mk_set_le _).trans hL.le) (ciSup_le' fun s => ?_)))
    exact lt_succ_iff.1 (lt_of_not_ge s.2)
  have hgood : ∀ s ∈ T, succ μ ≤ #(Y' ∩ N s : Set (Ground μ)) := by
    intro s hs
    refine succ_le_of_lt (lt_of_not_ge fun h => ?_)
    have hsub : Y ∩ N s ⊆ (Y' ∩ N s) ∪ (Y \ Y') := by
      rintro x ⟨hxY, hxN⟩
      by_cases hx : x ∈ Y'
      exacts [Or.inl ⟨hx, hxN⟩, Or.inr ⟨hxY, hx⟩]
    have h1 := (mk_le_mk_of_subset hsub).trans
      ((mk_union_le _ _).trans (add_le_of_le hμ h hbad))
    exact (lt_succ μ).not_ge (le_trans hs h1)
  -- every node splits
  have hsplit : ∀ s : T, ∃ a b : T, s.1 <+: a.1 ∧ s.1 <+: b.1 ∧
      s.1.length < a.1.length ∧ s.1.length < b.1.length ∧ Inc a.1 b.1 := by
    rintro ⟨s, hs⟩
    have h1 : 1 < #(Y' ∩ N s : Set (Ground μ)) :=
      (one_lt_aleph0.trans_le (hμ.trans (le_succ μ))).trans_le (hgood s hs)
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := one_lt_iff_nontrivial.1 h1
    have hne : d x ≠ d y := fun h => hxy (Subtype.ext (d.injective h))
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    set n := max (k + 1) (s.length + 1) with hn
    have hk' : k < n := by omega
    have hs' : s.length < n := by omega
    have hpre : ∀ z : Ground μ, z ∈ N s → s <+: pre (d z) n := by
      intro z hz
      rw [show s = (pre (d z) n).take s.length by rw [take_pre _ hs'.le]; exact hz.symm]
      exact List.take_prefix _ _
    refine ⟨⟨pre (d x) n, hx.1.2 n⟩, ⟨pre (d y) n, hy.1.2 n⟩, hpre x hx.2, hpre y hy.2,
      by simpa using hs', by simpa using hs', inc_of_length_eq (by simp) fun h => hk ?_⟩
    exact List.map_inj_left.1 h k (List.mem_range.2 hk')
  choose a b ha hb hal hbl hab using hsplit
  have hincs : ∀ s : T, ∃ v : ℕ → T, (∀ n, s.1 <+: (v n).1) ∧
      (∀ n, s.1.length < (v n).1.length) ∧ ∀ n k, n ≠ k → Inc (v n).1 (v k).1 := by
    intro s
    set w : ℕ → T := fun n => Nat.rec s (fun _ t => b t) n with hw
    have hwmono : ∀ n k, n ≤ k → (w n).1 <+: (w k).1 := by
      intro n k h
      induction h with
      | refl => exact List.prefix_rfl
      | step _ ih => exact ih.trans (hb _)
    have hlt : ∀ n k, n < k → Inc (a (w n)).1 (a (w k)).1 := fun n k h =>
      (hab (w n)).mono_right ((hwmono (n + 1) k h).trans (ha _))
    refine ⟨fun n => a (w n), fun n => (hwmono 0 n n.zero_le).trans (ha _),
      fun n => ((hwmono 0 n n.zero_le).length_le).trans_lt (hal _), fun n k h => ?_⟩
    rcases Nat.lt_or_gt_of_ne h with h | h
    exacts [hlt n k h, (hlt k n h).symm]
  -- the least bound on the level sizes
  set C : List M → ℕ → Set (List M) :=
    fun u n => {t | t ∈ T ∧ u <+: t ∧ t.length = u.length + n} with hC
  set K : Set Cardinal.{0} := {κ | ∃ u ∈ T, ∀ n, #(C u n) < κ} with hK
  have hnil : [] ∈ T := by
    have : N [] = Set.univ := by
      ext x
      simp [hN, pre]
    change succ μ ≤ #(Y ∩ N [] : Set (Ground μ))
    rw [this, Set.inter_univ, hY]
  have hKne : K.Nonempty := ⟨succ μ, [], hnil, fun n =>
    lt_succ_iff.2 ((mk_set_le _).trans hL.le)⟩
  obtain ⟨u, hu, hulev⟩ := csInf_mem hKne
  have hbig : ∀ v ∈ T, ∀ n, ∃ j, #(C u n) ≤ #(C v j) := by
    intro v hv n
    by_contra h
    push Not at h
    have h1 : sInf K ≤ #(C u n) := csInf_le' ⟨v, hv, h⟩
    exact (hulev n).not_ge h1
  set V := Σ n, C u n with hV
  have hVμ : #V ≤ μ := by
    rw [hV, mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans (mul_le_of_le hμ (mk_nat.le.trans hμ) ?_)
    exact ciSup_le' fun n => (mk_set_le _).trans hL.le
  have hpowV : #(ℕ → V) = #V ^ ℵ₀ := by rw [← mk_nat, power_def]
  -- `#V ^ ℵ₀` branches
  have hlower : #V ^ ℵ₀ ≤ #{f : ℕ → M | ∀ n, pre f n ∈ T} := by
    have hext : ∀ s : T, ∃ x : V → T, (∀ p, s.1 <+: (x p).1) ∧
        (∀ p, s.1.length < (x p).1.length) ∧ ∀ p q, p ≠ q → Inc (x p).1 (x q).1 := by
      intro s
      obtain ⟨v, hv1, hv2, hv3⟩ := hincs s
      choose j hj using fun n => hbig (v n).1 (v n).2 n
      let em : ∀ n, C u n ↪ C (v n).1 (j n) := fun n => ((Cardinal.le_def _ _).1 (hj n)).some
      refine ⟨fun p => ⟨(em p.1 p.2).1, (em p.1 p.2).2.1⟩,
        fun p => (hv1 p.1).trans (em p.1 p.2).2.2.1,
        fun p => (hv2 p.1).trans_le (em p.1 p.2).2.2.1.length_le, ?_⟩
      rintro ⟨n, c⟩ ⟨k, c'⟩ hpq
      change Inc (em n c).1 (em k c').1
      by_cases h : n = k
      · subst h
        refine inc_of_length_eq (by rw [(em n c).2.2.2, (em n c').2.2.2]) fun he => hpq ?_
        rw [(em n).injective (Subtype.ext he)]
      · exact ((((hv3 n k h).mono_right (em k c').2.2.1).symm).mono_right
          (em n c).2.2.1).symm
    choose x hx1 hx2 hx3 using hext
    set sq : (ℕ → V) → ℕ → T := fun g n => Nat.rec ⟨[], hnil⟩ (fun i t => x t (g i)) n with hsq
    have hmono : ∀ g n k, n ≤ k → (sq g n).1 <+: (sq g k).1 := by
      intro g n k h
      induction h with
      | refl => exact List.prefix_rfl
      | step _ ih => exact ih.trans (hx1 _ _)
    have hlen : ∀ g n, n ≤ (sq g n).1.length := by
      intro g n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hx2 _ _))
    set br : (ℕ → V) → ℕ → M :=
      fun g k => (sq g (k + 1)).1[k]'(Nat.lt_of_succ_le (hlen g (k + 1))) with hbr
    have hbrpre : ∀ g n, pre (br g) (sq g n).1.length = (sq g n).1 := by
      intro g n
      refine List.ext_getElem (length_pre _ _) fun k h1 h2 => ?_
      simp only [pre, List.getElem_map, List.getElem_range, hbr]
      rcases le_total (k + 1) n with h | h
      · exact (hmono g _ _ h).getElem _
      · exact ((hmono g _ _ h).getElem h2).symm
    have hbrT : ∀ g n, pre (br g) n ∈ T := by
      intro g n
      refine hclosed (sq g n).1 _ ?_ (sq g n).2
      rw [← hbrpre g n, ← take_pre (br g) (hlen g n)]
      exact List.take_prefix _ _
    rw [← hpowV]
    refine mk_le_of_injective (f := fun g => (⟨br g, hbrT g⟩ :
      {f : ℕ → M | ∀ n, pre f n ∈ T})) fun g g' hgg => ?_
    have he : br g = br g' := congrArg Subtype.val hgg
    by_contra hne
    have hex : ∃ n, g n ≠ g' n := Function.ne_iff.1 hne
    have heq : sq g (Nat.find hex) = sq g' (Nat.find hex) := by
      have : ∀ n ≤ Nat.find hex, sq g n = sq g' n := by
        intro n
        induction n with
        | zero => intro; rfl
        | succ n ih =>
          intro hn
          have h1 : g n = g' n := not_not.1 (Nat.find_min hex hn)
          change x (sq g n) (g n) = x (sq g' n) (g' n)
          rw [ih (Nat.le_of_succ_le hn), h1]
      exact this _ le_rfl
    have hinc : Inc (sq g (Nat.find hex + 1)).1 (sq g' (Nat.find hex + 1)).1 := by
      change Inc (x (sq g (Nat.find hex)) (g (Nat.find hex))).1
        (x (sq g' (Nat.find hex)) (g' (Nat.find hex))).1
      rw [← heq]
      exact hx3 _ _ _ (Nat.find_spec hex)
    have h1 := hbrpre g (Nat.find hex + 1)
    have h2 := hbrpre g' (Nat.find hex + 1)
    rw [← he] at h2
    have key : ∀ i j : ℕ, i ≤ j → pre (br g) i <+: pre (br g) j := fun i j h => by
      rw [← take_pre (br g) h]
      exact List.take_prefix _ _
    rcases le_total (sq g (Nat.find hex + 1)).1.length
      (sq g' (Nat.find hex + 1)).1.length with h | h
    · exact hinc.1 (h1 ▸ h2 ▸ key _ _ h)
    · exact hinc.2 (h1 ▸ h2 ▸ key _ _ h)
  -- `μ⁺` branches pass through `u`
  have hupper : succ μ ≤ #V ^ ℵ₀ := by
    refine (hgood u hu).trans (hpowV ▸ ?_)
    have hmem : ∀ z : (Y' ∩ N u : Set (Ground μ)), ∀ n,
        pre (d z.1) (u.length + n) ∈ C u n := by
      intro z n
      refine ⟨z.2.1.2 _, ?_, length_pre _ _⟩
      have h : (pre (d z.1) (u.length + n)).take u.length = u := by
        rw [take_pre _ (Nat.le_add_right _ _)]
        exact z.2.2
      conv_lhs => rw [← h]
      exact List.take_prefix _ _
    refine mk_le_of_injective (f := fun z : (Y' ∩ N u : Set (Ground μ)) =>
      fun n => (⟨n, _, hmem z n⟩ : V)) fun z z' h => ?_
    refine Subtype.ext (d.injective (funext fun k => ?_))
    have h1 := congrArg (fun p : V => (p.2.1 : List M)) (congrFun h (k + 1))
    exact List.map_inj_left.1 h1 k (List.mem_range.2 (by omega))
  refine le_trans ?_ hlower
  rw [← hpow]
  have h1 : μ ≤ #V ^ ℵ₀ := (le_succ μ).trans hupper
  refine (power_le_power_right h1).trans ?_
  rw [← power_mul, aleph0_mul_aleph0]

/-- A cofinal `ω`-sequence of infinite cardinals. -/
lemma exists_nat_sequence (hμ : ℵ₀ < μ) (hcf : μ.ord.cof = ℵ₀) :
    ∃ m : ℕ → Cardinal.{0}, (∀ n, ℵ₀ ≤ m n) ∧ (∀ n, m n < μ) ∧ ∀ κ < μ, ∃ n, κ ≤ m n := by
  obtain ⟨m, hmono, hinf, hlt, hcofm⟩ := exists_cardinal_sequence μ hμ
  obtain ⟨e⟩ : Nonempty (((· < ·) : ℕ → ℕ → Prop) ≃r ((· < ·) : Idx μ → Idx μ → Prop)) := by
    rw [← Ordinal.type_eq, type_nat_lt, type_toType, hcf, ord_aleph0]
  refine ⟨fun n => m (e n), fun _ => hinf _, fun _ => hlt _, fun κ hκ => ?_⟩
  obtain ⟨i, hi⟩ := hcofm κ hκ
  exact ⟨e.symm i, by simpa using hi⟩

/-- **Theorem 2.** -/
theorem countable_cofinality_family (hμ : ℵ₀ < μ) (hcf : μ.ord.cof = ℵ₀)
    (hpow : μ ^ ℵ₀ = 2 ^ μ) :
    ∃ F : Set (Set (Ground μ)), IsAlmostDisjointFamily μ F ∧
      ∀ Y : Set (Ground μ), #Y = succ μ →
        2 ^ μ ≤ #{A : Set (Ground μ) // A ∈ F ∧ A ⊆ Y} := by
  classical
  have hω := hμ.le
  obtain ⟨m, hinf, hlt, hcofm⟩ := exists_nat_sequence hμ hcf
  set M := μ.ord.ToType with hMdef
  have hM : #M = μ := mk_ord_toType _
  have hsucc : succ μ ≤ 2 ^ μ := succ_le_of_lt (cantor μ)
  have hχ : ℵ₀ ≤ (2 : Cardinal) ^ μ := hω.trans (cantor μ).le
  have hseq : #(ℕ → M) = 2 ^ μ := by rw [← hpow, ← hM, ← mk_nat, power_def]
  obtain ⟨d⟩ : Nonempty (Ground μ ↪ (ℕ → M)) := by
    rw [← Cardinal.le_def, mk_ground, hseq]
    exact hsucc
  set N : List M → Set (Ground μ) := fun s => {x | pre (d x) s.length = s} with hN
  set P : Set (Ground μ) → Set (ℕ → M) :=
    fun X => {f | ∀ n, μ ≤ #(X ∩ N (pre f n) : Set (Ground μ))} with hP
  set Tst := {X : Set (Ground μ) // #X = μ ∧ 2 ^ μ ≤ #(P X)} with hTst
  set W := (2 ^ μ : Cardinal).ord.ToType with hW
  have hWc : #W = 2 ^ μ := mk_ord_toType _
  have hpairs : #(Tst × W) ≤ 2 ^ μ := by
    have h1 : #Tst ≤ 2 ^ μ := by
      have h2 : #Tst ≤ #{t : Set (Ground μ) // #t ≤ μ} :=
        mk_le_of_injective (f := fun X : Tst => (⟨X.1, X.2.1.le⟩ : {t : Set (Ground μ) // #t ≤ μ}))
          fun a b h => Subtype.ext (congrArg (fun z : {t : Set (Ground μ) // #t ≤ μ} => z.1) h)
      refine h2.trans ((mk_bounded_set_le _ _).trans ?_)
      rw [mk_ground, max_eq_left (hω.trans (le_succ μ))]
      refine (power_le_power_right hsucc).trans ?_
      rw [← power_mul, mul_eq_self hω]
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, hWc]
    exact mul_le_of_le hχ h1 le_rfl
  obtain ⟨ι⟩ : Nonempty (Tst × W ↪ W) := by
    rw [← Cardinal.le_def, hWc]
    exact hpairs
  have hwf : WellFounded (InvImage (· < ·) ι : Tst × W → Tst × W → Prop) :=
    InvImage.wf ι wellFounded_lt
  -- choose distinct branches
  have step : ∀ p : Tst × W, ∀ prev : ∀ q, ι q < ι p → (ℕ → M),
      ∃ f ∈ P p.1.1, ∀ q, ∀ h : ι q < ι p, f ≠ prev q h := by
    intro p prev
    set U : Set (ℕ → M) := range fun q : {q | ι q < ι p} => prev q.1 q.2 with hU
    have hUlt : #U < 2 ^ μ := by
      refine mk_range_le.trans_lt ((mk_le_of_injective
        (f := fun q : {q | ι q < ι p} => (⟨ι q.1, q.2⟩ : Iio (ι p)))
        fun a b hab => Subtype.ext (ι.injective (congrArg Subtype.val hab))).trans_lt ?_)
      exact mk_Iio_toType _
    obtain ⟨f, hf, hfU⟩ : ∃ f ∈ P p.1.1, f ∉ U := by
      by_contra h
      push Not at h
      exact (p.1.2.2.trans (mk_le_mk_of_subset h)).not_gt hUlt
    exact ⟨f, hf, fun q h he => hfU ⟨⟨q, h⟩, he.symm⟩⟩
  let br : Tst × W → (ℕ → M) := hwf.fix fun p prev => (step p prev).choose
  have hbr : ∀ p, br p ∈ P p.1.1 ∧ ∀ q, ι q < ι p → br p ≠ br q := by
    intro p
    have he : br p = (step p fun q _ => br q).choose :=
      hwf.fix_eq (fun p prev => (step p prev).choose) p
    rw [he]
    exact (step p fun q _ => br q).choose_spec
  have hbrinj : Function.Injective br := by
    intro p q h
    rcases lt_trichotomy (ι p) (ι q) with h' | h' | h'
    · exact absurd h.symm ((hbr q).2 p h')
    · exact ι.injective h'
    · exact absurd h ((hbr p).2 q h')
  have hZ : ∀ p : Tst × W, ∀ n, ∃ Z ⊆ p.1.1 ∩ N (pre (br p) n), #Z = m n := by
    intro p n
    obtain ⟨Z, hZ, hZc⟩ := le_mk_iff_exists_subset.1 ((hlt n).le.trans ((hbr p).1 n))
    exact ⟨Z, hZ, hZc⟩
  choose Z hZsub hZc using hZ
  set A : Tst × W → Set (Ground μ) := fun p => ⋃ n, Z p n with hA
  have hAsub : ∀ p, A p ⊆ p.1.1 := fun p =>
    iUnion_subset fun n => (hZsub p n).trans inter_subset_left
  have hAcard : ∀ p, #(A p) = μ := by
    intro p
    refine le_antisymm ((mk_le_mk_of_subset (hAsub p)).trans p.1.2.1.le)
      (le_of_forall_lt fun κ hκ => ?_)
    have hsucc' : succ κ < μ := (succ_le_of_lt hκ).lt_of_ne fun h => by
      have : μ.IsRegular := by
        rcases le_or_gt ℵ₀ κ with hk | hk
        · exact h ▸ isRegular_succ hk
        · have h1 : succ κ ≤ ℵ₀ := succ_le_of_lt hk
          exact absurd (h ▸ h1) hμ.not_ge
      have h2 := this.cof_ord
      rw [hcf] at h2
      exact hμ.ne h2
    obtain ⟨n, hn⟩ := hcofm _ hsucc'
    exact (lt_succ κ).trans_le (hn.trans ((hZc p n).ge.trans
      (mk_le_mk_of_subset (subset_iUnion (Z p) n))))
  have hout : ∀ p k, #(A p \ N (pre (br p) k) : Set (Ground μ)) < μ := by
    intro p k
    have hsub : A p \ N (pre (br p) k) ⊆ ⋃ n ∈ Iio k, Z p n := by
      rintro x ⟨hxA, hxN⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hxA
      refine mem_iUnion₂.2 ⟨n, show n < k from lt_of_not_ge fun h => hxN ?_, hn⟩
      have h1 : pre (br p) k <+: pre (br p) n := by
        rw [← take_pre (br p) h]
        exact List.take_prefix _ _
      exact pre_eq_of_prefix h1 (hZsub p n hn).2
    refine (mk_le_mk_of_subset hsub).trans_lt (mk_biUnion_lt_of_lt_cof hω _ _ ?_
      fun n _ => (hZc p n).le.trans_lt (hlt n))
    rw [hcf]
    exact lt_aleph0_of_finite _
  have had : ∀ p q, p ≠ q → #(A p ∩ A q : Set (Ground μ)) < μ := by
    intro p q h
    obtain ⟨k, hk⟩ := Function.ne_iff.1 fun he => h (hbrinj he)
    have hsub : A p ∩ A q ⊆
        (A p \ N (pre (br p) (k + 1))) ∪ (A q \ N (pre (br q) (k + 1))) := by
      rintro x ⟨hxp, hxq⟩
      by_cases h1 : x ∈ N (pre (br p) (k + 1))
      · refine Or.inr ⟨hxq, fun h2 => hk ?_⟩
        simp only [hN, mem_ofPred_eq, length_pre] at h1 h2
        exact List.map_inj_left.1 (h1.symm.trans h2) k (List.mem_range.2 (by omega))
      · exact Or.inl ⟨hxp, h1⟩
    exact (mk_le_mk_of_subset hsub).trans_lt (mk_union_lt hω (hout _ _) (hout _ _))
  have hinj : Function.Injective A := by
    intro p q hpq
    by_contra h
    have := had p q h
    rw [hpq, inter_self, hAcard] at this
    exact this.false
  refine ⟨range A, ⟨?_, ?_⟩, fun Y hY => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hAcard p
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    exact had p q fun hpq => h (hpq ▸ rfl)
  -- the set of `μ` points for `Y`
  have hbranches := two_power_le_branches hM hω hpow d Y hY
  set T : Set (List M) := {s | succ μ ≤ #(Y ∩ N s : Set (Ground μ))} with hT
  have hsel : ∀ s : T, ∃ Z ⊆ Y ∩ N s.1, #Z = μ := by
    intro s
    obtain ⟨Z', h1, h2⟩ := le_mk_iff_exists_subset.1 ((le_succ μ).trans s.2)
    exact ⟨Z', h1, h2⟩
  choose S hSsub hSc using hsel
  set X : Set (Ground μ) := ⋃ s, S s with hX
  have hXY : X ⊆ Y := iUnion_subset fun s => (hSsub s).trans inter_subset_left
  have hPX : 2 ^ μ ≤ #(P X) := by
    refine hbranches.trans (mk_le_mk_of_subset fun f hf n => ?_)
    set s : T := ⟨pre f n, hf n⟩ with hs
    exact (hSc s).ge.trans (mk_le_mk_of_subset
      (subset_inter (subset_iUnion S s) ((hSsub s).trans inter_subset_right)))
  have hXc : #X = μ := by
    refine le_antisymm ?_ ?_
    · have : Infinite M := by rwa [infinite_iff, hM]
      have hTc : #T ≤ μ := (mk_set_le _).trans (by rw [mk_list_eq_mk, hM])
      exact (mk_iUnion_le _).trans (mul_le_of_le hω hTc (ciSup_le' fun s => (hSc s).le))
    · have hne : (P X).Nonempty := by
        rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
        exact ((aleph0_pos.trans_le hχ).trans_le hPX).ne'
      obtain ⟨f, hf⟩ := hne
      exact (hf 0).trans (mk_le_mk_of_subset inter_subset_left)
  rw [← hWc]
  refine mk_le_of_injective (f := fun η : W =>
    (⟨A (⟨X, hXc, hPX⟩, η), mem_range_self _, (hAsub _).trans hXY⟩ :
      {B : Set (Ground μ) // B ∈ range A ∧ B ⊆ Y})) fun a b hab => ?_
  exact (Prod.ext_iff.1 (hinj (congrArg Subtype.val hab))).2

/-- The arithmetic hypothesis of Theorem 2 follows from `2 ^ μ = μ⁺`. -/
theorem power_aleph0_of_two_power (hμ : ℵ₀ ≤ μ) (hcf : μ.ord.cof = ℵ₀)
    (hpow : (2 : Cardinal) ^ μ = succ μ) : μ ^ ℵ₀ = 2 ^ μ := by
  refine le_antisymm ?_ ?_
  · exact (power_le_power_left (aleph0_pos.trans_le hμ).ne' hμ).trans (power_self_eq hμ).le
  · rw [hpow, ← hcf]
    exact succ_le_of_lt (lt_power_cof_ord hμ)

/-- The arithmetic hypothesis of Theorem 2 holds for strong limits of countable
cofinality. -/
theorem power_aleph0_of_isStrongLimit (hμ : ℵ₀ < μ) (hcf : μ.ord.cof = ℵ₀)
    (hs : ∀ κ < μ, (2 : Cardinal) ^ κ < μ) : μ ^ ℵ₀ = 2 ^ μ := by
  refine le_antisymm ?_ ?_
  · exact (power_le_power_left (aleph0_pos.trans hμ).ne' hμ.le).trans (power_self_eq hμ.le).le
  · obtain ⟨m, -, hlt, hcofm⟩ := exists_nat_sequence hμ hcf
    have hsum : μ ≤ Cardinal.sum m := le_of_forall_lt fun κ hκ => by
      have hsucc : succ κ < μ := (succ_le_of_lt ((cantor κ))).trans_lt (hs κ hκ)
      obtain ⟨n, hn⟩ := hcofm _ hsucc
      exact (lt_succ κ).trans_le (hn.trans (le_sum m n))
    refine (power_le_power_left two_ne_zero hsum).trans ?_
    rw [power_sum, ← mk_nat, ← prod_const']
    exact prod_le_prod _ _ fun n => (hs _ (hlt n)).le

end Theorem2

/-! ### Further statements -/

section Further
open Cardinal Ordinal Order Set

open Cardinal Ordinal Order Set

/-- A small family of large sets has a system of distinct representatives. -/
lemma exists_sdr {I G : Type} {μ : Cardinal.{0}} (hI : #I ≤ μ) (C : I → Set G)
    (hC : ∀ i, μ ≤ #(C i)) : ∃ c : I → G, Function.Injective c ∧ ∀ i, c i ∈ C i := by
  classical
  obtain ⟨ι⟩ : Nonempty (I ↪ μ.ord.ToType) := by
    rw [← Cardinal.le_def, mk_ord_toType]; exact hI
  have hwf : WellFounded (InvImage (· < ·) ι : I → I → Prop) :=
    InvImage.wf ι wellFounded_lt
  have step : ∀ i : I, ∀ prev : ∀ j, ι j < ι i → G,
      ∃ x ∈ C i, ∀ j, ∀ h : ι j < ι i, x ≠ prev j h := by
    intro i prev
    set U : Set G := range fun j : {j | ι j < ι i} => prev j.1 j.2 with hU
    have hUlt : #U < μ := by
      refine mk_range_le.trans_lt ((mk_le_of_injective
        (f := fun j : {j | ι j < ι i} => (⟨ι j.1, j.2⟩ : Iio (ι i)))
        fun a b hab => Subtype.ext (ι.injective (congrArg Subtype.val hab))).trans_lt ?_)
      exact mk_Iio_toType _
    obtain ⟨x, hx, hxU⟩ : ∃ x ∈ C i, x ∉ U := by
      by_contra h
      push Not at h
      exact ((hC i).trans (mk_le_mk_of_subset h)).not_gt hUlt
    exact ⟨x, hx, fun j h he => hxU ⟨⟨j, h⟩, he.symm⟩⟩
  let c : I → G := hwf.fix fun i prev => (step i prev).choose
  have hc : ∀ i, c i ∈ C i ∧ ∀ j, ι j < ι i → c i ≠ c j := by
    intro i
    have he : c i = (step i fun j _ => c j).choose :=
      hwf.fix_eq (fun i prev => (step i prev).choose) i
    rw [he]
    exact (step i fun j _ => c j).choose_spec
  refine ⟨c, fun i j h => ?_, fun i => (hc i).1⟩
  rcases lt_trichotomy (ι i) (ι j) with h' | h' | h'
  · exact absurd h.symm ((hc j).2 i h')
  · exact ι.injective h'
  · exact absurd h ((hc i).2 j h')

/-- REVIEW.md: requiring one member in every test of type `μ · cf μ` already forces
`μ⁺` members in each test. No almost disjointness or power hypothesis. -/
theorem ordinal_multiplicity {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (F : Set (Set (Ground μ)))
    (hF : ∀ B ∈ F, #B = μ)
    (hcont : ∀ Y : Set (Ground μ), ordinalThreshold μ ≤ subsetOrderType Y → ∃ A ∈ F, A ⊆ Y)
    (Y : Set (Ground μ)) (hY : ordinalThreshold μ ≤ subsetOrderType Y) :
    succ μ ≤ #{A : Set (Ground μ) // A ∈ F ∧ A ⊆ Y} := by
  refine succ_le_of_lt (lt_of_not_ge fun hsmall => ?_)
  obtain ⟨t, ht⟩ := exists_test Y hY
  set block : Idx μ → Set (Ground μ) := fun i => range fun a => t.1 (toLex (i, a)) with hblock
  have hbc : ∀ i, #(block i) = μ := by
    intro i
    rw [hblock, mk_range_eq, mk_ord_toType]
    intro a b hab
    exact (Prod.ext_iff.1 (toLex.injective (t.2.injective hab))).2
  set S := {A : Set (Ground μ) // A ∈ F ∧ A ⊆ Y}
  have hI : #(S ⊕ (Idx μ × μ.ord.ToType)) ≤ μ := by
    rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id, mk_prod, Cardinal.lift_id,
      Cardinal.lift_id, mk_ord_toType, mk_ord_toType]
    exact add_le_of_le hμ hsmall (mul_le_of_le hμ (cof_ord_le μ) le_rfl)
  obtain ⟨c, hcinj, hc⟩ := exists_sdr hI
    (Sum.elim (fun B : S => B.1) (fun p => block p.1)) (by
      rintro (B | p)
      · exact (hF _ B.2.1).ge
      · exact (hbc _).ge)
  have hchoose : ∀ i : Idx μ, ∃ g : μ.ord.ToType → Ground μ, StrictMono g ∧
      ∀ a, g a ∈ range fun b => c (Sum.inr (i, b)) := by
    intro i
    refine exists_strictMono_toType μ _ ?_
    rw [mk_range_eq, mk_ord_toType]
    intro a b hab
    exact (Prod.ext_iff.1 (Sum.inr_injective (hcinj hab))).2
  choose g hg hgmem using hchoose
  have hin : ∀ i a, g i a ∈ block i := by
    intro i a
    obtain ⟨b, hb⟩ := hgmem i a
    rw [← hb]
    exact hc (Sum.inr (i, b))
  let G : Lex (Idx μ × μ.ord.ToType) → Ground μ := fun x => g (ofLex x).1 (ofLex x).2
  have hG : StrictMono G := by
    intro x y hxy
    rcases Prod.Lex.lt_iff.1 hxy with h | ⟨h1, h2⟩
    · obtain ⟨a, ha⟩ := hin (ofLex x).1 (ofLex x).2
      obtain ⟨b, hb⟩ := hin (ofLex y).1 (ofLex y).2
      change g (ofLex x).1 (ofLex x).2 < g (ofLex y).1 (ofLex y).2
      rw [← ha, ← hb]
      exact t.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
    · change g (ofLex x).1 (ofLex x).2 < g (ofLex y).1 (ofLex y).2
      rw [h1]
      exact hg _ h2
  obtain ⟨A, hA, hAG⟩ := hcont (range G) (by
    rw [subsetOrderType_range G hG, type_blocks])
  have hGY : range G ⊆ Y := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := hin (ofLex x).1 (ofLex x).2
    change g _ _ ∈ Y
    rw [← ha]
    exact ht (mem_range_self _)
  let B : S := ⟨A, hA, hAG.trans hGY⟩
  have hb : c (Sum.inl B) ∈ A := hc (Sum.inl B)
  obtain ⟨x, hx⟩ := hAG hb
  obtain ⟨b, hb'⟩ := hgmem (ofLex x).1 (ofLex x).2
  exact Sum.inr_ne_inl (hcinj (hb'.trans hx))

/-- REVIEW.md: containment on cardinal tests gives `μ⁺` members in each test. -/
theorem cardinal_multiplicity {S : Type} {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (F : Set (Set S))
    (hF : ∀ A ∈ F, #A = μ) (hcont : ∀ Y : Set S, #Y = succ μ → ∃ A ∈ F, A ⊆ Y)
    (Y : Set S) (hY : #Y = succ μ) : succ μ ≤ #{A : Set S // A ∈ F ∧ A ⊆ Y} := by
  have hs : ℵ₀ ≤ succ μ := hμ.trans (le_succ μ)
  obtain ⟨e⟩ : Nonempty (Y × Y ≃ Y) := by
    rw [← Cardinal.eq, mk_prod, Cardinal.lift_id, hY, mul_eq_self hs]
  have he : Function.Injective fun p => (e p).1 := Subtype.val_injective.comp e.injective
  have h : ∀ i : Y, ∃ A ∈ F, A ⊆ range fun j : Y => (e (i, j)).1 := by
    intro i
    refine hcont _ ?_
    rw [mk_range_eq _ (fun a b hab => (Prod.ext_iff.1 (he (a₁ := (i, a)) (a₂ := (i, b)) hab)).2),
      hY]
  choose A hA hAsub using h
  rw [← hY]
  refine mk_le_of_injective (f := fun i => (⟨A i, hA i, fun x hx => by
    obtain ⟨j, rfl⟩ := hAsub i hx
    exact (e (i, j)).2⟩ : {A : Set S // A ∈ F ∧ A ⊆ Y})) fun a b hab => ?_
  have hab' : A a = A b := congrArg Subtype.val hab
  have hne : (A a).Nonempty := by
    rw [← nonempty_coe_sort, ← mk_ne_zero_iff, hF _ (hA a)]
    exact (aleph0_pos.trans_le hμ).ne'
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj⟩ := hAsub a hx
  obtain ⟨k, hk⟩ := hAsub b (hab' ▸ hx)
  exact (Prod.ext_iff.1 (he (a₁ := (a, j)) (a₂ := (b, k)) (hj.trans hk.symm))).1

/-- REVIEW.md: at most `μ` members cannot give containment. -/
theorem lt_card_of_containment {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (F : Set (Set (Ground μ)))
    (hF : ∀ A ∈ F, #A = μ) (hcont : ∀ Y : Set (Ground μ), #Y = succ μ → ∃ A ∈ F, A ⊆ Y) :
    μ < #F := by
  refine lt_of_not_ge fun h => ?_
  have h1 := cardinal_multiplicity hμ F hF hcont univ (by rw [mk_univ, mk_ground])
  have h2 : #{A : Set (Ground μ) // A ∈ F ∧ A ⊆ univ} ≤ #F :=
    mk_le_mk_of_subset (s := {A | A ∈ F ∧ A ⊆ univ}) fun A hA => hA.1
  exact (lt_succ μ).not_ge (h1.trans (h2.trans h))

/-- The family of Theorem 1 has exactly `μ⁺` members in total. -/
theorem exists_family_card {μ : Cardinal.{0}} (hμ : μ.IsSingular)
    (hpow : (2 : Cardinal) ^ μ = succ μ) :
    ∃ F : Set (Set (Ground μ)), IsAlmostDisjointFamily μ F ∧ #F = succ μ ∧
      (∀ A ∈ F, subsetOrderType A = μ.ord) ∧
      ∀ Y : Set (Ground μ), ordinalThreshold μ ≤ subsetOrderType Y →
        #{A : Set (Ground μ) // A ∈ F ∧ A ⊆ Y} = succ μ := by
  obtain ⟨F, h1, h2, h3⟩ := exists_family hμ hpow
  refine ⟨F, h1, ?_, h2, h3⟩
  have h := h3 univ (by
    have hlt : ordinalThreshold μ < (succ μ).ord := by
      rw [lt_ord, lt_succ_iff, ordinalThreshold, card_mul, card_ord, card_ord]
      exact mul_le_of_le hμ.aleph0_le le_rfl (cof_ord_le μ)
    refine hlt.le.trans ?_
    rw [ord_le, card_subsetOrderType, mk_univ, mk_ground])
  rw [← h]
  exact mk_congr (Equiv.subtypeEquivRight fun A => ⟨fun hA => ⟨hA, subset_univ _⟩, And.left⟩)

/-- Section 3: every smaller order type fails even modulo fewer than `μ` points. -/
theorem exists_set_not_almost_containing {μ : Cardinal.{0}} (hμ : μ.IsSingular)
    (F : Set (Set (Ground μ))) (hF : IsAlmostDisjointFamily μ F) (γ : Ordinal.{0})
    (hγ : γ < ordinalThreshold μ) :
    ∃ Y : Set (Ground μ), subsetOrderType Y = γ ∧
      ∀ B ∈ F, ¬ #(B \ Y : Set (Ground μ)) < μ := by
  obtain ⟨Y, hY, h⟩ := exists_set_avoiding hμ F hF γ hγ
  exact ⟨Y, hY, fun B hB => (h B hB).not_lt⟩

/-- Section 4: `Φ(μ)` under the weaker hypothesis of Theorem 2. -/
theorem containment_of_power_aleph0 {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) (hcf : μ.ord.cof = ℵ₀)
    (hpow : μ ^ ℵ₀ = 2 ^ μ) : Containment μ := by
  intro S hS
  obtain ⟨F, hF, hcount⟩ := countable_cofinality_family hμ hcf hpow
  obtain ⟨e⟩ : Nonempty (S ≃ Ground μ) := by
    rw [← Cardinal.eq, hS, mk_ground]
  refine ⟨(fun A => e ⁻¹' A) '' F, ?_, ?_, fun Y hY => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    rw [mk_preimage_equiv, hF.1 A hA]
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ h
    rw [← preimage_inter, mk_preimage_equiv]
    exact hF.2 A hA B hB fun he => h (he ▸ rfl)
  · have h := hcount (e '' Y) (by rw [mk_image_eq e.injective, hY])
    have hne : #{A : Set (Ground μ) // A ∈ F ∧ A ⊆ e '' Y} ≠ 0 :=
      (lt_of_lt_of_le (aleph0_pos.trans_le (hμ.le.trans (cantor μ).le)) h).ne'
    obtain ⟨⟨A, hA, hAY⟩⟩ := mk_ne_zero_iff.1 hne
    refine ⟨_, ⟨A, hA, rfl⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hAY hx
    exact e.injective hxy ▸ hy

/-- The threshold at `ℵ_ω` is `ω_ω · ω`. -/
theorem ordinalThreshold_aleph_omega0 :
    ordinalThreshold (ℵ_ ω) = (ℵ_ ω : Cardinal.{0}).ord * ω := by
  have h : (ℵ_ ω : Cardinal.{0}).ord.cof = ℵ₀ := by
    rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]
  rw [ordinalThreshold, h, ord_aleph0]

end Further

end HajnalSingularCardinalThreshold
