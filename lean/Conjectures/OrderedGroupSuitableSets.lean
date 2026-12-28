import Conjectures.OrderedGroupSuitableSets.Remarks
import Mathlib.Algebra.Group.Subgroup.Order

/-!
# A linearly ordered group without a suitable set

A subset `S` of a topological group is suitable if it is discrete, `S ∪ {e}` is closed and `S`
generates a dense subgroup. Tkachenko asked in 1997 whether every linearly orderable topological
group has a suitable set. `exists_ordered_group_without_suitable_set` answers this negatively in
ZFC: some linearly ordered free abelian group of cardinality `ℵ₂` has no suitable set in its order
topology.

Further results:

* `exists_ordered_group_of_isRegular`: the same for every regular cardinal `κ ≥ ℵ₂`;
* `tkachenko_question_false`: the negated question, for multiplicative groups;
* `exists_subgroup_linearProduct`: a closed subgroup of a linear product of copies of `ℤ`, all of
  whose elements have countable support, without a suitable set;
* `club_guessing_omega_two`: Shelah's club guessing at points of cofinality `ω` in `ω₂`;
* `exists_closed_subgroup_no_club`: a lemma on enumerated generators of closed subgroups that is
  false in general;
* `exists_ordered_group_of_diamond`, `exists_subgroup_linearProduct_of_diamond`: versions for `ℵ₁`
  under Jensen's `◇`;
* `exists_omegaOmegaBase_without_suitable_set`: if `𝔟 ≥ ℵ₂`, a linearly ordered group with an
  `ω^ω`-base and without a suitable set;
* `lex_boundingNumber`: in ZFC, a linearly ordered group with an `ω^ω`-base that is not metrizable
  and whose convergent sequences are eventually constant.

Shelah's club guessing theorem is proved in `ClubGuessing.lean`. The only results with an extra
set-theoretic hypothesis are those that name `◇` or `𝔟 ≥ ℵ₂`.
-/

universe u

open Cardinal Order Set Filter Topology
open scoped Ordinal

namespace OrderedGroupSuitableSets

section General

variable {I : Type u} [LinearOrder I]

/-- The group `G` with the lexicographic order. -/
def lexLadderGroup (a : I → ℕ → I) : AddSubgroup (Lex (I → ℤ)) :=
  (ladderGroup a).comap (ofLexAddEquiv (I → ℤ)).toAddMonoidHom

/-- The inclusion of `lexLadderGroup a` in the group of functions. -/
def lexIncl (a : I → ℕ → I) : lexLadderGroup a →+ (I → ℤ) :=
  (ofLexAddEquiv (I → ℤ)).toAddMonoidHom.comp (lexLadderGroup a).subtype

theorem lexIncl_injective (a : I → ℕ → I) : Function.Injective (lexIncl a) :=
  fun _ _ h => Subtype.ext h

theorem range_lexIncl (a : I → ℕ → I) : (lexIncl a).range = ladderGroup a := by
  ext g
  exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun hg => ⟨⟨toLex g, hg⟩, rfl⟩⟩

/-- `G` is isomorphic to its ordered version. -/
def lexEquiv (a : I → ℕ → I) : ladderGroup a ≃+ lexLadderGroup a where
  toFun g := ⟨toLex g, g.2⟩
  invFun g := ⟨ofLex g, g.2⟩
  map_add' _ _ := rfl

variable [WellFoundedLT I]

/-- The general construction: a ladder system on a regular uncountable cardinal that guesses clubs
gives a linearly ordered free abelian group without a suitable set. The last clause records the
base of neighborhoods. -/
theorem exists_ordered_group_of_guessing [IsRegularCardinalOrder I] (hI : ℵ₀ < cof I)
    {a : I → ℕ → I} (ha : IsLadderSystem a) (hg : GuessesClubs a) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (_ : TopologicalSpace G) (_ : OrderTopology G),
      #G = #I ∧ Module.Free ℤ G ∧ (∀ S : Set G, ¬ IsAddSuitable S) ∧
        ∃ φ : G → I → ℤ, HasLinearBasis φ := by
  have := noMaxOrder_of_cof hI
  have : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI).ne'
  let t : TopologicalSpace (lexLadderGroup a) := Preorder.topology _
  have ht : OrderTopology (lexLadderGroup a) := ⟨rfl⟩
  have hb : HasLinearBasis (lexIncl a) :=
    hasLinearBasis_of_orderTopology (lexIncl a) (fun _ _ => Iff.rfl)
      fun α => ⟨⟨toLex (pointFn α), pointFn_mem a α⟩, rfl⟩
  refine ⟨lexLadderGroup a, inferInstance, inferInstance, inferInstance, t, ht, ?_, ?_, ?_, _, hb⟩
  · rw [← mk_congr (lexEquiv a).toEquiv]
    exact card_ladderGroup (hI.le.trans (cof_le_cardinalMk I))
  · obtain ⟨b, -⟩ := exists_basis ha
    exact Module.Free.of_basis (b.map (lexEquiv a).toIntLinearEquiv)
  · exact not_isAddSuitable hI ha hg (lexIncl a) (lexIncl_injective a) (range_lexIncl a) hb

/-- The general construction in the linear product. -/
theorem not_isAddSuitable_subgroup [IsRegularCardinalOrder I] (hI : ℵ₀ < cof I)
    {a : I → ℕ → I} (ha : IsLadderSystem a) (hg : GuessesClubs a) :
    letI := linearProductTopology fun _ : I => ℤ
    ∀ S : Set (ladderGroup a), ¬ IsAddSuitable S := by
  have : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI).ne'
  let := linearProductTopology fun _ : I => ℤ
  exact not_isAddSuitable hI ha hg (ladderGroup a).subtype Subtype.val_injective
    (AddSubgroup.range_subtype _) (hasLinearBasis_subtype _)

end General

section Cardinals

variable {κ : Cardinal.{u}}

theorem cof_ord_toType (hκ : κ.IsRegular) : cof κ.ord.ToType = κ := by
  rw [Ordinal.cof_toType, hκ.cof_ord]

theorem isRegularCardinalOrder_ord (hκ : κ.IsRegular) : IsRegularCardinalOrder κ.ord.ToType := by
  refine ⟨?_⟩
  rw [cof_ord_toType hκ, Ordinal.type_toType]

/-- For every regular cardinal `κ ≥ ℵ₂` there is a linearly ordered free abelian group of
cardinality `κ` that has no suitable set in its order topology. -/
theorem exists_ordered_group_of_isRegular (hκ : κ.IsRegular) (h : ℵ_ 2 ≤ κ) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (_ : TopologicalSpace G) (_ : OrderTopology G),
      #G = κ ∧ Module.Free ℤ G ∧ ∀ S : Set G, ¬ IsAddSuitable S := by
  have := isRegularCardinalOrder_ord hκ
  have h1 : ℵ₁ < cof κ.ord.ToType := by
    rw [cof_ord_toType hκ]
    exact (aleph_lt_aleph.2 one_lt_two).trans_le h
  obtain ⟨a, ha, hg⟩ := exists_guessing_ladderSystem h1
  obtain ⟨G, i1, i2, i3, i4, i5, hc, hf, hS, -⟩ :=
    exists_ordered_group_of_guessing (aleph0_lt_aleph_one.trans h1) ha hg
  exact ⟨G, i1, i2, i3, i4, i5, by rw [hc, mk_toType, card_ord], hf, hS⟩

theorem isRegular_aleph_two : (ℵ_ 2 : Cardinal.{u}).IsRegular := by
  have := isRegular_aleph_add_one (1 : Ordinal.{u})
  rwa [one_add_one_eq_two] at this

/-- **Main theorem.** There is a linearly ordered abelian group, free of cardinality `ℵ₂`, which has
no suitable set in its order topology. -/
theorem exists_ordered_group_without_suitable_set :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (_ : TopologicalSpace G) (_ : OrderTopology G),
      #G = ℵ_ 2 ∧ Module.Free ℤ G ∧ ∀ S : Set G, ¬ IsAddSuitable S :=
  exists_ordered_group_of_isRegular isRegular_aleph_two le_rfl

/-- Tkachenko's question has a negative answer: not every topological group whose topology is the
order topology of a two-sided invariant linear order has a suitable set. -/
theorem tkachenko_question_false :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      (∃ _ : LinearOrder G, OrderTopology G ∧
        ∀ x y z : G, x < y → z * x < z * y ∧ x * z < y * z) →
      ∃ S : Set G, IsSuitable S := by
  intro h
  obtain ⟨G, i1, i2, i3, i4, i5, -, -, hS⟩ := exists_ordered_group_without_suitable_set
  obtain ⟨S, hS'⟩ := h (Multiplicative G) ⟨i2, i5, fun x y z hxy =>
    ⟨add_lt_add_right (α := G) hxy z, add_lt_add_left (α := G) hxy z⟩⟩
  refine hS S ⟨hS'.1, hS'.2.1, ?_⟩
  have h2 : ((Subgroup.closure S : Subgroup (Multiplicative G)) : Set (Multiplicative G)) =
      ((AddSubgroup.closure (G := G) S : AddSubgroup G) : Set G) := by
    apply Subset.antisymm
    · exact (Subgroup.closure_le (AddSubgroup.toSubgroup (AddSubgroup.closure (G := G) S))).2
        (AddSubgroup.subset_closure (G := G))
    · exact (AddSubgroup.closure_le (G := G)
        (Subgroup.toAddSubgroup' (Subgroup.closure (G := Multiplicative G) S))).2
        (Subgroup.subset_closure (G := Multiplicative G))
  have h3 := hS'.2.2
  rw [h2] at h3
  exact h3

/-- For every regular `κ ≥ ℵ₂` the linear product of `κ` copies of the discrete group `ℤ` has a
closed subgroup without a suitable set, all of whose elements have countable support. This answers
the question of Sanchis and Tkachenko and contradicts Theorem 4.21 of arXiv 2508.13443v2. -/
theorem exists_subgroup_linearProduct (hκ : κ.IsRegular) (h : ℵ_ 2 ≤ κ) :
    letI := linearProductTopology fun _ : κ.ord.ToType => ℤ
    ∃ H : AddSubgroup (κ.ord.ToType → ℤ), IsClosed (H : Set (κ.ord.ToType → ℤ)) ∧
      (∀ g ∈ H, (Function.support g).Countable) ∧ ∀ S : Set H, ¬ IsAddSuitable S := by
  have := isRegularCardinalOrder_ord hκ
  have h1 : ℵ₁ < cof κ.ord.ToType := by
    rw [cof_ord_toType hκ]
    exact (aleph_lt_aleph.2 one_lt_two).trans_le h
  obtain ⟨a, ha, hg⟩ := exists_guessing_ladderSystem h1
  exact ⟨ladderGroup a, isClosed_ladderGroup h1 ha, fun g hg => countable_support hg,
    not_isAddSuitable_subgroup (aleph0_lt_aleph_one.trans h1) ha hg⟩

/-- **Lemma 1** for `ω₂`: for the ordinals `γ` below `ω₂` of cofinality `ω` there are sets `A γ`
below `γ`, cofinal in `γ` and of order type `ω`, such that every club of `ω₂` contains one of
them. -/
theorem club_guessing_omega_two :
    ∃ A : (ℵ_ 2 : Cardinal.{0}).ord.ToType → Set (ℵ_ 2 : Cardinal.{0}).ord.ToType,
      (∀ γ, cof (Iio γ) = ℵ₀ → A γ ⊆ Iio γ ∧ (∀ β < γ, ∃ α ∈ A γ, β ≤ α) ∧
        typeLT (A γ) = Ordinal.omega0) ∧
      ∀ D : Set (ℵ_ 2 : Cardinal.{0}).ord.ToType, IsClub D → ∃ γ, cof (Iio γ) = ℵ₀ ∧ A γ ⊆ D :=
  lemma_1 (by rw [cof_ord_toType isRegular_aleph_two]; exact aleph_lt_aleph.2 one_lt_two)

/-- For every regular `κ ≥ ℵ₂` all hypotheses of Lemma 4.17 of arXiv 2508.13443v2 can hold while
its conclusion fails. Some closed subgroup `H` of the linear product of `κ` copies of `ℤ` has
elements of countable support only, fewer than `κ` restrictions to each initial segment, and an
enumeration by `κ`. For no family `d` indexed by `κ` is there a club `B` such that for all `α ∈ B`
(a) the `d β` with `β < α` have support in `α` and (b) they generate, at least topologically, all
restrictions to `α` of elements of `H`. -/
theorem exists_closed_subgroup_no_club (hκ : κ.IsRegular) (h : ℵ_ 2 ≤ κ) :
    letI := linearProductTopology fun _ : κ.ord.ToType => ℤ
    ∃ H : AddSubgroup (κ.ord.ToType → ℤ), IsClosed (H : Set (κ.ord.ToType → ℤ)) ∧
      (∀ g ∈ H, (Function.support g).Countable) ∧
      (∀ α, #(trunc α '' (H : Set (κ.ord.ToType → ℤ))) < κ) ∧
      (∃ d : κ.ord.ToType → κ.ord.ToType → ℤ, range d = H) ∧
      ∀ d : κ.ord.ToType → κ.ord.ToType → ℤ, ∀ B : Set κ.ord.ToType, IsClub B →
          ¬ ∀ α ∈ B, (∀ β < α, Function.support (d β) ⊆ Iio α) ∧
            ∀ g ∈ H, trunc α g ∈
              _root_.closure (AddSubgroup.closure (d '' Iio α) : Set (κ.ord.ToType → ℤ)) := by
  have := isRegularCardinalOrder_ord hκ
  have h1 : ℵ₁ < cof κ.ord.ToType := by
    rw [cof_ord_toType hκ]
    exact (aleph_lt_aleph.2 one_lt_two).trans_le h
  have h0 := aleph0_lt_aleph_one.trans h1
  obtain ⟨a, ha⟩ := exists_isLadderSystem κ.ord.ToType
  refine ⟨ladderGroup a, isClosed_ladderGroup h1 ha, fun g hg => countable_support hg,
    fun α => ?_, exists_enumeration (h0.le.trans (cof_le_cardinalMk _)) a,
    fun d B hB => no_club_of_generation h0 ha d hB⟩
  refine (mk_le_mk_of_subset ?_).trans_lt ((card_bounded_lt h0 ha α).trans_eq (cof_ord_toType hκ))
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨trunc_mem ha α hg, fun β hβ => trunc_of_ge g hβ.le⟩

/-- Under `◇` there is a linearly ordered free abelian group of cardinality `ℵ₁` without a suitable
set. -/
theorem exists_ordered_group_of_diamond (hd : Diamond (ℵ₁ : Cardinal.{0}).ord.ToType) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (_ : TopologicalSpace G) (_ : OrderTopology G),
      #G = ℵ₁ ∧ Module.Free ℤ G ∧ ∀ S : Set G, ¬ IsAddSuitable S := by
  have := isRegularCardinalOrder_ord isRegular_aleph_one
  have h1 := cof_ord_toType isRegular_aleph_one
  obtain ⟨a, ha, hg⟩ := exists_guessing_ladderSystem_of_diamond h1 hd
  obtain ⟨G, i1, i2, i3, i4, i5, hc, hf, hS, -⟩ :=
    exists_ordered_group_of_guessing (by rw [h1]; exact aleph0_lt_aleph_one) ha hg
  exact ⟨G, i1, i2, i3, i4, i5, by rw [hc, mk_toType, card_ord], hf, hS⟩

/-- Under `◇` the linear product of `ℵ₁` copies of `ℤ` has a subgroup without a suitable set, all of
whose elements have countable support. -/
theorem exists_subgroup_linearProduct_of_diamond
    (hd : Diamond (ℵ₁ : Cardinal.{0}).ord.ToType) :
    letI := linearProductTopology fun _ : (ℵ₁ : Cardinal.{0}).ord.ToType => ℤ
    ∃ H : AddSubgroup ((ℵ₁ : Cardinal.{0}).ord.ToType → ℤ),
      (∀ g ∈ H, (Function.support g).Countable) ∧ ∀ S : Set H, ¬ IsAddSuitable S := by
  have := isRegularCardinalOrder_ord isRegular_aleph_one
  have h1 := cof_ord_toType isRegular_aleph_one
  obtain ⟨a, ha, hg⟩ := exists_guessing_ladderSystem_of_diamond h1 hd
  exact ⟨ladderGroup a, fun g hg => countable_support hg,
    not_isAddSuitable_subgroup (by rw [h1]; exact aleph0_lt_aleph_one) ha hg⟩

/-- If `𝔟 ≥ ℵ₂`, then there is a linearly ordered abelian group of cardinality `𝔟` with an
`ω^ω`-base and without a suitable set. -/
theorem exists_omegaOmegaBase_without_suitable_set (h : ℵ_ 2 ≤ boundingNumber) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (_ : TopologicalSpace G) (_ : OrderTopology G),
      #G = boundingNumber ∧ HasOmegaOmegaBase G ∧ ∀ S : Set G, ¬ IsAddSuitable S := by
  have hκ := isRegular_boundingNumber
  have := isRegularCardinalOrder_ord hκ
  have h1 : ℵ₁ < cof boundingNumber.ord.ToType := by
    rw [cof_ord_toType hκ]
    exact (aleph_lt_aleph.2 one_lt_two).trans_le h
  obtain ⟨a, ha, hg⟩ := exists_guessing_ladderSystem h1
  obtain ⟨G, i1, i2, i3, i4, i5, hc, -, hS, φ, hb⟩ :=
    exists_ordered_group_of_guessing (aleph0_lt_aleph_one.trans h1) ha hg
  exact ⟨G, i1, i2, i3, i4, i5, by rw [hc, mk_toType, card_ord],
    hasOmegaOmegaBase_of_hasLinearBasis hb, hS⟩

/-- In ZFC the group `ℤ^𝔟` with the lexicographic order and its order topology is infinite, has an
`ω^ω`-base, is not metrizable, and each of its convergent sequences is eventually constant. -/
theorem lex_boundingNumber :
    letI : TopologicalSpace (Lex (boundingNumber.ord.ToType → ℤ)) := Preorder.topology _
    Infinite (Lex (boundingNumber.ord.ToType → ℤ)) ∧
      HasOmegaOmegaBase (Lex (boundingNumber.ord.ToType → ℤ)) ∧
      ¬ TopologicalSpace.MetrizableSpace (Lex (boundingNumber.ord.ToType → ℤ)) ∧
      ∀ (u : ℕ → Lex (boundingNumber.ord.ToType → ℤ)) (x : Lex (boundingNumber.ord.ToType → ℤ)),
        Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n = x := by
  let t : TopologicalSpace (Lex (boundingNumber.ord.ToType → ℤ)) := Preorder.topology _
  have ht : OrderTopology (Lex (boundingNumber.ord.ToType → ℤ)) := ⟨rfl⟩
  have hI : ℵ₀ < cof boundingNumber.ord.ToType := by
    rw [cof_ord_toType isRegular_boundingNumber]; exact aleph0_lt_boundingNumber
  have := noMaxOrder_of_cof hI
  have : Nonempty boundingNumber.ord.ToType := cof_ne_zero_iff.1 (aleph0_pos.trans hI).ne'
  let φ : Lex (boundingNumber.ord.ToType → ℤ) →+ (boundingNumber.ord.ToType → ℤ) :=
    (ofLexAddEquiv _).toAddMonoidHom
  have hinj : Function.Injective φ := (ofLexAddEquiv _).injective
  have he : ∀ α, ∃ h, φ h = pointFn α := fun α => ⟨toLex (pointFn α), rfl⟩
  have hb : HasLinearBasis φ := hasLinearBasis_of_orderTopology φ (fun _ _ => Iff.rfl) he
  exact ⟨inferInstanceAs (Infinite (boundingNumber.ord.ToType → ℤ)),
    hasOmegaOmegaBase_of_hasLinearBasis hb, not_metrizableSpace hI φ hinj hb he,
    fun u x h => eventually_eq_of_tendsto hI hinj hb h⟩

end Cardinals

end OrderedGroupSuitableSets
