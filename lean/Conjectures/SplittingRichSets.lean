import Conjectures.SplittingRichSets.Polynomial
import Conjectures.SplittingRichSets.Sharp
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Splitting combinatorially rich and PP-rich sets

The results of `results/splitting-rich-sets/PROOF.md` and `POLYNOMIALS.md`, for all commutative
semigroups of infinite cardinality.

* `cr_disjoint_families`, `cr_almost_disjoint_families`, `thickNumber_eq_mk` and
  `cr_max_eq_min` are the four parts of the theorem on combinatorially rich (CR) sets;
  `cr_optimal_values`, `cr_common_row_bounds` and `cr_no_common_row_bound` complete part 4.
* `question_3_3_cancellative` and `question_3_3_counterexample` answer Zhang's Question 3.3.
* `question_5_8` and `question_5_9` are the results on PP-rich sets.
-/

open Cardinal Set

universe u

namespace SplittingRichSets

section CR

variable {S : Type u} [AddCommSemigroup S]

/-- **Part 1.** Every CR set contains `#S` disjoint CR sets if and only if `μ = #S`. If `μ` is
infinite, every CR set contains `μ` disjoint CR sets, and some CR set contains no larger disjoint
family. If `μ` is finite, some singleton is CR. -/
theorem cr_disjoint_families [Infinite S] :
    ((∀ A : Set S, IsCR A → ∃ 𝒟, DisjointFamily IsCR A 𝒟 ∧ #𝒟 = #S) ↔ thickNumber S = #S) ∧
    (ℵ₀ ≤ thickNumber S →
      (∀ A : Set S, IsCR A → ∃ 𝒟, DisjointFamily IsCR A 𝒟 ∧ #𝒟 = thickNumber S) ∧
      ∃ A : Set S, IsCR A ∧ ∀ 𝒟, DisjointFamily IsCR A 𝒟 → #𝒟 ≤ thickNumber S) ∧
    (thickNumber S < ℵ₀ → ∃ z : S, IsCR ({z} : Set S)) := by
  have hS : ℵ₀ ≤ #S := aleph0_le_mk S
  have hle : ∀ (A : Set S) 𝒟, DisjointFamily IsCR A 𝒟 → #𝒟 ≤ #A := fun A 𝒟 h =>
    h.mk_le fun D hD => by
      rw [inter_eq_left.2 (h.1 D hD).1]
      exact (h.1 D hD).2.nonempty
  have hfin : thickNumber S < ℵ₀ → ∃ z : S, IsCR ({z} : Set S) := fun h => by
    obtain ⟨K, hf, hK⟩ := exists_finite_groupIdeal h
    obtain ⟨e, he, -⟩ := hK.exists_zero
    exact ⟨e, hK.isCR_singleton hf he⟩
  obtain ⟨T, hT, hc⟩ := exists_thick S
  refine ⟨⟨fun h => ?_, fun h A hA => ?_⟩, fun hμ => ⟨fun A hA => hA.exists_family_thickNumber hμ,
    T, hT.isCR, fun 𝒟 h𝒟 => hc ▸ hle T 𝒟 h𝒟⟩, hfin⟩
  · rcases lt_or_ge (thickNumber S) ℵ₀ with hμ | hμ
    · obtain ⟨z, hz⟩ := hfin hμ
      obtain ⟨𝒟, h𝒟, h1⟩ := h _ hz
      have := hle _ 𝒟 h𝒟
      rw [h1, mk_singleton] at this
      exact absurd (hS.trans this) one_lt_aleph0.not_ge
    · obtain ⟨𝒟, h𝒟, h1⟩ := h T hT.isCR
      exact le_antisymm (thickNumber_le_mk S) (hc ▸ h1 ▸ hle T 𝒟 h𝒟)
  · rw [← h]
    exact hA.exists_family_thickNumber (h ▸ hS)

/-- Every disjoint family of CR subsets of `A` can be made a partition of `A` into the same number
of CR sets. -/
theorem cr_partition [Nonempty S] {A : Set S} {𝒟 : Set (Set S)} (h𝒟 : DisjointFamily IsCR A 𝒟)
    (hne : 𝒟.Nonempty) :
    ∃ 𝒟', DisjointFamily IsCR A 𝒟' ∧ ⋃₀ 𝒟' = A ∧ #𝒟' = #𝒟 :=
  h𝒟.exists_partition hne (fun _ h => h.nonempty) fun _ _ hD _ h => h.mono hD

/-- **Part 2.** Every size of an almost disjoint family on an infinite CR set `A` is the size of an
almost disjoint family of CR subsets of `A`. -/
theorem cr_almost_disjoint_families {A : Set S} (hA : IsCR A) (hi : A.Infinite)
    {𝒴 : Set (Set S)} (h𝒴 : AlmostDisjointFamily A 𝒴) :
    ∃ 𝒜, AlmostDisjointFamily A 𝒜 ∧ (∀ D ∈ 𝒜, IsCR D) ∧ #𝒜 = #𝒴 := by
  have : Nonempty S := hi.nonempty.to_type
  rcases lt_or_ge (thickNumber S) ℵ₀ with hμ | hμ
  · exact exists_adFamily_of_finite hμ hA hi h𝒴
  · exact hA.exists_adFamily hμ h𝒴

/-- **Part 3.** `μ = #S` if and only if `S` is not covered by fewer than `#S` solution sets
`{x | s + x = t}`. This holds if `S` is cancellative. If `μ = #S`, every CR set has size `#S`. -/
theorem thickNumber_eq_mk [Infinite S] :
    (thickNumber S = #S ↔ ¬ ∃ 𝓛 : Set (Set S), (∀ L ∈ 𝓛, ∃ s t : S, L = {x | s + x = t}) ∧
      ⋃₀ 𝓛 = Set.univ ∧ #𝓛 < #S) ∧
    (IsCancelAdd S → thickNumber S = #S) ∧
    (thickNumber S = #S → ∀ A : Set S, IsCR A → #A = #S) := by
  have hS : ℵ₀ ≤ #S := aleph0_le_mk S
  have key : thickNumber S = #S ↔ ¬ ∃ 𝓛 : Set (Set S),
      (∀ L ∈ 𝓛, ∃ s t : S, L = {x | s + x = t}) ∧ ⋃₀ 𝓛 = Set.univ ∧ #𝓛 < #S := by
    rw [← not_iff_not, not_not, ← ne_eq, ← (thickNumber_le_mk S).lt_iff_ne, thickNumber_lt_iff hS]
    constructor
    · rintro ⟨C, hC, hlt⟩
      refine ⟨(fun p : S × S => {x | p.1 + x = p.2}) '' C, ?_, ?_, mk_image_le.trans_lt hlt⟩
      · rintro _ ⟨p, -, rfl⟩; exact ⟨_, _, rfl⟩
      · refine eq_univ_of_forall fun x => ?_
        obtain ⟨p, hp, hx⟩ := hC x
        exact ⟨_, ⟨p, hp, rfl⟩, hx⟩
    · rintro ⟨𝓛, hL, hU, hlt⟩
      choose s t hst using fun L : 𝓛 => hL L.1 L.2
      refine ⟨range fun L => (s L, t L), fun x => ?_, mk_range_le.trans_lt hlt⟩
      obtain ⟨L, hLL, hx⟩ := (hU ▸ mem_univ x : x ∈ ⋃₀ 𝓛)
      refine ⟨_, ⟨⟨L, hLL⟩, rfl⟩, ?_⟩
      have := hst ⟨L, hLL⟩
      simp only at this
      rw [this] at hx
      exact hx
  refine ⟨key, fun hcan => key.2 ?_, fun h A hA => le_antisymm (mk_set_le A) ?_⟩
  · rintro ⟨𝓛, hL, hU, hlt⟩
    refine hlt.not_ge ?_
    choose L hLL hx using fun x : S => (hU ▸ mem_univ x : x ∈ ⋃₀ 𝓛)
    refine mk_le_of_injective (f := fun x => (⟨L x, hLL x⟩ : 𝓛)) fun x y hxy => ?_
    have hxy : L x = L y := congrArg Subtype.val hxy
    obtain ⟨s, t, hst⟩ := hL _ (hLL y)
    have h1 : s + x = t := by have := hx x; rwa [hxy, hst] at this
    have h2 : s + y = t := by have := hx y; rwa [hst] at this
    exact add_left_cancel (h1.trans h2.symm)
  · rw [← h]
    exact hA.thickNumber_le_mk (h ▸ hS)

/-- Both assertions of Question 3.3 hold for cancellative commutative semigroups, and more generally
if `μ = #S`. -/
theorem question_3_3_of_eq [Infinite S] (h : thickNumber S = #S) {A : Set S} (hA : IsCR A) :
    (∃ 𝒟, DisjointFamily IsCR A 𝒟 ∧ #𝒟 = #S) ∧
    ∀ 𝒴 : Set (Set S), AlmostDisjointFamily Set.univ 𝒴 →
      ∃ 𝒜, AlmostDisjointFamily A 𝒜 ∧ (∀ D ∈ 𝒜, #D = #S ∧ IsCR D) ∧ #𝒜 = #𝒴 := by
  have hc := thickNumber_eq_mk.2.2 h A hA
  refine ⟨cr_disjoint_families.1.2 h A hA, fun 𝒴 h𝒴 => ?_⟩
  obtain ⟨𝒵, h𝒵, h1⟩ := h𝒴.transfer (Z := A) (by rw [mk_univ, hc])
  have hi : A.Infinite := by
    rw [← Set.infinite_coe_iff, infinite_iff, hc]
    exact aleph0_le_mk S
  obtain ⟨𝒜, a, b, c⟩ := cr_almost_disjoint_families hA hi h𝒵
  exact ⟨𝒜, a, fun D hD => ⟨(a.1 D hD).2.trans hc, b D hD⟩, c.trans h1⟩

/-- Zhang's Question 3.3 has a positive answer for cancellative commutative semigroups. -/
theorem question_3_3_cancellative [Infinite S] [hcan : IsCancelAdd S] {A : Set S} (hA : IsCR A) :
    (∃ 𝒟, DisjointFamily IsCR A 𝒟 ∧ #𝒟 = #S) ∧
    ∀ 𝒴 : Set (Set S), AlmostDisjointFamily Set.univ 𝒴 →
      ∃ 𝒜, AlmostDisjointFamily A 𝒜 ∧ (∀ D ∈ 𝒜, #D = #S ∧ IsCR D) ∧ #𝒜 = #𝒴 :=
  question_3_3_of_eq (thickNumber_eq_mk.2.1 hcan) hA

/-- **Part 4, the equality (3).** The largest size of a disjoint family of CR subsets of `A` and the
least number of points whose deletion from `A` destroys richness are both attained and are equal.
The common value is `destructionNumber A`. -/
theorem cr_max_eq_min [Infinite S] {A : Set S} (hA : IsCR A) :
    IsGreatest {c | ∃ 𝒟, DisjointFamily IsCR A 𝒟 ∧ #𝒟 = c} (destructionNumber A) ∧
    IsLeast {c | ∃ B ⊆ A, ¬ IsCR (A \ B) ∧ #B = c} (destructionNumber A) := by
  refine ⟨⟨?_, ?_⟩, exists_destroying A, ?_⟩
  · rcases lt_or_ge (thickNumber S) ℵ₀ with hμ | hμ
    · obtain ⟨K, hf, hK⟩ := exists_finite_groupIdeal hμ
      exact hK.exists_family hf A
    · exact exists_family_destructionNumber hμ hA
  · rintro _ ⟨𝒟, h𝒟, rfl⟩
    exact h𝒟.mk_le_destructionNumber
  · rintro _ ⟨B, hB, h, rfl⟩
    exact destructionNumber_le hB h

/-- **Part 4, finite `μ`.** The semigroup has a finite ideal `K` that is a group. The CR sets are
the sets meeting `K`, and the common value of (3) is `#(A ∩ K)`. -/
theorem cr_finite_case [Infinite S] (hμ : thickNumber S < ℵ₀) :
    ∃ K : Set S, K.Finite ∧ IsGroupIdeal K ∧ ∀ A : Set S,
      (IsCR A ↔ (A ∩ K).Nonempty) ∧ destructionNumber A = #(A ∩ K : Set S) := by
  obtain ⟨K, hf, hK⟩ := exists_finite_groupIdeal hμ
  exact ⟨K, hf, hK, fun A => ⟨hK.isCR_iff hf, hK.destructionNumber_eq hf A⟩⟩

/-- **Part 4, common row bounds.** For infinite `μ`, a disjoint family of the largest size can be
chosen so that for each `k` one row bound serves all its members, unless the largest size exceeds
`μ` and has countable cofinality. -/
theorem cr_common_row_bounds [Infinite S] (hμ : ℵ₀ ≤ thickNumber S) {A : Set S} (hA : IsCR A)
    (h : ¬ (thickNumber S < destructionNumber A ∧ (destructionNumber A).ord.cof = ℵ₀)) :
    ∃ (𝒟 : Set (Set S)) (R : ℕ → ℕ), DisjointFamily IsCR A 𝒟 ∧ #𝒟 = destructionNumber A ∧
      ∀ D ∈ 𝒟, ∀ k, 1 ≤ k → 1 ≤ R k ∧ RowBound D k (R k) := by
  have h1 := thickNumber_le_destructionNumber hμ hA
  have h2 : ℵ₀ ≤ (destructionNumber A).ord.cof := by
    rw [Ordinal.aleph0_le_cof_iff, Ordinal.one_lt_cof_iff]
    exact isSuccLimit_ord (hμ.trans h1)
  have h3 : destructionNumber A = thickNumber S ∨ ℵ₀ < (destructionNumber A).ord.cof := by
    by_contra! h4
    exact h ⟨h1.lt_of_ne h4.1.symm, le_antisymm h4.2 h2⟩
  obtain ⟨𝒟, R, hR, h𝒟, hc⟩ := exists_family_common_bounds hμ hA h3
  exact ⟨𝒟, R, h𝒟.imp fun _ h => h.1, hc, fun D hD k hk => ⟨hR k hk, (h𝒟.1 D hD).2.2 k hk⟩⟩

end CR

/-- **Part 4, possible values.** For infinite cardinals `μ ≤ κ` one semigroup of size `κ` with thick
number `μ` contains, for all `μ ≤ τ ≤ l ≤ κ`, a thick set of size `l` for which the common value of
(3) is `τ`. -/
theorem cr_optimal_values {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ ≤ κ) :
    ∃ (S : Type u) (_ : AddCommSemigroup S), #S = κ ∧ thickNumber S = μ ∧
      ∀ τ l, μ ≤ τ → τ ≤ l → l ≤ κ →
        ∃ A : Set S, Thick A ∧ #A = l ∧ destructionNumber A = τ := by
  induction μ using Cardinal.inductionOn with | mk U
  induction κ using Cardinal.inductionOn with | mk Y
  have : Infinite U := infinite_iff.2 hμ
  obtain ⟨o⟩ : Nonempty Y := mk_ne_zero_iff.1 (aleph0_pos.trans_le (hμ.trans hκ)).ne'
  exact ⟨Sharp U Y o, inferInstance, Sharp.mk_eq hκ, Sharp.thickNumber_eq,
    fun τ l h1 h2 h3 => Sharp.exists_thick_with_optimum h1 h2 h3⟩

/-- **Part 4, the exceptional case.** For infinite `μ < τ ≤ κ` with `τ` of countable cofinality
there is a CR set for which the common value of (3) is `τ` and no disjoint family of CR subsets of
size `τ` has a common row bound for two columns. -/
theorem cr_no_common_row_bound {μ τ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hτ : μ < τ) (hκ : τ ≤ κ)
    (hcof : τ.ord.cof = ℵ₀) :
    ∃ (S : Type u) (_ : AddCommSemigroup S), #S = κ ∧ thickNumber S = μ ∧
      ∃ A : Set S, IsCR A ∧ #A = τ ∧ destructionNumber A = τ ∧
        ∀ 𝒟, DisjointFamily IsCR A 𝒟 → #𝒟 = τ → ¬ ∃ R, ∀ D ∈ 𝒟, RowBound D 2 R := by
  induction μ using Cardinal.inductionOn with | mk U
  induction κ using Cardinal.inductionOn with | mk Y
  have : Infinite U := infinite_iff.2 hμ
  have hUY := hτ.le.trans hκ
  obtain ⟨o⟩ : Nonempty Y := mk_ne_zero_iff.1 (aleph0_pos.trans_le (hμ.trans hUY)).ne'
  exact ⟨Sharp U Y o, inferInstance, Sharp.mk_eq hUY, Sharp.thickNumber_eq,
    Sharp.exists_without_common_bound hτ hκ hcof⟩

/-! ### The counterexample to the unrestricted Question 3.3 -/

/-- The set `ℕ × X` with the addition `(m, x) + (n, y) = (m + n, o)`. -/
@[ext] structure Collapse (X : Type u) (o : X) where
  /-- the first coordinate -/
  num : ℕ
  /-- the second coordinate -/
  pt : X

namespace Collapse

variable {X : Type u} {o : X}

instance : AddCommSemigroup (Collapse X o) where
  add a b := ⟨a.num + b.num, o⟩
  add_assoc _ _ _ := Collapse.ext (Nat.add_assoc _ _ _) rfl
  add_comm _ _ := Collapse.ext (Nat.add_comm _ _) rfl

theorem add_def (a b : Collapse X o) : a + b = ⟨a.num + b.num, o⟩ := rfl

theorem mk_eq [Infinite X] : #(Collapse X o) = #X := by
  let e : Collapse X o ≃ ℕ × X := ⟨fun p => (p.num, p.pt), fun q => ⟨q.1, q.2⟩, fun _ => rfl,
    fun _ => rfl⟩
  rw [mk_congr e, mk_prod, mk_nat, lift_aleph0, lift_uzero]
  exact aleph0_mul_eq (aleph0_le_mk X)

theorem thick_line : Thick {p : Collapse X o | p.pt = o} := fun _ _ => ⟨⟨0, o⟩, fun _ _ => rfl⟩

theorem mk_line : #{p : Collapse X o | p.pt = o} = ℵ₀ := by
  let e : {p : Collapse X o | p.pt = o} ≃ ULift.{u} ℕ :=
    ⟨fun p => ⟨p.1.num⟩, fun n => ⟨⟨n.down, o⟩, rfl⟩,
      fun p => Subtype.ext (Collapse.ext rfl p.2.symm), fun _ => rfl⟩
  rw [mk_congr e]
  simp

theorem infinite_of_isCR {D : Set (Collapse X o)} (hD : IsCR D) : D.Infinite := fun hf => by
  classical
  obtain ⟨R, -, h⟩ := hD 1 le_rfl
  obtain ⟨a, H, ⟨t, ht⟩, h⟩ := h fun _ _ => ⟨hf.toFinset.sup num + 1, o⟩
  have h1 := Finset.le_sup (f := num) (hf.mem_toFinset.2 (h 0))
  rw [← Finset.insert_erase ht, shiftSum_insert _ _ (Finset.notMem_erase t H), add_def] at h1
  simp only at h1
  omega

end Collapse

/-- **Both assertions of Question 3.3 fail for general commutative semigroups.** For every
`κ > 2^ℵ₀` there is a commutative semigroup of size `κ` with thick number `ℵ₀`, all of whose CR sets
are infinite, and a countably infinite thick set `A` such that every family of subsets of `A` has
fewer than `κ` members. In contrast `κ` itself supports `κ` disjoint sets of size `κ`. -/
theorem question_3_3_counterexample {κ : Cardinal.{u}} (hκ : 𝔠 < κ) :
    ∃ (S : Type u) (_ : AddCommSemigroup S), #S = κ ∧ thickNumber S = ℵ₀ ∧
      (∀ D : Set S, IsCR D → D.Infinite) ∧
      (∃ A : Set S, Thick A ∧ IsCR A ∧ #A = ℵ₀ ∧
        ∀ 𝒟 : Set (Set S), (∀ D ∈ 𝒟, D ⊆ A) → #𝒟 < κ) ∧
      ∃ 𝒴 : Set (Set S), AlmostDisjointFamily Set.univ 𝒴 ∧ 𝒴.PairwiseDisjoint id ∧ #𝒴 = κ := by
  induction κ using Cardinal.inductionOn with | mk X
  have : Infinite X := infinite_iff.2 (aleph0_le_continuum.trans hκ.le)
  let o : X := Classical.arbitrary X
  have hS : #(Collapse X o) = #X := Collapse.mk_eq
  have : Infinite (Collapse X o) := infinite_iff.2 (hS ▸ aleph0_le_mk X)
  refine ⟨Collapse X o, inferInstance, hS, le_antisymm ?_ ?_,
    fun D => Collapse.infinite_of_isCR,
    ⟨_, Collapse.thick_line, Collapse.thick_line.isCR, Collapse.mk_line, fun 𝒟 h𝒟 => ?_⟩, ?_⟩
  · exact Collapse.thick_line.thickNumber_le.trans_eq Collapse.mk_line
  · obtain ⟨T, hT, hc⟩ := exists_thick (Collapse X o)
    rw [← hc]
    exact aleph0_le_mk_iff.2 (Collapse.infinite_of_isCR hT.isCR).to_subtype
  · refine (mk_le_mk_of_subset (show 𝒟 ⊆ 𝒫 {p : Collapse X o | p.pt = o} from h𝒟)).trans_lt ?_
    rw [mk_powerset, Collapse.mk_line, two_power_aleph0]
    exact hκ
  · obtain ⟨𝒴, a, b, c⟩ := exists_disjoint_adFamily (Collapse X o)
    exact ⟨𝒴, a, b, c.trans hS⟩

/-! ### PP-rich sets -/

section PP

variable {S D : Type u} [AddCommSemigroup S] [CommRing D] {ι : S →ₙ+ D}

/-- **Question 5.8.** In each finite coloring of a PP-rich set some cell is PP-rich. -/
theorem question_5_8 {A : Set S} (hA : PPRich ι A) {r : ℕ} (c : A → Fin r) :
    ∃ i, PPRich ι {s | ∃ hs : s ∈ A, c ⟨s, hs⟩ = i} :=
  hA.exists_cell c

/-- **Question 5.9.** Let the difference group `D` of the infinite semigroup `S` be an integral
domain, with `0 ∉ S`. Every PP-rich set has a partition into `#S` PP-rich sets, and supports an
almost disjoint family of PP-rich sets of every size possible for almost disjoint families on `S`.
The members of the latter families have size `#A = #S`. -/
theorem question_5_9 [IsDomain D] [Infinite S] (hι : IsDifferenceRing ι) {A : Set S}
    (hA : PPRich ι A) :
    #A = #S ∧ (∃ 𝒟, DisjointFamily (PPRich ι) A 𝒟 ∧ ⋃₀ 𝒟 = A ∧ #𝒟 = #S) ∧
    ∀ 𝒴 : Set (Set S), AlmostDisjointFamily Set.univ 𝒴 →
      ∃ 𝒜, AlmostDisjointFamily A 𝒜 ∧ (∀ B ∈ 𝒜, PPRich ι B) ∧ #𝒜 = #𝒴 :=
  ⟨hA.mk_eq hι, hA.exists_partition hι, fun _ h𝒴 => hA.exists_adFamily hι h𝒴⟩

end PP

section Extra

variable {S D : Type u} [AddCommSemigroup S] [CommRing D] {ι : S →ₙ+ D}

/-- Zhang's Lemma 5.5: one may require `a ∈ A` in the definition of a PP-rich set. -/
theorem pprich_iff_exists_mem (hι : Function.Injective ι) {A : Set S} :
    PPRich ι A ↔ ∀ R : Finset (Polynomial D), R.Nonempty → (∀ f ∈ R, f.eval 0 = 0) →
      ∃ a ∈ A, ∃ x : S, ∀ f ∈ R, ∃ s ∈ A, ι s = ι a + f.eval (ι x) :=
  ⟨fun h R _ h0 => h.exists_mem hι R h0, fun h R hR h0 =>
    let ⟨a, _, x, hx⟩ := h R hR h0
    ⟨a, x, hx⟩⟩

/-- Every finite subset of the difference ring has a translate, by an element of `S`, inside `S`. -/
theorem IsDifferenceRing.exists_translate [Nonempty S] (hι : IsDifferenceRing ι) (F : Finset D) :
    ∃ a : S, ∀ d ∈ F, ∃ s, ι s = ι a + d := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary S, by simp⟩
  | insert d F _ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨s, t, rfl⟩ := hι.exists_sub d
    refine ⟨a + t, fun e he => ?_⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨s + a, by rw [map_add, map_add]; ring⟩
    · obtain ⟨u, hu⟩ := ha e he
      exact ⟨u + t, by rw [map_add, map_add, hu]; ring⟩

/-- The whole semigroup is PP-rich, so the results on PP-rich sets are not vacuous. -/
theorem IsDifferenceRing.pprich_univ [Nonempty S] (hι : IsDifferenceRing ι) :
    PPRich ι (Set.univ : Set S) := fun R _ _ => by
  classical
  let x : S := Classical.arbitrary S
  obtain ⟨a, ha⟩ := hι.exists_translate (R.image fun f => f.eval (ι x))
  exact ⟨a, x, fun f hf => (ha _ (Finset.mem_image_of_mem _ hf)).imp fun s hs => ⟨trivial, hs⟩⟩

/-- The positive integers with the difference ring `ℤ`, the original case of the questions. -/
theorem isDifferenceRing_pnat :
    IsDifferenceRing (S := ℕ+) (D := ℤ) ⟨fun n => (n : ℤ), fun a b => by simp⟩ where
  injective a b h := by
    have h : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := h
    exact PNat.coe_injective (by exact_mod_cast h)
  exists_sub d := ⟨⟨d.toNat + 1, by omega⟩, ⟨(-d).toNat + 1, by omega⟩, by
    change d = ((d.toNat + 1 : ℕ) : ℤ) - (((-d).toNat + 1 : ℕ) : ℤ)
    omega⟩
  ne_zero n := by
    have := n.pos
    change ((n : ℕ) : ℤ) ≠ 0
    omega

/-- The two assertions of Question 3.3 fail directly: for every `κ > 2^ℵ₀` some CR set in a
commutative semigroup of size `κ` has fewer than `κ` disjoint CR subsets and fewer than `κ` almost
disjoint subsets, although `κ` almost disjoint subsets of the semigroup exist. -/
theorem question_3_3_fails {κ : Cardinal.{u}} (hκ : 𝔠 < κ) :
    ∃ (S : Type u) (_ : AddCommSemigroup S), #S = κ ∧ ∃ A : Set S, IsCR A ∧
      (∀ 𝒟, DisjointFamily IsCR A 𝒟 → #𝒟 < κ) ∧
      (∀ 𝒜, AlmostDisjointFamily A 𝒜 → #𝒜 < κ) ∧
      ∃ 𝒴 : Set (Set S), AlmostDisjointFamily Set.univ 𝒴 ∧ #𝒴 = κ := by
  obtain ⟨S, i, h1, -, -, ⟨A, -, hA, -, h⟩, 𝒴, h𝒴, -, hc⟩ := question_3_3_counterexample hκ
  exact ⟨S, i, h1, A, hA, fun 𝒟 h𝒟 => h 𝒟 fun D hD => (h𝒟.1 D hD).1,
    fun 𝒜 h𝒜 => h 𝒜 fun D hD => (h𝒜.1 D hD).1, 𝒴, h𝒴, hc⟩

end Extra

end SplittingRichSets
