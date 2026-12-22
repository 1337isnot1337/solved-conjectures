import Conjectures.KitaevFractional
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# The initial surplus decomposition for Kitaev's question

Minimize the cardinality of a set of maximum surplus over *all* sets.
Removing its internal neighbors proves independence. The same optimization
gives the strict Hall condition toward the set and the ordinary Hall
condition on the remaining graph.
-/

namespace KitaevTours
open Finset
open scoped Classical
noncomputable section

namespace Surplus

variable {V : Type*} {G : SimpleGraph V} {S X T : Finset V}

/-- Neighbors of U restricted to A. -/
def neighborsIn (G : SimpleGraph V) (A U : Finset V) : Finset V :=
  A.filter fun y => ∃ x ∈ U, G.Adj x y

theorem mem_within {x : V} : x ∈ neighborsIn G X S ↔ x ∈ X ∧ ∃ y ∈ S, G.Adj y x :=
  mem_filter

variable [DecidableEq V]

/-- Hall in the form used both for matching into the independent set
and for covering the remainder by cycles. -/
theorem hall_matching (hall : ∀ U ⊆ S, U.card ≤ (neighborsIn G X U).card) :
    ∃ f : S → V, Function.Injective f ∧ ∀ x, f x ∈ X ∧ G.Adj x.val (f x) := by
  let N (s : S) := neighborsIn G X {s.val}
  have bound (U : Finset S) : U.card ≤ (U.biUnion N).card := by
    have sub : U.image Subtype.val ⊆ S := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact y.property
    have eq : neighborsIn G X (U.image Subtype.val) = U.biUnion N := by
      ext x
      constructor
      · intro hx
        obtain ⟨h, y, hy, e⟩ := mem_within.mp hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
        exact mem_biUnion.mpr ⟨u,hu,mem_within.mpr ⟨h,_,mem_singleton_self _,e⟩⟩
      intro hx
      obtain ⟨u,hu,he⟩ := mem_biUnion.mp hx
      obtain ⟨h,y,hy,e⟩ := mem_within.mp he
      rw [mem_singleton.mp hy] at e
      exact mem_within.mpr ⟨h,_,mem_image_of_mem _ hu,e⟩
    have h := hall _ sub
    rwa [eq, card_image_of_injective _ Subtype.val_injective] at h
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp bound
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨h,z,hz,e⟩ := mem_within.mp (he x)
  rw [mem_singleton.mp hz] at e
  exact ⟨h,e⟩

variable [Fintype V]

theorem cycles (hall : ∀ U ⊆ T, U.card ≤ (neighborsIn G T U).card) :
    ∃ (cs : List (Tour V)) (mate : V → V),
      (∀ C ∈ cs, C.OddCycle G) ∧ (cs.flatMap Tour.nodes).Nodup ∧
      (cs.flatMap Tour.nodes).toFinset ⊆ T ∧
      MatchingOn G (T \ (cs.flatMap Tour.nodes).toFinset) mate := by
  obtain ⟨f,hf,he⟩ := hall_matching hall
  let g (x : V) : V := if hx : x ∈ T then f ⟨x,hx⟩ else x
  have inj : Function.Injective g := by
    intro x y h
    unfold g at h
    by_cases hx : x ∈ T
    · rw [dite_eq_left hx] at h
      by_cases hy : y ∈ T
      · rw [dite_eq_left hy] at h
        exact congrArg Subtype.val (hf h)
      rw [dite_eq_right hy] at h
      exact (hy (h ▸ (he ⟨x,hx⟩).1)).elim
    rw [dite_eq_right hx] at h
    by_cases hy : y ∈ T
    · rw [dite_eq_left hy] at h
      exact (hx (h.symm ▸ (he ⟨y,hy⟩).1)).elim
    rwa [dite_eq_right hy] at h
  apply partition_on inj T
  · intro x hx
    unfold g
    rw [dite_eq_left hx]
    exact (he ⟨x,hx⟩).2
  intro x hx
  unfold g
  rw [dite_eq_left hx]
  exact (he ⟨x,hx⟩).1

/-- The full open neighborhood, including internal neighbors. -/
def neighbors (G : SimpleGraph V) (X : Finset V) := neighborsIn G univ X

omit [DecidableEq V] in
theorem mem_neighbors {x : V} : x ∈ neighbors G X ↔ ∃ y ∈ X, G.Adj y x := by
  simp only [neighbors,mem_within,mem_univ,true_and]

/-- A smallest set of maximum surplus. The comparisons use natural
addition to express inequalities of signed differences. -/
structure Optimum (G : SimpleGraph V) (X : Finset V) : Prop where
  maximal : ∀ U : Finset V, U.card + (neighbors G X).card ≤ X.card + (neighbors G U).card
  least : ∀ U : Finset V, X.card + (neighbors G U).card ≤ U.card + (neighbors G X).card →
    X.card ≤ U.card

omit [DecidableEq V] in
theorem exists_optimum (G : SimpleGraph V) : ∃ X, Optimum G X := by
  let score (U : Finset V) : ℤ := (U.card : ℤ) - (neighbors G U).card
  obtain ⟨Y,_,hY⟩ := exists_max_image (univ : Finset (Finset V)) score univ_nonempty
  let top := univ.filter fun U => score Y ≤ score U
  have htop : top.Nonempty := ⟨Y,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  obtain ⟨X,hX,hsmall⟩ := exists_min_image top card htop
  have h := (mem_filter.mp hX).2
  refine ⟨X,?_,?_⟩
  · intro U
    have he := (hY U (mem_univ _)).trans h
    unfold score at he
    omega
  intro U hu
  refine hsmall U (mem_filter.mpr ⟨mem_univ _,h.trans ?_⟩)
  unfold score
  omega

namespace Optimum

/-- Internal neighbors can be deleted without decreasing the surplus. -/
theorem disjoint (h : Optimum G X) : Disjoint X (neighbors G X) := by
  let S := neighbors G X
  have sub : neighbors G (X \ S) ⊆ S \ X := by
    intro y hy
    obtain ⟨x,hx,e⟩ := mem_neighbors.mp hy
    obtain ⟨xX,xS⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨x,xX,e⟩,
      fun yX => xS (mem_neighbors.mpr ⟨y,yX,e.symm⟩)⟩
  have size : X.card ≤ (X \ S).card := by
    apply h.least
    change X.card + _ ≤ _ + S.card
    have h₁ := card_sdiff_add_card_inter X S
    have h₂ := card_sdiff_add_card_inter S X
    rw [inter_comm S X] at h₂
    have h₃ := card_le_card sub
    omega
  exact sdiff_eq_self_iff_disjoint.mp (eq_of_subset_of_card_le sdiff_subset size)

theorem independent (h : Optimum G X) : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y := by
  intro x hx y hy e
  exact disjoint_left.mp h.disjoint hy (mem_neighbors.mpr ⟨x,hx,e⟩)

theorem strict_hall (h : Optimum G X) (U : Finset V)
    (sub : U ⊆ neighbors G X) (ne : U.Nonempty) :
    U.card < (neighborsIn G X U).card := by
  let Y := neighborsIn G X U
  let S := neighbors G X
  have hY : Y ⊆ X := filter_subset _ _
  have hs : neighbors G (X \ Y) ⊆ S \ U := by
    intro y hy
    obtain ⟨x,hx,e⟩ := mem_neighbors.mp hy
    obtain ⟨xX,xY⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨x,xX,e⟩,
      fun yU => xY (mem_within.mpr ⟨xX,y,yU,e.symm⟩)⟩
  have hm := h.maximal (X \ Y)
  have hc := card_le_card hs
  have hc' := card_le_card hY
  have hu := card_le_card sub
  have hp := card_pos.mpr ne
  rw [card_sdiff_of_subset (show U ⊆ S from sub)] at hc
  change (X \ Y).card + S.card ≤ _ at hm
  change U.card ≤ S.card at hu
  change U.card < Y.card
  have eq := card_sdiff_of_subset hY
  by_contra! hlo
  have h' := h.least (X \ Y) (by change _ ≤ _ + S.card; omega)
  omega

theorem matching (h : Optimum G X) :
    ∃ f : neighbors G X → V, Function.Injective f ∧ ∀ x, f x ∈ X ∧ G.Adj x.val (f x) := by
  apply hall_matching
  intro U hU
  by_cases ne : U.Nonempty
  · exact (h.strict_hall _ hU ne).le
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

/-- Outside X and its neighbors, any Hall violation would increase
the surplus after adjoining the violating set to X. -/
theorem outside_hall (h : Optimum G X) :
    let R := univ \ (X ∪ neighbors G X)
    ∀ U ⊆ R, U.card ≤ (neighborsIn G R U).card := by
  intro R U hU
  have hx (x) (hu : x ∈ U) := (mem_sdiff.mp (hU hu)).2
  have hd : Disjoint X U :=
    disjoint_left.mpr fun x xX xU => hx x xU (mem_union_left _ xX)
  have sub : neighbors G (X ∪ U) ⊆ neighbors G X ∪ neighborsIn G R U := by
    intro y hy
    obtain ⟨x,hx',e⟩ := mem_neighbors.mp hy
    rcases mem_union.mp hx' with xX|xU
    · exact mem_union_left _ (mem_neighbors.mpr ⟨x,xX,e⟩)
    by_cases n : y ∈ neighbors G X
    · exact mem_union_left _ n
    have ny : y ∉ X := fun yX =>
      hx x xU (mem_union_right _ (mem_neighbors.mpr ⟨y,yX,e.symm⟩))
    exact mem_union_right _ (mem_within.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,fun hu => (mem_union.mp hu).elim ny n⟩,x,xU,e⟩)
  have hm := h.maximal (X ∪ U)
  rw [card_union_of_disjoint hd] at hm
  have hcard := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem outside_partition (h : Optimum G X) :
    let R := univ \ (X ∪ neighbors G X)
    ∃ (cs : List (Tour V)) (mate : V → V),
      (∀ C ∈ cs, C.OddCycle G) ∧ (cs.flatMap Tour.nodes).Nodup ∧
      (cs.flatMap Tour.nodes).toFinset ⊆ R ∧
      MatchingOn G (R \ (cs.flatMap Tour.nodes).toFinset) mate :=
  cycles h.outside_hall

end Optimum

/-- The initial partition for the surplus reduction. S is the open
neighborhood of X and R the complement of their union. -/
theorem initial_partition (G : SimpleGraph V) :
    ∃ X : Finset V,
      let S := neighbors G X
      let R := univ \ (X ∪ S)
      Optimum G X ∧ (∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) ∧
      (∀ U ⊆ S, U.Nonempty → U.card < (neighborsIn G X U).card) ∧
      (∃ f : S → V, Function.Injective f ∧ ∀ x, f x ∈ X ∧ G.Adj x.val (f x)) ∧
      ∃ (cs : List (Tour V)) (mate : V → V),
        (∀ C ∈ cs, C.OddCycle G) ∧ (cs.flatMap Tour.nodes).Nodup ∧
        (cs.flatMap Tour.nodes).toFinset ⊆ R ∧
        MatchingOn G (R \ (cs.flatMap Tour.nodes).toFinset) mate := by
  obtain ⟨X,h⟩ := exists_optimum G
  exact ⟨X,h,h.independent,h.strict_hall,h.matching,h.outside_partition⟩

end Surplus

open Surplus

/-- At zero surplus the whole graph admits a partition into edges and
odd cycles, hence the half-order bound. -/
theorem Represents.zero_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : List V} (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (hz : ∀ X : Finset V, (∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) →
      X.card ≤ (neighbors G X).card) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨X,h⟩ := exists_optimum G
  have emp : neighbors G ∅ = ∅ := by ext x; simp [mem_neighbors]
  have e : X = ∅ := by
    have hx := h.least ∅ (by simpa [emp] using hz X h.independent)
    simpa using hx
  subst X
  have p := h.outside_partition
  simp only [emp,union_empty,sdiff_empty] at p
  obtain ⟨cs,_,odd,unique,_,matching⟩ := p
  exact hw.edges_and_odd_cycles hn cs odd unique matching

end
end KitaevTours
