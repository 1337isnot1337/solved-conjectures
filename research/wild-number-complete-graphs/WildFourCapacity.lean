import WildFourBase
import WildFourIncidence

/-!
# Matching capacity for a partial choice of stars

For each colour, a seven-set together with k centres contains at least
k−1 edges of its perfect matching. The base edges and spokes are known.
The joins between centres form a matching among the listed pairs, so
their number is bounded by the number of lists carrying the colour and
by half the number of incident centres. The proof applies to any subset
of physical stars, including an early stopping point of the search.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} {U : Finset V}

/-- Unordered pairs for which the join colour is listed in some orientation. -/
noncomputable def listed (joins : Star U C → Star U C → C → Prop)
    (t : Finset (Star U C)) (c : C) : Finset (Finset (Star U C)) :=
  (t.powersetCard 2).filter fun p => ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ joins a b c

variable [DecidableEq V] (F : Factorization V C)

private theorem ends_even (U : Finset V) (c : C) :
    (F.ends U c).card = 2 * ((F.ends U c).card / 2) := by
  induction U using Finset.induction_on with
  | empty => simp [ends]
  | @insert x T hx ih =>
    rw [F.insert_count hx]
    split <;> omega

/-- Partition the internal matching endpoints by the types of their edges. -/
private theorem split_ends {X : Finset V} (out : ∀ x ∈ X, x ∉ U) (c : C) :
    (F.ends (U ∪ X) c).card = (F.ends U c).card +
      2 * #(X.filter fun x => F.mate c x ∈ U) + (F.ends X c).card := by
  induction X using Finset.induction_on with
  | empty => simp [ends]
  | @insert x T hx ih =>
    have ho := out x (mem_insert_self ..)
    have ht : ∀ y ∈ T, y ∉ U := fun y hy => out y (mem_insert_of_mem hy)
    have hn : x ∉ T.filter (fun y => F.mate c y ∈ U) :=
      fun h => hx (mem_filter.mp h).1
    rw [union_insert, F.insert_count (by simp [ho, hx]), ih ht, F.insert_count hx,
      filter_insert]
    simp only [mem_union]
    by_cases hm : F.mate c x ∈ U
    · have h : F.mate c x ∉ T := fun hy => ht _ hy hm
      rw [ite_eq_left hm, card_insert_of_notMem hn, ite_eq_left (Or.inl hm), ite_eq_right h]
      omega
    · simp only [hm, false_or, ite_false]
      omega

private theorem internal_bound [Fintype V] (hv : Fintype.card V = 16) (h7 : U.card = 7)
    {X : Finset V} (out : ∀ x ∈ X, x ∉ U) (c : C) :
    X.card - 1 ≤ (F.ends U c).card / 2 +
      #(X.filter fun x => F.mate c x ∈ U) + (F.ends X c).card / 2 := by
  have h := F.cross (U ∪ X) c
  have bound := card_filter_le (U ∪ X)ᶜ (fun x => F.mate c x ∈ U ∪ X)
  have size : (U ∪ X).card = 7 + X.card := by
    rw [card_union_of_disjoint (disjoint_right.mpr (fun _ hx => out _ hx)), h7]
  have le := card_le_univ (U ∪ X)
  rw [card_compl] at bound
  rw [F.split_ends out] at h
  have := F.ends_even U c
  omega

variable [DecidableEq C]

/-- The terminal test, applied separately in every colour. -/
def Capacity (joins : Star U C → Star U C → C → Prop) (t : Finset (Star U C)) : Prop :=
  ∀ c, t.card - 1 ≤ (F.ends U c).card / 2 + #(t.filter fun s => c ∈ s.used) +
    min (listed joins t c).card (((listed joins t c).biUnion id).card / 2)

/-- Any subcollection satisfies the capacity test as soon as the lists
contain the physical joins. Extra allowed colours are harmless. -/
theorem capacity [Fintype V] (hv : Fintype.card V = 16) (h7 : U.card = 7)
    (E : Finset V) (joins : Star U C → Star U C → C → Prop)
    {D : Finset V} (out : ∀ x ∈ D, x ∉ U)
    (trueJoin : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → joins (F.star E U x) (F.star E U y) (F.colour x y)) :
    ∀ t ⊆ D.image (F.star E U), F.Capacity joins t := by
  intro t ht c
  let s := F.star E U
  let X := D.filter fun x => s x ∈ t
  have sub : X ⊆ D := filter_subset _ _
  have exterior : ∀ x ∈ X, x ∉ U := fun x hx => out x (sub hx)
  have repr : t = X.image s := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (ht ha)
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ha⟩, rfl⟩
    · intro ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hx).2
  have inj : Set.InjOn s ↑X := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < U.card by omega)
    intro x hx y hy eq
    by_contra hne
    exact F.spoke_distinct E (exterior x hx) (exterior y hy) hne ⟨u,hu⟩
      (congrArg (fun a : Star U C => a.spoke ⟨u,hu⟩) eq)
  have size : t.card = X.card := by rw [repr, card_image_of_injOn inj]
  have spoke : #(t.filter fun a => c ∈ a.used) = #(X.filter fun x => F.mate c x ∈ U) := by
    rw [repr, filter_image, card_image_of_injOn (inj.mono (filter_subset _ _))]
    exact congrArg card (filter_congr fun x hx => F.mem_used E (exterior x hx) c)
  let L := listed joins t c
  have physical : (F.ends X c).image s ⊆ L.biUnion id := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨hx, hy⟩ := mem_filter.mp hx
    let y := F.mate c x
    have ne : x ≠ y := (F.ne c x).symm
    have sep : s x ≠ s y := fun h => ne (inj hx hy h)
    have valid : joins (s x) (s y) c := by
      have h := trueJoin x (sub hx) y (sub hy) ne
      rwa [F.mate_colour] at h
    refine mem_biUnion.mpr ⟨{s x, s y}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,
      card_pair sep⟩, s x, by simp, s y, by simp, sep, valid⟩, by simp⟩
    exact insert_subset (mem_filter.mp hx).2 (singleton_subset_iff.mpr (mem_filter.mp hy).2)
  have endpoints : (F.ends X c).card ≤ (L.biUnion id).card := by
    rw [← card_image_of_injOn (inj.mono (show F.ends X c ⊆ X from filter_subset _ _))]
    exact card_le_card physical
  have pairs : (L.biUnion id).card ≤ L.card * 2 := by
    refine card_biUnion_le.trans_eq (sum_const_nat fun p hp => ?_)
    exact (mem_powersetCard.mp (mem_filter.mp hp).1).2
  rw [size, spoke]
  apply (F.internal_bound hv h7 exterior c).trans
  dsimp only [L] at endpoints pairs
  exact Nat.add_le_add_left (le_min (by omega) (by omega)) _

end WildFour.Factorization
