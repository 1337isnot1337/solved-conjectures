import WildSevenTests

/-!
# Matching capacity of a partial selection

A seven-set and k chosen centres contain at least k − 1 edges of each
perfect matching. Each unknown edge must be a join between centres.
The lists need only contain the true colour of every such join.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

private theorem crossing_eq (B X : Finset V) (c : C) :
    #(B.filter fun x => F.mate c x ∈ X) = #(X.filter fun x => F.mate c x ∈ B) := by
  refine card_bij (fun x _ => F.mate c x) ?_ (fun _ _ _ _ e => F.mate_inj c e) ?_
  · intro x hx
    obtain ⟨hb, hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, by rwa [F.invol]⟩
  intro y hy
  obtain ⟨hx, hb⟩ := mem_filter.mp hy
  exact ⟨F.mate c y, mem_filter.mpr ⟨hb, by rwa [F.invol]⟩, F.invol c y⟩

private theorem inside_bound (B X : Finset V) (c : C) :
    (F.ends (B ∪ X) c).card ≤ (F.ends B c).card +
      2 * #(X.filter fun x => F.mate c x ∈ B) + (F.ends X c).card := by
  have cut (U : Finset V) :
      #(U.filter fun x => F.mate c x ∈ B ∪ X) ≤
        #(U.filter fun x => F.mate c x ∈ B) + #(U.filter fun x => F.mate c x ∈ X) := by
    refine le_trans ?_ (card_union_le _ _)
    apply card_le_card
    intro x hx
    obtain ⟨hu, h⟩ := mem_filter.mp hx
    rcases mem_union.mp h with hb | hx
    · exact mem_union_left _ (mem_filter.mpr ⟨hu, hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu, hx⟩)
  rw [ends, filter_union]
  refine (card_union_le _ _).trans ((Nat.add_le_add (cut B) (cut X)).trans ?_)
  rw [F.crossing_eq B X c]
  unfold ends
  omega

private theorem inside_min [Fintype V] (nv : Fintype.card V = 16)
    {B X : Finset V} (sz : B.card = 7) (dis : Disjoint B X) (c : C) :
    X.card - 1 ≤ (F.ends B c).card / 2 +
      #(X.filter fun x => F.mate c x ∈ B) + (F.ends X c).card / 2 := by
  have cut := F.cross (B ∪ X) c
  have outside := card_filter_le (B ∪ X)ᶜ (fun x => F.mate c x ∈ B ∪ X)
  have big := card_le_univ (B ∪ X)
  rw [card_compl] at outside
  rw [nv, card_union_of_disjoint dis, sz] at outside big
  rw [card_union_of_disjoint dis, sz] at cut
  have inside := F.inside_bound B X c
  have even := F.endpoints_even B c
  have even' := F.endpoints_even X c
  omega

variable [DecidableEq C]

private theorem count_spokes {B X : Finset V} (dis : Disjoint B X) (c : C) :
    (∑ x ∈ X, #(B.filter fun z => F.colour x z = c)) =
      #(X.filter fun x => F.mate c x ∈ B) := by
  rw [card_filter]
  refine sum_congr rfl fun x hx => ?_
  have eq : (B.filter fun z => F.colour x z = c) = B.filter (Eq (F.mate c x)) :=
    filter_congr fun z hz => F.edge c x z (fun h => disjoint_left.mp dis hz (h ▸ hx))
  rw [eq, filter_eq]
  split <;> simp

/-- For each colour, the unknown matching edges are bounded by the number
of pairs listing that colour and by half the number of centres on those pairs. -/
def NineCapacity (B : Finset V) : Prop :=
  ∀ X : Finset V, Disjoint B X → ∀ L : Finset V → Finset C,
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → F.colour x y ∈ L {x, y}) → ∀ c : C,
    let options := (X.powersetCard 2).filter fun p => c ∈ L p
    let known := (F.ends B c).card / 2 + ∑ x ∈ X, #(B.filter fun z => F.colour x z = c)
    X.card - 1 ≤ known + min options.card ((options.biUnion id).card / 2)

theorem nine_capacity [Fintype V] (nv : Fintype.card V = 16) {B : Finset V}
    (sz : B.card = 7) : F.NineCapacity B := by
  intro X dis L lists c options known
  have cover : F.ends X c ⊆ options.biUnion id := by
    intro x hx
    obtain ⟨hx, hm⟩ := mem_filter.mp hx
    have ne := (F.ne c x).symm
    refine mem_biUnion.mpr ⟨{x, F.mate c x}, mem_filter.mpr ⟨?_, ?_⟩, mem_insert_self _ _⟩
    · exact mem_powersetCard.mpr
        ⟨insert_subset hx (singleton_subset_iff.mpr hm), card_pair ne⟩
    · simpa only [F.mate_colour] using lists x hx _ hm ne
  have pairs := card_biUnion_le_card_mul options id 2
    (fun p hp => (mem_powersetCard.mp (mem_filter.mp hp).1).2.le)
  have bound := F.inside_min nv sz dis c
  rw [← F.count_spokes dis c] at bound
  refine bound.trans (Nat.add_le_add_left (le_min ?_ ?_) known)
  · have := (card_le_card cover).trans pairs
    omega
  · exact Nat.div_le_div_right (card_le_card cover)

end WildFour.Factorization
