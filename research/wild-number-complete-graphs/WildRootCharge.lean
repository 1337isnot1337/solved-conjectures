import WildRootLeaves

/-!
# Counting the four-sets supplied by rooted groups

A group may claim a four-set only if that four-set contains one of
its centres. Two claims on the same four-set determine the same group.
This permits summing the cycle estimate without choosing centres globally.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) {G G' Q : Finset V} {x y : V}

private def selected (pred : Finset V → Prop) [DecidablePred pred] (G : Finset V) :=
  (G.powersetCard 4).filter fun Q => ¬ Disjoint Q (centres F z G) ∧ pred Q

private def claimed (k : ℕ) : Finset V → Finset (Finset V) :=
  selected F z fun Q => (faces F z Q).card = k ∧ (F.doubles Q).card = 0

private def complete : Finset V → Finset (Finset V) :=
  selected F z fun Q => (faces F z Q).card = 4

/-- If the centres agree, choose any other vertex in Q. Otherwise the
two centres themselves supply a pair determining the group. -/
private theorem same_group
    (hg : G ∈ (pool z).powersetCard 5) (hg' : G' ∈ (pool z).powersetCard 5)
    (size : Q.card = 4) (sub : Q ⊆ G) (sub' : Q ⊆ G')
    (hx : x ∈ Q) (cx : x ∈ centres F z G) (hy : y ∈ Q) (cy : y ∈ centres F z G') :
    G = G' := by
  by_cases eq : x = y
  · subst y
    have pos : 0 < (Q.erase x).card := by rw [card_erase_of_mem hx, size]; decide
    obtain ⟨a, ha⟩ := card_pos.mp pos
    obtain ⟨ne, aq⟩ := mem_erase.mp ha
    exact centre_pair F z hg cx (mem_erase.mpr ⟨ne, sub aq⟩)
      hg' cy (mem_erase.mpr ⟨ne, sub' aq⟩)
  exact centre_pair_cross F z hg cx (mem_erase.mpr ⟨Ne.symm eq, sub hy⟩)
    hg' cy (mem_erase.mpr ⟨eq, sub' hx⟩)

private theorem selected_total (pred : Finset V → Prop) [DecidablePred pred] :
    (∑ G ∈ (pool z).powersetCard 5, (selected F z pred G).card) ≤
      (((pool z).powersetCard 4).filter pred).card := by
  have apart : (↑((pool z).powersetCard 5) : Set (Finset V)).PairwiseDisjoint
      (selected F z pred) := by
    intro G hg G' hg' ne
    refine disjoint_left.mpr fun Q h h' => ne ?_
    obtain ⟨q, meet, _⟩ := mem_filter.mp h
    obtain ⟨q', meet', _⟩ := mem_filter.mp h'
    obtain ⟨x, hx, cx⟩ := not_disjoint_iff.mp meet
    obtain ⟨y, hy, cy⟩ := not_disjoint_iff.mp meet'
    obtain ⟨sub, size⟩ := mem_powersetCard.mp q
    exact same_group F z hg hg' size sub (mem_powersetCard.mp q').1 hx cx hy cy
  rw [← card_biUnion apart]
  apply card_le_card
  intro Q hQ
  obtain ⟨G, hG, h⟩ := mem_biUnion.mp hQ
  obtain ⟨q, _, clean⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨powersetCard_mono (mem_powersetCard.mp hG).1 q, clean⟩

/-- Distinct choices of an erased leaf give distinct four-sets. -/
private theorem claimed_leaves (hg : G ∈ (pool z).powersetCard 5) (hx : x ∈ centres F z G)
    (k : ℕ) :
    cycleClear F z G x k ≤ (claimed F z k G).card := by
  unfold cycleClear
  apply card_le_card_of_injOn (fun y => G.erase y)
  · intro y hy
    obtain ⟨yx, clean⟩ := mem_filter.mp hy
    obtain ⟨ne, yg⟩ := mem_erase.mp yx
    have size : (G.erase y).card = 4 := by
      rw [card_erase_of_mem yg, (mem_powersetCard.mp hg).2]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset _ _, size⟩,
      not_disjoint_iff.mpr ⟨x, mem_erase.mpr ⟨ne.symm, (mem_filter.mp hx).1⟩, hx⟩, clean⟩
  intro a ha b _ eq
  by_contra ne
  have ag := (mem_erase.mp (mem_filter.mp ha).1).2
  change G.erase a = G.erase b at eq
  exact notMem_erase a G (eq.symm ▸ mem_erase.mpr ⟨ne, ag⟩)

private theorem group_cost (hg : G ∈ (pool z).powersetCard 5) :
    12 * (centres F z G).card ≤
      11 * (if 2 ≤ (centres F z G).card then (centres F z G).card else 0) +
      7 * (claimed F z 4 G).card + 3 * (claimed F z 3 G).card + (complete F z G).card := by
  split
  next large =>
    have enough : (centres F z G).card ≤ (complete F z G).card := heavy_leaves F z hg large
    omega
  by_cases empty : (centres F z G).card = 0
  · omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (centres F z G).card by omega)
  have cases := centre_cases F z hg hx
  dsimp only at cases
  have small : (faces F z (G.erase x)).card ≤ 2 := by omega
  have extra : (faces F z (G.erase x)).card ≤ (complete F z G).card :=
    all_leaves F z hg hx
  obtain ⟨sum, step⟩ := cycle_count F z hg hx
  have := claimed_leaves F z hg hx 4
  have := claimed_leaves F z hg hx 3
  by_cases pos : 0 < (faces F z (G.erase x)).card
  · have := step pos (by omega)
    omega
  omega

/-- Each centre costs twelve units. A group with at least two centres
contributes eleven units per centre and one complete four-set per centre.
For a single centre use the four-cycle estimate and all complete four-sets
containing that centre. -/
theorem group_strong :
    12 * fours F z ≤ 11 * heavy F z + 7 * clear F z 4 + 3 * clear F z 3 + count F z 4 := by
  have bound (k : ℕ) :
      (∑ G ∈ (pool z).powersetCard 5, (claimed F z k G).card) ≤ clear F z k :=
    selected_total F z fun Q => (faces F z Q).card = k ∧ (F.doubles Q).card = 0
  have last : (∑ G ∈ (pool z).powersetCard 5, (complete F z G).card) ≤ count F z 4 :=
    selected_total F z fun Q => (faces F z Q).card = 4
  have four := Nat.mul_le_mul_left 7 (bound 4)
  have three := Nat.mul_le_mul_left 3 (bound 3)
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl four) three) last)
  rw [← fours_eq F z]
  unfold heavy
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ hg => group_cost F z hg

private theorem leaf_cost (hg : G ∈ (pool z).powersetCard 5) :
    (∑ x ∈ centres F z G, (faces F z (G.erase x)).card) ≤
      (complete F z G).card +
      3 * (if 2 ≤ (centres F z G).card then (centres F z G).card else 0) := by
  split
  next large =>
    have enough : (centres F z G).card ≤ (complete F z G).card := heavy_leaves F z hg large
    calc
      _ ≤ ∑ _x ∈ centres F z G, 4 := sum_le_sum fun x hx => by
        have cases := centre_cases F z hg hx
        dsimp only at cases
        omega
      _ ≤ _ := by rw [sum_const, Nat.nsmul_eq_mul]; omega
  next small =>
    calc
      _ ≤ ∑ _x ∈ centres F z G, (complete F z G).card :=
        sum_le_sum fun _ hx => all_leaves F z hg hx
      _ ≤ _ := by
        rw [sum_const, Nat.nsmul_eq_mul, mul_zero, add_zero]
        simpa only [one_mul] using Nat.mul_le_mul_right (complete F z G).card
          (show (centres F z G).card ≤ 1 by omega)

/-- Each group with at least two centres can reuse at most three
supported faces per centre beyond the count of complete four-sets. -/
theorem leaf_bound :
    (∑ G ∈ (pool z).powersetCard 5, ∑ x ∈ centres F z G, (faces F z (G.erase x)).card) ≤
      count F z 4 + 3 * heavy F z := by
  have total : (∑ G ∈ (pool z).powersetCard 5, (complete F z G).card) ≤ count F z 4 :=
    selected_total F z fun Q => (faces F z Q).card = 4
  refine le_trans ?_ (Nat.add_le_add total le_rfl)
  unfold heavy
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ hg => leaf_cost F z hg

end WildFour.Factorization.Rooted
