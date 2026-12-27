import GPDegreePath

/-!
# Two omissions at opposite ends of a Hamilton path

A forward transitive subset of a triangle-free graph misses a vertex
of each consecutive triple. If the two ends together admit a transitive
orientation, two disjoint triples suffice to attain their total size.
The edges between the two ends need no separate restrictions.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {r : V → ℕ} {i : ℕ}

omit [DecidableEq V] in
/-- Selecting a full triple would force a forward arc from its first
vertex to its last, closing a triangle. -/
private theorem omit_triple {S : Finset V} (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U univ r) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (o : Orients U D) (tr : TransitiveOn D S)
    (fwd : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v)
    (k : ℕ) (fit : k + 3 ≤ Fintype.card V) :
    ∃ x, k ≤ r x ∧ r x < k + 3 ∧ x ∉ S := by
  by_contra! all
  obtain ⟨a, ha, ra⟩ := ord.onto k (by rw [card_univ]; omega)
  obtain ⟨b, hb, rb⟩ := ord.onto (k+1) (by rw [card_univ]; omega)
  obtain ⟨c, hc, rc⟩ := ord.onto (k+2) (by rw [card_univ]; omega)
  have sa := all a (by omega) (by omega)
  have sb := all b (by omega) (by omega)
  have sc := all c (by omega) (by omega)
  have ab := ord.next a ha b hb (by omega)
  have bc := ord.next b hb c hc (by omega)
  have dab := ((o a b).2.2 ab).resolve_right (fun h => by have := fwd b sb a sa h; omega)
  have dbc := ((o b c).2.2 bc).resolve_right (fun h => by have := fwd c sc b sb h; omega)
  exact tri a b c ab bc ((sym a c).mp ((o a c).1 (tr a sa b sb c sc dab dbc)))

/-- Two disjoint end segments of size at least three each suffice, provided
their union induces a comparability graph. -/
theorem end_loss_pair {j : ℕ} (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (left : 3 ≤ i) (right : 3 ≤ j) (span : i + j ≤ Fintype.card V)
    (trans : ∃ D, Orients U D ∧ TransitiveOn D (front r i ∪ front (reverseRank r) j)) :
    ∃ D, Orients U D ∧ score D = i + j := by
  by_contra no
  let H := front r i ∪ front (reverseRank r) j
  have dis : Disjoint (front r i) (front (reverseRank r) j) := opposite span
  have size : H.card = i + j := by
    unfold H
    rw [card_union_of_disjoint dis, card_front ord _ (by omega),
      card_front (reverse_order sym ord) _ (by omega)]
  obtain ⟨D, o, tr⟩ := trans
  obtain ⟨_, path⟩ := intervening ord span
  obtain ⟨E, R, state, _, _, eq, gen⟩ := initial U sym loopless H path
  have high : i + j ≤ score E :=
    size.symm.trans_le ((trans_bound o (Subset.refl H) tr).trans (eq.symm.trans_le
      (score_bound E R gen)))
  obtain ⟨S, sub, F, ofF, tf, fwd, many⟩ := selected_order U sym H r
    (fun u _ v _ => ord.inj u (mem_univ _) v (mem_univ _)) state high
    (fun G og scoreG => no ⟨G, og, scoreG⟩)
  obtain ⟨a, _, ra, outA⟩ := omit_triple sym ord tri ofF tf fwd 0 (by omega)
  obtain ⟨b, rb, _, outB⟩ := omit_triple sym ord tri ofF tf fwd (Fintype.card V - 3) (by omega)
  have ha : a ∈ H := mem_union_left _ (mem_front.mpr (by omega))
  have hb : b ∈ H := mem_union_right _ (mem_front.mpr (by unfold reverseRank; omega))
  have ab : a ≠ b := fun e => by have := congrArg r e; omega
  have lost : 1 < (H \ S).card := one_lt_card.mpr
    ⟨a, mem_sdiff.mpr ⟨ha, outA⟩, b, mem_sdiff.mpr ⟨hb, outB⟩, ab⟩
  have := card_sdiff_add_card_eq_card sub
  omega

/-- The first i and last three vertices together give score i+3 when
they induce a comparability graph and i is at least three. -/
theorem end_loss (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (lo : 3 ≤ i) (span : i + 3 ≤ Fintype.card V)
    (trans : ∃ D, Orients U D ∧ TransitiveOn D (front r i ∪ front (reverseRank r) 3)) :
    ∃ D, Orients U D ∧ score D = i + 3 :=
  end_loss_pair sym loopless ord tri lo le_rfl span trans

end GPInterval.Rank.Pair
