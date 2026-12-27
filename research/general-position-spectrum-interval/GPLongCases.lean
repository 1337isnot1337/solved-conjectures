import GPDegreeFar
import GPLongContact

/-!
# Contacts between the second extra vertex and the opposite clique

The first extra vertex a has no neighbours in the opposite clique.
The vertex y following a may meet that clique. If it does, the
forbidden prefix reordering gives a non-neighbour of y within the
first clique as soon as a has two contacts there.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ} {t i : ℕ}

/-- The terminal obstruction still applies if only the first i+1
vertices must be anticomplete to the opposite clique. -/
theorem long_terminal_contacts (m : MissingDegree U t) (ord : PathOrder U univ r)
    (lo : 2 ≤ i) (fit : i + 3 ≤ t)
    (cl : Clique U (front r i)) (stop : ¬ Clique U (front r (i+1)))
    (dl : Clique U (front (reverseRank r) (t-i-2)))
    (sep : ∀ b ∈ front r (i+1), ∀ c ∈ front (reverseRank r) (t-i-2), ¬ U b c)
    (forbid : ∀ ⦃a y : V⦄, r a = i → r y = i+1 → ∀ w z h : V,
      r w < i → r z < i → r h < i → U a w → ¬ U a z → U h y → w ≠ h → z ≠ h → False) :
    False := by
  have size := m.size
  obtain ⟨y, hy, ry⟩ := ord.onto (i+1) (by rw [card_univ]; omega)
  by_cases meet : ∃ d ∈ front (reverseRank r) (t-i-2), U y d
  case neg =>
    refine terminal_contacts m ord lo fit cl stop dl ?_ forbid
    rw [next_front ord ry]
    intro b hb d hd
    rcases mem_insert.mp hb with rfl | h
    · exact fun e => meet ⟨d, hd, e⟩
    exact sep b h d hd
  obtain ⟨a, ha, ra⟩ := ord.onto i (by rw [card_univ]; omega)
  obtain ⟨v, hv, rv⟩ := ord.onto (i-1) (by rw [card_univ]; omega)
  have ay := ord.next a ha y hy (by omega)
  have av := (m.sym v a).mp (ord.next v hv a ha (by omega))
  have vc : v ∈ front r i := mem_front.mpr (by omega)
  obtain ⟨z, zc, az⟩ : ∃ z ∈ front r i, ¬ U a z := by
    by_contra! all
    apply stop
    rw [next_front ord ra]
    intro b hb c hc ne
    rcases mem_insert.mp hb with rfl | hb' <;> rcases mem_insert.mp hc with rfl | hc'
    · exact (ne rfl).elim
    · exact all _ hc'
    · exact (m.sym _ _).mp (all _ hb')
    exact cl _ hb' _ hc' ne
  by_cases only : ∀ b ∈ front r i, U a b → b = v
  · exact long_single_contact m ord ra fit cl dl sep vc av zc az only
  push Not at only
  obtain ⟨u, uc, au, uv⟩ := only
  have vy : ¬ U v y := fun e => forbid ra ry u z v (mem_front.mp uc) (mem_front.mp zc)
    (mem_front.mp vc) au az e uv (fun eq => az (eq.symm ▸ av))
  have ac : a ∉ front r i := by simp [mem_front, ra]
  have yc : y ∉ front r i := by simp [mem_front, ry]
  have span : i + 2 + (t-i-2) ≤ Fintype.card V := by omega
  have dis : Disjoint (front r (i+2)) (front (reverseRank r) (t-i-2)) := opposite span
  have mid := intervening ord span
  have count : (front r (i+2) ∪ front (reverseRank r) (t-i-2)).card = t := by
    rw [card_union_of_disjoint dis, card_front ord _ (by omega),
      card_front (reverse_order m.sym ord) _ (by omega)]
    omega
  rw [next_front ord ry, next_front ord ra] at mid dis count
  rw [next_front ord ra] at sep
  apply m.miss
  rw [← count]
  exact cross_contact m mid cl dl dis sep ac yc ay vc av zc az vy meet (m.low.trans_eq count.symm)

end GPInterval.Rank.Pair
