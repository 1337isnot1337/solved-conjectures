import GPDegreeFive
import GPEndLoss

/-!
# The spectrum for triangle-free traceable graphs with a degree-two vertex

For scores six and seven, take three vertices from one end and three
or four from the other. Either a short detour is possible or the two
segments together admit a transitive orientation, with a forced
omission at each end in the forward order. A shorter side is a clique
and permits a straight path instead.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ} {p x q : V} {t : ℕ}

private theorem long_side (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (px : r p + 1 = r x) (xq : r x + 1 = r q) (adj : ∀ y, U x y ↔ y = p ∨ y = q)
    (low : 6 ≤ t) (high : t ≤ 7) (long : t - 3 ≤ r x) (hi : t < cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  have lt : r q < Fintype.card V := by simpa using ord.lt q (mem_univ _)
  by_cases short : reverseRank r q + 1 ≤ 2
  · refine one_complete sym loopless ord px xq adj (triangle_clique tri) ?_ (by omega) hi
    by_contra inc
    obtain ⟨k, gap⟩ := first_gap sym loopless (reverse_order sym ord)
      (by unfold reverseRank; omega) inc
    have := gap.lo
    have := gap.hi
    omega
  let i := t - 3
  by_cases far : ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) 3,
      U a b → i ≤ r a + reverseRank r b
  · have lo : 3 ≤ i := by omega
    have span : i + 3 ≤ Fintype.card V := by unfold reverseRank at short; omega
    have trans := end_parity sym loopless ord tri lo (by omega) span far
    have eq : i + 3 = t := by omega
    exact eq ▸ end_loss sym loopless ord tri lo span trans
  push Not at far
  obtain ⟨a, ha, b, hb, edge, close⟩ := far
  have := mem_front.mp ha
  have right := mem_front.mp hb
  exact short_detour sym loopless ord tri px xq adj (a := a) (b := b) (by omega)
    (by unfold reverseRank at short right; omega) edge (by omega) hi

/-- At least one side has room for the longer end segment. -/
theorem six_seven (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (px : r p + 1 = r x) (xq : r x + 1 = r q) (adj : ∀ y, U x y ↔ y = p ∨ y = q)
    (low : 6 ≤ t) (high : t ≤ 7) (hi : t < cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  by_cases long : t - 3 ≤ r x
  · exact long_side sym loopless ord tri px xq adj low high long hi
  have lt : r q < Fintype.card V := by simpa using ord.lt q (mem_univ _)
  have size := capacity_le_card U univ
  rw [card_univ] at size
  refine long_side sym loopless (reverse_order sym ord) tri (p := q) (x := x) (q := p)
    ?_ ?_ (fun y => (adj y).trans or_comm) low high ?_ hi
  all_goals unfold reverseRank; omega

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The spectrum of a triangle-free traceable finite simple graph
with a vertex of degree two is exactly the integers from two to its
transitive capacity. -/
theorem traceable_triangle_degree_two_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (degree : ∃ x, (univ.filter (U x)).card = 2) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  obtain ⟨x, dx⟩ := degree
  have two := dx.symm.trans_le (card_le_univ _)
  have basic := Track.traceable_no_consecutive U sym loopless path two
  constructor
  · rintro ⟨D, o, rfl⟩
    exact basic.1 D o
  rintro ⟨lo, hi⟩
  rcases lt_or_eq_of_le hi with lt | rfl
  · by_cases small : t ≤ 4
    · have size := Pair.capacity_le_card U univ
      rw [card_univ] at size
      exact traceable_through_four U sym loopless path t lo (le_min small (hi.trans size))
    by_cases big : 8 ≤ t
    · exact triangle_degree_two_band U sym loopless path tri ⟨x, dx⟩ t big hi
    obtain ⟨r, p, q, ord, px, xq, adj⟩ := Pair.degree_rotation sym loopless path dx
    by_cases five : t = 5
    · subst t
      exact Pair.degree_five sym loopless ord tri px xq adj lt
    exact Pair.six_seven sym loopless ord tri px xq adj (by omega) (by omega) lt
  exact basic.2.2.1

theorem traceable_triangle_degree_two_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (degree : ∃ x, (univ.filter (U x)).card = 2) : Interval U := by
  intro D E od oe t lo hi
  have spec := traceable_triangle_degree_two_spectrum U sym loopless path tri degree
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
