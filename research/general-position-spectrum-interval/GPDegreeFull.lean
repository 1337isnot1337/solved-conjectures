import GPCrossTerminal
import GPDegreeFar

/-!
# The full spectrum for a traceable graph with a vertex of degree two

A missing target would forbid a crossing minimizing the sum of the
exterior lengths. With no such crossing, the two end segments instead
give the required orientation.
-/

namespace GPInterval.Rank.Pair
open Finset

/-- Minimize over all Hamilton orders, allowing prefix changes and
reversal while keeping a vertex of degree two in the interior. -/
private theorem no_gap {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {t : ℕ} {r : V → ℕ} {p x q : V} (m : MissingDegree U t) (path : DegreePath U r p x q) :
    False := by
  classical
  apply far_impossible m path
  intro s u y v z w good edge
  let occurs (n : ℕ) := ∃ (r : V → ℕ) (p x q a b : V),
    DegreePath U r p x q ∧ Admissible U t r x a b ∧ r a + reverseRank r b = n
  have ex : ∃ n, occurs n := ⟨_, s, u, y, v, z, w, good, edge, rfl⟩
  obtain ⟨f, h, k, l, a, b, ord, e, eq⟩ := Nat.find_spec ex
  apply earliest_impossible m ord e
  intro s' u' y' v' z' w' ord' e'
  rw [eq]
  exact Nat.find_min' ex ⟨s', u', y', v', z', w', ord', e', rfl⟩

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The spectrum of a traceable finite simple graph
with a vertex of degree two is exactly the integers from two to its
transitive capacity. -/
theorem traceable_degree_two_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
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
    obtain ⟨r, p, q, ord, px, xq, adj⟩ := Pair.degree_rotation sym loopless path dx
    by_contra miss
    have h : Pair.DegreePath U r p x q := ⟨ord, px, xq, adj⟩
    exact Pair.no_gap (t := t) ⟨sym, loopless, by omega, lt, miss⟩ h
  exact basic.2.2.1

theorem traceable_degree_two_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (degree : ∃ x, (univ.filter (U x)).card = 2) : Interval U := by
  intro D E od oe t lo hi
  have spec := traceable_degree_two_spectrum U sym loopless path degree
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
