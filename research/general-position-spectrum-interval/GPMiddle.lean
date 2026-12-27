import GPTwinFull
import GPMiddleReposition

/-!
# Scores through the outside capacity of a separated middle block

Along a Hamilton path, cut out any nonempty interior segment whose
outside neighbours are confined to its two path attachments. Internal
chords and all incidences with those attachments are unrestricted.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The outside comparability capacity is an inclusive upper limit for
the interval proved here. It need not be the maximum score of the graph. -/
theorem separated_middle (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) {r : V → ℕ} (ord : PathOrder U univ r)
    (X : Finset V) (p q : V) (pq : r p + 1 < r q)
    (inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q)
    (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U (univ \ X)) :
    ∃ D, Orients U D ∧ score D = t := by
  have lt := ord.lt q (mem_univ _)
  have ne : X.Nonempty := by
    obtain ⟨z, _, hz⟩ := ord.onto (r p + 1) (by omega)
    exact ⟨z, (inside z).mpr (by omega)⟩
  have cut : Pair.Gap.Boundary U X p q :=
    ⟨adj, fun h => lt_irrefl _ ((inside p).mp h).1,
      fun h => lt_irrefl _ ((inside q).mp h).2, fun h => by subst q; omega⟩
  have cap_upper : t ≤ cap U univ := by
    obtain ⟨D, o⟩ := simple_orientation U sym loopless
    obtain ⟨S,E,_,oe,tr,cs⟩ := cap_attained U D o (univ \ X)
    exact hi.trans (cs.symm.trans_le (Pair.trans_bound oe (subset_univ S) tr))
  rw [card_univ] at lt
  have size : 2 ≤ Fintype.card V := by omega
  rcases lt_or_eq_of_le cap_upper with lt' | rfl
  · by_cases small : t ≤ 4
    · exact traceable_through_four U sym loopless ⟨r, ord⟩ t lo
        (le_min small (cap_upper.trans (by simpa using Pair.capacity_le_card U univ)))
    by_contra miss
    have m : Pair.MissingDegree U t := ⟨sym, loopless, by omega, lt', miss⟩
    apply Pair.Gap.no_gap m (X := X) (r := r) (p := p) (q := q)
    refine ⟨ord, cut, pq, inside, fun _ => ?_, hi⟩
    have := cut.not_first m ne hi ord
    have := cut.rev.not_first m ne hi (reverse_order sym ord)
    omega
  exact (Track.traceable_no_consecutive U sym loopless ⟨r, ord⟩ size).2.2.1

/-- An arbitrary Hamilton order suffices when the segment itself admits
a spanning traversal from p to q. -/
theorem traceable_block (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (X : Finset V) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (left : ∀ z ∈ X, s z = 0 → U p z) (right : ∀ z ∈ X, s z + 1 = X.card → U z q)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U (univ \ X)) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨_, all, gap, block⟩ := Pair.place_middle sym path pq px qx adj ord left right ne
  exact separated_middle U sym loopless all X p q gap block adj t lo hi

end GPInterval.Rank
