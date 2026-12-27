import GPShortChords
import GPDoubleStar

/-!
# Full orientation spectra with no triangles or five-cycles

For a finite simple graph with a Hamilton path and no closed walks of
length three or five, the orientation scores fill the interval from two
to the transitive capacity. This is a case of Conjecture 4.30 of
Chandran et al., arXiv:2604.15909v1.

Take a shortest suffix of the required capacity. A transitive suffix
gives the result immediately. Otherwise an internal chord supplies two
adjacent vertices of degree at least three. If all chords touch an end,
the path order itself obstructs large transitive subsets.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U D : Arcs V} {H : Finset V} {r : V → ℕ}

/-- In the absence of internal chords, transitive sets in path order
miss at least three vertices. A missing score would give such a set
missing at most two. -/
private theorem sparse_score (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (ord : PathOrder U H r) (path : HasPath U (univ \ H)) {z : V} (hz : z ∈ H)
    (zero : r z = 0) (drop : cap U (H.erase z) < cap U H) (small : cap U H < H.card)
    (thin : ∀ x ∈ H, ∀ y ∈ H, 0 < r x → r x + 1 < r y → r y + 1 < H.card → ¬ U x y) :
    ∃ D, Orients U D ∧ score D = cap U H := by
  have := card_erase_add_one hz
  obtain ⟨lower, big, chord⟩ := sparse_chords sym loopless tri five ord hz zero thin (by omega)
  obtain ⟨_, before⟩ := path
  obtain ⟨E, R, state, _, _, card, gen⟩ := initial U sym loopless H before
  have hi : cap U H ≤ score E := card ▸ score_bound E R gen
  by_contra missing
  obtain ⟨T, sub, F, o, trans, fwd, bound⟩ :=
    selected_order U sym H r ord.inj state hi (fun G og eq => missing ⟨G, og, eq⟩)
  have := forward_path sym tri ord big chord sub o trans fwd
  omega

omit [DecidableEq V] in
/-- For a traceable graph of order at least two with no closed walk of
length three or five, the scores are exactly the integers from two to
the maximum size of an induced transitively orientable subgraph. -/
theorem traceable_odd_girth_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (path : HasPath U univ) (size : 2 ≤ Fintype.card V) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  classical
  constructor
  · rintro ⟨D, o, rfl⟩
    exact (Track.traceable_no_consecutive U sym loopless path size).1 D o
  rintro ⟨lo, hi⟩
  obtain ⟨r, ord⟩ := path
  obtain ⟨G, o⟩ := simple_orientation U sym loopless
  obtain ⟨H, p, z, suffix, inside, before, hz, first, capacity, drop⟩ :=
    shortest_suffix sym o ord (by omega) hi
  obtain ⟨R, E, sub, oe, tr, count⟩ := cap_attained U G o H
  have bound := card_le_card sub
  by_cases full : H.card ≤ cap U H
  · have eq := eq_of_subset_of_card_le sub (by omega)
    exact suffix_comparability_band U sym loopless ord H suffix ⟨E, oe, eq ▸ tr⟩ t lo (by omega)
  rw [← capacity] at drop ⊢
  rcases chord_cases sym inside with ⟨x, hx, y, hy, xy, dx, dy⟩ | thin
  · exact double_star sym loopless tri five before hx hy xy dx dy
  exact sparse_score sym loopless tri five inside before hz first drop (by omega) thin

omit [DecidableEq V] in
/-- Interval form, including graphs of order zero or one. -/
theorem traceable_odd_girth_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (path : HasPath U univ) : Interval U := by
  intro D E od oe t lo hi
  by_cases size : 2 ≤ Fintype.card V
  · have spec := traceable_odd_girth_spectrum U sym loopless tri five path size
    exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
      hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩
  obtain ⟨S, _, eq⟩ := score_max E
  have := card_le_univ S
  by_cases dt : score D = t
  · exact ⟨D, od, dt⟩
  exact ⟨E, oe, by omega⟩

end GPInterval.Rank
