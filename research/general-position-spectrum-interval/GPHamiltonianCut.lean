import GPEndpointCut

/-!
# Hamiltonian graphs with a separating pair

A spanning path whose last and first vertices are adjacent can start
at any prescribed vertex after rotation. Start at one member of a
separating pair to apply the endpoint theorem. For order at least four
the two neighbours of a degree-two vertex form such a pair.
-/

namespace GPInterval.Rank
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ}

/-- Break the Hamilton cycle just before q. -/
theorem rotate_cycle (ord : PathOrder U univ r)
    (close : ∀ x y, r x + 1 = Fintype.card V → r y = 0 → U x y) (q : V) :
    ∃ s, PathOrder U univ s ∧ s q = 0 := by
  let s (x : V) := if r x < r q then Fintype.card V - r q + r x else r x - r q
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have := lt q
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, by simp [s]⟩
  · intro x _
    rw [card_univ]
    have := lt x
    unfold s
    split <;> omega
  · intro j hj
    rw [card_univ] at hj
    by_cases h : j < Fintype.card V - r q
    · obtain ⟨x, hx, rx⟩ := ord.onto (r q + j) (by rw [card_univ]; omega)
      exact ⟨x, hx, by unfold s; split <;> omega⟩
    obtain ⟨x, hx, rx⟩ := ord.onto (j - (Fintype.card V - r q)) (by rw [card_univ]; omega)
    exact ⟨x, hx, by unfold s; split <;> omega⟩
  · intro x hx y hy eq
    apply ord.inj x hx y hy
    have := lt x
    have := lt y
    unfold s at eq
    split_ifs at eq <;> omega
  intro x hx y hy step
  have := lt x
  have := lt y
  by_cases next : r x + 1 = r y
  · exact ord.next x hx y hy next
  unfold s at step
  apply close x y <;> split_ifs at step <;> omega

variable [DecidableEq V]

/-- Deleting the two neighbours isolates v, leaving at least one
other vertex when the graph has order at least four. -/
theorem degree_two_cut (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (size : 4 ≤ Fintype.card V) {v : V} (degree : (univ.filter (U v)).card = 2) :
    ∃ p q, p ≠ q ∧ univ.filter (U v) = {p,q} ∧
      DisconnectedOn U ((univ.erase q).erase p) := by
  obtain ⟨p, q, pq, pair⟩ := card_eq_two.mp degree
  have adj (x : V) : U v x ↔ x = p ∨ x = q := by
    have h := Finset.ext_iff.mp pair x
    simpa using h
  let H := (univ.erase q).erase p
  have inside (x : V) : x ∈ H ↔ x ≠ p ∧ x ≠ q := by simp [H]
  have isolated (x : V) (hx : x ∈ H) : ¬ U v x := by
    rw [adj, not_or]
    exact (inside x).mp hx
  have hv : v ∈ H := (inside v).mpr (not_or.mp (mt (adj v).mpr (loopless v)))
  have big : ({v} : Finset V).card < H.card := by
    unfold H
    rw [card_singleton, card_erase_of_mem (by simp [pq]), card_erase_of_mem (mem_univ _),
      card_univ]
    omega
  obtain ⟨b, hb, ne⟩ := exists_mem_notMem_of_card_lt_card big
  refine ⟨p, q, pq, pair, {v}, v, hv, b, hb, by simp, by simpa using ne, ?_⟩
  intro x hx y hy edge
  simp only [Set.mem_singleton_iff]
  exact ⟨fun e => (isolated y hy (e ▸ edge)).elim,
    fun e => (isolated x hx (e ▸ (sym x y).mp edge)).elim⟩

/-- On a Hamiltonian graph any separating pair suffices. Neither its
position in the given cyclic order nor adjacency of the pair is prescribed. -/
theorem hamiltonian_cut_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (close : ∀ x y, r x + 1 = Fintype.card V → r y = 0 → U x y)
    (p q : V) (cut : DisconnectedOn U ((univ.erase q).erase p)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  obtain ⟨_, rotated, first⟩ := rotate_cycle ord close q
  exact endpoint_cut_spectrum U sym loopless rotated p q first cut t

theorem hamiltonian_cut_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (close : ∀ x y, r x + 1 = Fintype.card V → r y = 0 → U x y)
    (p q : V) (cut : DisconnectedOn U ((univ.erase q).erase p)) : Interval U := by
  obtain ⟨_, rotated, first⟩ := rotate_cycle ord close q
  exact endpoint_cut_interval U sym loopless rotated p q first cut

/-- Hamiltonian graphs with a vertex of degree two have full spectrum.
For a triangle the result through four already suffices. -/
theorem hamiltonian_degree_two_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (close : ∀ x y, r x + 1 = Fintype.card V → r y = 0 → U x y)
    (degree : ∃ v, (univ.filter (U v)).card = 2) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  obtain ⟨v, deg⟩ := degree
  by_cases size : 4 ≤ Fintype.card V
  · obtain ⟨p, q, _, _, cut⟩ := degree_two_cut sym loopless size deg
    exact hamiltonian_cut_spectrum U sym loopless ord close p q cut t
  have path : HasPath U univ := ⟨_, ord⟩
  have two := deg.symm.trans_le (card_le_univ _)
  have bounds := (Track.traceable_no_consecutive U sym loopless path two).1
  constructor
  · rintro ⟨E, oe, rfl⟩
    exact bounds E oe
  rintro ⟨lo, hi⟩
  have card : cap U univ ≤ Fintype.card V := by
    unfold cap
    exact Finset.sup_le (fun S _ => card_le_univ S)
  exact traceable_through_four U sym loopless path t lo (le_min (by omega) (hi.trans card))

theorem hamiltonian_degree_two_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (close : ∀ x y, r x + 1 = Fintype.card V → r y = 0 → U x y)
    (degree : ∃ v, (univ.filter (U v)).card = 2) : Interval U := by
  intro D E od oe t lo hi
  have spec := hamiltonian_degree_two_spectrum U sym loopless ord close degree
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
