import GPEndSegments

/-!
# A Hamilton path with endpoints at distance at least seven

Each first noncomplete segment lies within distance two of its endpoint.
The two triples in these segments therefore stay separated while we
shorten the complementary path to reach each larger capacity.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
  {r : V → ℕ} {t i j : ℕ}

/-- Given separated triples, all capacities from that of their terminal
set up to the maximum occur. -/
private theorem above_ends (m : MissingDegree U t) {X Y : Finset V}
    (path : HasPath U (univ \ (X ∪ Y))) (left : ContainsP3 U X) (right : ContainsP3 U Y)
    (far : ∀ a ∈ X, ∀ b ∈ Y, ∀ u, u = a ∨ U u a → u = b ∨ U u b → False)
    (lo : cap U X + cap U Y ≤ t) : False := by
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, miss⟩ := left
  obtain ⟨d, hd, e, he, f, hf, de, ef, df, gap⟩ := right
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  let P := univ \ (X ∪ Y)
  obtain ⟨s, ord⟩ := path
  have out : a ∉ P := fun h => (mem_sdiff.mp h).2 (mem_union_left _ ha)
  have small : cap U (univ \ P.erase a) ≤ t := by
    rw [erase_eq_of_notMem out]
    simpa [P] using (capacity_sum o X Y).trans lo
  obtain ⟨k, _, le, _, eq⟩ := choose_prefix o ord (fun h => (out h).elim) small m.high
  let A := before P s k
  have sub : X ∪ Y ⊆ univ \ A := by
    intro u hu
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hu⟩
  have l : X ⊆ univ \ A := subset_union_left.trans sub
  have w : Y ⊆ univ \ A := subset_union_right.trans sub
  obtain ⟨_, _, front⟩ := path_parts ord le
  have rest : HasPath U (univ \ (univ \ A)) := by
    simpa using (show HasPath U A from ⟨s, front⟩)
  apply m.miss
  apply separated_score U m.sym m.loopless (univ \ A) rest
    (l ha) (l hb) (l hc) ab bc ac miss (w hd) (w he) (w hf) de ef df gap _ eq
  intro u _ first last
  have near {B : Finset V} {x y z : V} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
      (h : u = x ∨ u = y ∨ u = z ∨ U u x ∨ U u y ∨ U u z) :
      ∃ v ∈ B, u = v ∨ U u v := by
    rcases h with h | h | h | h | h | h
    · exact ⟨x, hx, .inl h⟩
    · exact ⟨y, hy, .inl h⟩
    · exact ⟨z, hz, .inl h⟩
    · exact ⟨x, hx, .inr h⟩
    · exact ⟨y, hy, .inr h⟩
    exact ⟨z, hz, .inr h⟩
  obtain ⟨x, hx, ux⟩ := near ha hb hc first
  obtain ⟨y, hy, uy⟩ := near hd he hf last
  exact far x hx y hy u ux uy

/-- End segments containing induced paths and having disjoint closed
neighbourhoods exclude every missing score. -/
theorem far_ends (m : MissingDegree U t) (ord : PathOrder U univ r)
    (li : i ≤ Fintype.card V) (rj : j ≤ Fintype.card V)
    (left : ContainsP3 U (front r i)) (right : ContainsP3 U (front (reverseRank r) j))
    (far : ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) j, ∀ u,
      u = a ∨ U u a → u = b ∨ U u b → False) : False := by
  have dis : Disjoint (front r i) (front (reverseRank r) j) :=
    disjoint_left.mpr fun a ha hb => far a ha a hb a (.inl rfl) (.inl rfl)
  have span := card_le_univ (front r i ∪ front (reverseRank r) j)
  rw [card_union_of_disjoint dis, card_front ord _ li,
    card_front (reverse_order m.sym ord) _ rj] at span
  rcases le_total t (cap U (front r i) + cap U (front (reverseRank r) j)) with hi | lo
  · have nc {H : Finset V} (h : ContainsP3 U H) : ¬ Clique U H := by
      obtain ⟨x, hx, _, _, y, hy, _, _, ne, no⟩ := h
      exact fun cl => no (cl x hx y hy ne)
    exact end_segments m ord span (nc left) (nc right)
      (fun a ha b hb h => far _ ha _ hb a (.inl rfl) (.inr h)) hi
  exact above_ends m (intervening ord span) left right far lo

omit [DecidableEq V] in
private theorem first_two (ord : PathOrder U univ r) {p : V} (start : r p = 0)
    (L : Gap U r (Fintype.card V) i) {x : V} (hx : x ∈ front r (i+1)) :
    ∃ k ≤ 2, Walk U k p x := by
  have li := L.hi
  have lo := L.lo
  have hp : p ∈ front r i := mem_front.mpr (by omega)
  have reach (v : V) (hv : v ∈ front r i) : ∃ k ≤ 1, Walk U k p v := by
    by_cases pv : p = v
    · exact ⟨0, by omega, pv⟩
    exact ⟨1, le_rfl, v, L.cl p hp v hv pv, rfl⟩
  by_cases early : r x < i
  · obtain ⟨k, hk, w⟩ := reach x (mem_front.mpr early)
    exact ⟨k, by omega, w⟩
  obtain ⟨v, hv, eq⟩ := ord.onto (i-1) (by rw [card_univ]; omega)
  obtain ⟨k, hk, w⟩ := reach v (mem_front.mpr (by omega))
  have edge := ord.next v hv x (mem_univ _) (by have := mem_front.mp hx; omega)
  exact ⟨k+1, by omega, Two.append w (show Walk U 1 v x from ⟨x, edge, rfl⟩)⟩

omit [Fintype V] [DecidableEq V] in
private theorem walk_back (sym : ∀ u v, U u v ↔ U v u) {a b : V} {n : ℕ}
    (w : Walk U n a b) : Walk U n b a := by
  induction n generalizing a with
  | zero => exact (show a = b from w).symm
  | succ n ih =>
    obtain ⟨v, av, tail⟩ := w
    exact Two.append (ih tail) (show Walk U 1 v a from ⟨a, (sym a v).mp av, rfl⟩)

private theorem far_path (m : MissingDegree U t) (ord : PathOrder U univ r)
    {p q : V} (start : r p = 0) (finish : r q + 1 = Fintype.card V)
    (far : ∀ k ≤ 6, ¬ Walk U k p q) : False := by
  have nc {s : V → ℕ} (o : PathOrder U univ s) : ¬ Clique U (front s (Fintype.card V)) := by
    intro cl
    have all (x : V) : x ∈ front s (Fintype.card V) :=
      mem_front.mpr (by simpa using o.lt x (mem_univ _))
    have pq : p ≠ q := fun eq => far 0 (by omega) eq
    exact far 1 (by omega) ⟨q, cl p (all p) q (all q) pq, rfl⟩
  have rev := reverse_order m.sym ord
  obtain ⟨l, L⟩ := first_gap m.sym m.loopless ord le_rfl (nc ord)
  obtain ⟨w, W⟩ := first_gap m.sym m.loopless rev le_rfl (nc rev)
  refine far_ends m ord L.hi W.hi L.p3 W.p3 ?_
  intro a ha b hb u left right
  obtain ⟨k, hk, pa⟩ := first_two ord start L ha
  obtain ⟨n, hn, qb⟩ :=
    first_two rev (show reverseRank r q = 0 by unfold reverseRank; omega) W hb
  have near {x v : V} {d : ℕ} (walk : Walk U d x v) (h : u = v ∨ U u v) :
      ∃ l ≤ d+1, Walk U l x u := by
    rcases h with rfl | e
    · exact ⟨d, by omega, walk⟩
    exact ⟨d+1, le_rfl, Two.append walk (show Walk U 1 v u from ⟨u, (m.sym u v).mp e, rfl⟩)⟩
  obtain ⟨i, hi, pu⟩ := near pa left
  obtain ⟨j, hj, qu⟩ := near qb right
  exact far (i+j) (by omega) (Two.append pu (walk_back m.sym qu))

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] {r : V → ℕ}

/-- A Hamilton path whose endpoints have graph distance at least seven
suffices for each score from two through transitive capacity. -/
theorem distant_endpoints_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (p q : V)
    (start : r p = 0) (finish : r q + 1 = Fintype.card V)
    (far : ∀ k ≤ 6, ¬ Walk U k p q) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  classical
  have size : 2 ≤ Fintype.card V := by
    by_contra! small
    exact far 0 (by omega) (ord.inj _ (mem_univ _) _ (mem_univ _) (by omega))
  have path : HasPath U univ := ⟨_, ord⟩
  have basic := Track.traceable_no_consecutive U sym loopless path size
  constructor
  · rintro ⟨D, o, rfl⟩
    exact basic.1 D o
  rintro ⟨lo, hi⟩
  rcases lt_or_eq_of_le hi with lt | rfl
  · by_cases small : t ≤ 4
    · exact traceable_through_four U sym loopless path t lo
        (le_min small (hi.trans (by simpa using Pair.capacity_le_card U univ)))
    by_contra miss
    exact Pair.far_path (t := t) ⟨sym, loopless, by omega, lt, miss⟩ ord start finish far
  exact basic.2.2.1

theorem distant_endpoints_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (p q : V)
    (start : r p = 0) (finish : r q + 1 = Fintype.card V)
    (far : ∀ k ≤ 6, ¬ Walk U k p q) : Interval U := by
  intro D E od oe t lo hi
  have spec := distant_endpoints_spectrum U sym loopless ord p q start finish far
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
