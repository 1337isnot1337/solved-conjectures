import GPScatteredPlacement
import GPScatteredGeometry
import GPScatteredStart
import GPScatteredTransfer
import GPScatteredGrowth
import GPScatteredLow
import GPScatteredNext
import GPScatteredHigh
import GPEndSegments

/-!
# Traceable graphs with a separating pair

After the earlier reductions, a component I ∪ M occupies two stretches
of the path and B occupies the third. A noncomplete I gives two
anticomplete ends. When I is a clique, three constructions give
orientations of I ∪ M whose scores and reachability allow transfer.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {r : V → ℕ} {I M B : Finset V} {p q : V} {t : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem not_complete {H : Finset V} (h : ContainsP3 U H) : ¬ Clique U H := by
  obtain ⟨a, ha, _, _, c, hc, _, _, ac, no⟩ := h
  exact fun cl => no (cl _ ha _ hc ac)

/-- Both noncomplete ends give all lower scores. For a higher missing
score the capacity crossing would yield a cluster graph containing I. -/
private theorem first_clique (m : MissingDegree U t) (sc : Scattered U r I M B p q)
    (right : ContainsP3 U B) : Clique U I := by
  by_contra left
  rcases le_or_gt t (cap U I + cap U B) with hi | high
  · have sep (x) (hx : x ∈ I) (y) (hy : y ∈ B) : ¬ U x y :=
      sc.sep x (mem_union_left _ hx) y hy
    have non := not_complete right
    rw [sc.fst] at left
    rw [sc.snd] at non
    rw [sc.fst, sc.snd] at hi sep
    have := sc.gap
    have := sc.lt q
    exact end_segments m sc.ord (by unfold reverseRank; omega) left non sep hi
  obtain ⟨s, ord, back, _⟩ := sc.backward m.sym
  obtain ⟨j, _, _, no, _⟩ := scattered_growth m sc right high ord back
  have path : HasPath U I := ⟨_, sc.fst.symm ▸ front_order sc.ord _ (sc.lt p).le⟩
  obtain ⟨a, ha, b, hb, c, hc, edges⟩ := (clique_or_path m.sym path).resolve_left left
  exact no ⟨a, mem_union_left _ ha, b, mem_union_left _ hb, c, mem_union_left _ hc, edges⟩

/-- The low construction reaches the whole fixed side. The first-entry
and clique-suffix constructions allow an unreachable part, costing
respectively one less than the initial clique or at most its size. -/
theorem scattered_impossible (m : MissingDegree U t) (sc : Scattered U r I M B p q) : False := by
  have path : HasPath U univ := ⟨_, sc.ord⟩
  have bd := sc.boundary m.sym
  have ne := sc.ne m.sym
  have p3 := boundary_p3 m path bd ne
  have cl := first_clique m sc p3
  obtain ⟨w, six⟩ := scattered_start m sc bd ne
  obtain ⟨x, hx, xp⟩ := component_touches m path bd ne
  have adj : ∃ x ∈ insert q B, U x p := ⟨x, mem_insert_of_mem hx, xp⟩
  have base := sc.transfer_cut m
  have k : 0 < I.card := by rw [sc.fst, card_front sc.ord _ (sc.lt p).le]; exact sc.left
  obtain ⟨s, ord, back, start⟩ := sc.backward m.sym
  by_cases low : t ≤ I.card + cap U B
  · let j := max (min 2 I.card) (t - cap U B)
    obtain ⟨F, o, two, jl, ju, reach⟩ := scattered_low m.sym m.loopless cl ord sc.dis
      sc.hit start j (by unfold j; omega) (by unfold j; omega) (by unfold j; omega)
    refine m.miss (scattered_transfer base adj sc.no_q p3 o
      (by unfold j at ju; omega) (by unfold j at jl; omega) two ?_)
    intro T sub avoids
    right; right
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨n, walk⟩ := reach v (sub hv)
    exact avoids v hv n walk
  by_cases next : t = I.card + cap U B + 1
  · obtain ⟨F, o, first, last, small⟩ := scattered_next m.sym m.loopless cl ord sc.dis sc.hit start
    refine m.miss (scattered_transfer base adj sc.no_q p3 o (by omega) (by omega) (by omega) ?_)
    intro T sub avoids
    have := small T sub avoids
    omega
  have high : cap U I + cap U B < t := by rw [clique_cap m.sym m.loopless cl]; omega
  obtain ⟨j, ε, _, cluster, cases, eq⟩ := scattered_growth m sc p3 high ord back
  have bound : ε ≤ 1 := by rcases cases with h | ⟨h, _⟩ <;> omega
  have top := sc.upper m p3
  have qm : q ∉ M := by rw [sc.mid]; omega
  obtain ⟨F, o, lower, upper, reach⟩ := scattered_high m.sym m.loopless ord sc.dis start qm
    (by omega : 0 < j) (by omega : j + ε ≤ M.card) cluster cases
  refine m.miss (scattered_transfer base adj sc.no_q p3 o (by omega) (by omega) (by omega) ?_)
  intro T sub avoids
  have inside : T ⊆ I := by
    intro v hv
    refine (mem_union.mp (sub hv)).resolve_right fun hm => ?_
    obtain ⟨n, walk⟩ := reach v hm
    exact avoids v hv n walk
  have := card_le_card inside
  omega

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite simple graph with a spanning path and two distinct
vertices whose removal disconnects the graph attains exactly the
scores from two through its comparability capacity. -/
theorem two_cut_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (p q : V) (pq : p ≠ q) (cut : DisconnectedOn U ((univ.erase p).erase q)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  have size : 2 ≤ Fintype.card V := (card_pair pq).symm.trans_le (card_le_univ _)
  have basic := Track.traceable_no_consecutive U sym loopless path size
  constructor
  · rintro ⟨D, o, rfl⟩
    exact basic.1 D o
  rintro ⟨lo, hi⟩
  rcases eq_or_lt_of_le hi with rfl | lt
  · exact basic.2.2.1
  by_cases low : t ≤ 4
  · have bound : cap U univ ≤ Fintype.card V := by simpa using Pair.capacity_le_card U univ
    exact traceable_through_four U sym loopless path t lo (le_min low (hi.trans bound))
  by_contra missing
  have m : Pair.MissingDegree U t := ⟨sym, loopless, by omega, lt, missing⟩
  obtain ⟨_, _, _, _, _, _, sc⟩ := Pair.scattered_placement m path p q pq cut
  exact Pair.scattered_impossible m sc

theorem two_cut_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (p q : V) (pq : p ≠ q) (cut : DisconnectedOn U ((univ.erase p).erase q)) : Interval U := by
  intro D E od oe t lo hi
  have spec := two_cut_spectrum U sym loopless path p q pq cut
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
