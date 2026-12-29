import GPAlmostStep

/-! # The interval of ranks forced by the two cuts

Starting from an accessible vertex, follow a shortest walk to a
neighbour of z. The endpoint must be the last neighbour c. This fixes
the relevant interval by the inequality r c + 1 ≤ r i + D.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U : Arcs V} {P X : Finset V} {r : V → ℕ}
    {z x c a b : V} {d D n : ℕ}

variable [DecidableEq V]

/-- A walk to a contact shorter than D cannot visit x. -/
private theorem short_hit_walk (least : LeastHit U P r x z x D)
    (ha : a ∈ P) (hb : b ∈ P) (zb : U z b)
    (w : Walk (Step U (insert x P) r) n a b) (short : n < D) :
    Walk (Step U P r) n a b := by
  induction n generalizing a with
  | zero => exact w
  | succ n ih =>
    obtain ⟨v, av, tail⟩ := w
    have hv : v ∈ P := by
      rcases mem_insert.mp av.2.1 with eq | hv
      · subst v
        have := least.2 n ⟨b, hb, zb, tail⟩
        omega
      exact hv
    exact ⟨v, ⟨ha, hv, av.2.2⟩, ih hv tail (by omega)⟩

/-- All the short routes from the clique can be extended by the same walk. -/
private theorem extend_access (acc : Access U X P r x a d)
    (w : Walk (Step U P r) n a b) : Access U X P r x b (d+n) := by
  intro y hy
  obtain ⟨j, hj, yj, l, bound, route⟩ := acc y hy
  exact ⟨j, hj, yj, l+n, by omega, Two.append route w⟩

/-- Every contact up to c has the same distance from x. -/
theorem OutDist.contact_geo (out : OutDist U X P r x z c D)
    (ha : a ∈ P) (za : U z a) (le : r a ≤ r c) :
    Two.Geo (Step U (insert x P) r) x a D := by
  obtain ⟨m, f, geo, _, eq⟩ := out.via a ha le
  have := out.least.2 m ⟨a, ha, za, geo.1⟩
  rwa [show D = m by omega]

variable [Fintype V] {e p : V} {t : ℕ}

/-- A contact strictly before c would have a one-edge entry from z,
contradicting the inward distance bound if it were accessible. -/
theorem almost_no_contact (ctx : LeafCtx U t z X P r e x p)
    (last : LastHit U P r z c)
    (out : OutDist U X P r x z c D) (inn : InDist U X P r x z c)
    (ha : a ∈ P) (za : U z a) (lt : r a < r c) : ¬ Access U X P r x a D := by
  intro acc
  have := inn.lower a ha lt D (out.contact_geo ha za lt.le) acc 1
    ⟨a, ha, za, 0, le_rfl, rfl⟩
  have := ctx.ord.lt _ last.mem
  omega

/-- If a is accessible, a shortest route through a to a contact ends
at c. Indeed the final segment is shorter than D and stays in P, so
the contact itself inherits accessibility. -/
private theorem nearest_last (ctx : LeafCtx U t z X P r e x p)
    (last : LastHit U P r z c)
    (out : OutDist U X P r x z c D) (inn : InDist U X P r x z c)
    (ha : a ∈ P) (ac : r a < r c)
    (geo : Two.Geo (Step U (insert x P) r) x a d) (acc : Access U X P r x a d) :
    d + (r c - r a) = D := by
  obtain ⟨m, f, first, ⟨j, hj, zj, w⟩, eq⟩ := out.via a ha ac.le
  have md := Two.geo_unique first geo
  have pos := Two.geo_pos geo (show x ≠ a from fun h =>
    (ctx.ord.lt x (h.symm ▸ ha)).ne ctx.next)
  have tail := short_hit_walk out.least ha hj zj w (by omega)
  have jc : r j = r c := by
    refine (last.last j hj zj).eq_or_lt.resolve_right ?_
    intro lt
    apply almost_no_contact ctx last out inn hj zj lt
    rw [show D = d+f by omega]
    exact extend_access acc tail
  have bound := (walk_bound (step_rank ctx.ord) hj tail).2
  have route := step_walk_up ctx.ext (mem_insert_of_mem ha) (mem_insert_of_mem last.mem) ac.le
  have := out.least.2 _ ⟨c, last.mem, last.adj, Two.append geo.1 route⟩
  omega

/-- Between a and c extend the accessibility witnesses forward. Before
a extend the proposed route from z forward instead. Both give the
same linear lower bound. -/
private theorem inward_bound (ctx : LeafCtx U t z X P r e x p)
    (last : LastHit U P r z c)
    (out : OutDist U X P r x z c D) (inn : InDist U X P r x z c)
    (ha : a ∈ P) (ac : r a < r c)
    (geo : Two.Geo (Step U (insert x P) r) x a d) (acc : Access U X P r x a d)
    (eq : d + (r c - r a) = D) {i : V} (hi : i ∈ P) (ic : r i < r c)
    (route : Enter U P r z i n) :
    1 + P.card - r c + d + r i ≤ n + r a := by
  rcases le_total (r a) (r i) with ai | ia
  · have gi : Two.Geo (Step U (insert x P) r) x i (d + (r i - r a)) := by
      refine ⟨Two.append geo.1 (step_walk_up ctx.ext (mem_insert_of_mem ha)
        (mem_insert_of_mem hi) ai), ?_⟩
      intro k short w
      have finish := step_walk_up ctx.ext (mem_insert_of_mem hi)
        (mem_insert_of_mem last.mem) ic.le
      have := out.least.2 _ ⟨c, last.mem, last.adj, Two.append w finish⟩
      omega
    have ai' := extend_access acc (step_walk_up ctx.ord ha hi ai)
    have := inn.lower i hi ic _ gi ai' n route
    omega
  obtain ⟨j, hj, zj, l, len, w⟩ := route
  have end' := Two.append w (step_walk_up ctx.ord hi ha ia)
  have := inn.lower a ha ac _ geo acc (l + (r a - r i) + 1)
    ⟨j, hj, zj, _, le_rfl, end'⟩
  omega

/-- Each other member of the terminal clique sees the interval of ranks
immediately below the last contact. No vertex later on P sees it. -/
theorem almost_algebra (ctx : LeafCtx U t z X P r e x p)
    (last : LastHit U P r z c)
    (out : OutDist U X P r x z c D) (inn : InDist U X P r x z c)
    {q : V} (hq : q ∈ P) (zq : U z q) (lt : r q < r c) :
    D ≤ r c + 1 ∧
    (∀ y ∈ X.erase x, ∃ j ∈ P, U y j ∧ r c + 1 ≤ r j + D ∧ r j < r c) ∧
    (∀ l ∈ P, r c < r l → ∀ j ∈ P, r c + 1 ≤ r j + D → r j < r c → ¬ U l j) := by
  obtain ⟨a, ha, ac, d, geo, acc⟩ := inn.some
  have eq := nearest_last ctx last out inn ha ac geo acc
  have bound := ctx.ord.lt c last.mem
  refine ⟨?_, ?_, ?_⟩
  · have contact : Enter U P r z q 1 := ⟨q, hq, zq, 0, le_rfl, rfl⟩
    have := inward_bound ctx last out inn ha ac geo acc eq hq lt contact
    omega
  · intro y hy
    obtain ⟨j, hj, yj, l, len, w⟩ := acc y hy
    have rise := (walk_bound (step_rank ctx.ord) ha w).2
    refine ⟨j, hj, yj, by omega, ?_⟩
    by_contra! cj
    have via := Two.append (step_walk_up ctx.ord last.mem hj cj) w
    have := inn.lower a ha ac _ geo acc (r j - r c + l + 1)
      ⟨c, last.mem, last.adj, _, le_rfl, via⟩
    have := ctx.ord.lt j hj
    omega
  · intro l hl cl j hj low jc adj
    have chord : Step U P r l j := ⟨hl, hj, adj, by omega, by omega⟩
    have route : Enter U P r z j (r l - r c + 2) :=
      ⟨c, last.mem, last.adj, r l - r c + 1, le_rfl,
        Two.append (step_walk_up ctx.ord last.mem hl cl.le)
          (show Walk (Step U P r) 1 l j from ⟨j, chord, rfl⟩)⟩
    have := inward_bound ctx last out inn ha ac geo acc eq hj jc route
    have := ctx.ord.lt l hl
    omega

end GPInterval.Rank.Pair.Top
