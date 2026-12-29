import GPAlmostFailure
import GPAlmostEntry

/-! # Distances and late neighbours forced by the outward cut

The first failure gives one path vertex with short access to each
remaining clique vertex and a shortest route to the omitted vertex
through x. This starting point must follow the last contact c.
Transfer its short routes to each point up to c, then apply the
first-entry construction separately at each such point.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {P X : Finset V}
    {z e x p c a : V} {r : V → ℕ} {t d D : ℕ}

private theorem out_forward (ctx : LeafCtx U t z X P r e x p) (ha : a ∈ P) :
    Two.Geo (Step U (insert x P) r) a x (r x - r a) := by
  have := ctx.ord.lt a ha
  have := ctx.next
  have rank := step_rank ctx.ext
  have xq : x ∈ insert x P := mem_insert_self ..
  refine ⟨walk_up rank (mem_insert_of_mem ha) xq (by omega), ?_⟩
  intro l lt w
  have := (walk_bound rank xq w).2
  omega

/-- If a shortest route to a contact passes through the appended
vertex x, the starting point a is later than the last contact c. -/
private theorem after_contact (ctx : LeafCtx U t z X P r e x p)
    (last : LastHit U P r z c) (ha : a ∈ P)
    (geo : Two.Geo (Step U (insert x P) r) a x d)
    (least : LeastHit U P r x z a (d + D)) : r c < r a := by
  by_contra! early
  have short := step_walk_up ctx.ext (mem_insert_of_mem ha) (mem_insert_of_mem last.mem) early
  have le := least.2 _ ⟨c, last.mem, last.adj, short⟩
  have len := Two.geo_unique geo (out_forward ctx ha)
  have := ctx.ord.lt c last.mem
  have := ctx.next
  omega

/-- The minimum distance from x to a contact splits at every point
up to c. Each other clique vertex has a neighbour strictly after c. -/
theorem almost_out (ctx : LeafCtx U t z X P r e x p) (last : LastHit U P r z c) :
    ∃ D, OutDist U X P r x z c D := by
  obtain ⟨a, ha, d, D, geo, hit, least, reach⟩ :=
    almost_failure ctx ctx.ord ctx.ext (k := 0) (fun _ _ => rfl)
  have late := after_contact ctx last ha geo least
  have len := Two.geo_unique geo (out_forward ctx ha)
  have best : LeastHit U P r x z x D := by
    refine ⟨hit, ?_⟩
    rintro n ⟨j, hj, zj, w⟩
    have le := least.2 _ ⟨j, hj, zj, Two.append geo.1 w⟩
    omega
  have via (b : V) (hb : b ∈ P) (early : r b ≤ r c) :
      ∃ m f, Two.Geo (Step U (insert x P) r) x b m ∧ Hit U P r x z b f ∧ m + f = D := by
    have forward := walk_up (step_rank ctx.ord) hb ha (early.trans_lt late)
    have bx := out_forward ctx hb
    have access (y : V) (hy : y ∈ X.erase x) : Via U P r b y (r x - r b) := by
      obtain ⟨j, hj, jy, n, small, w⟩ := reach y hy
      have := ctx.next
      have := ctx.ord.lt a ha
      exact ⟨j, hj, jy, (r a - r b) + n, by omega, Two.append forward w⟩
    rcases almost_entry ctx ctx.ext hb bx access with ⟨_, _, h⟩ | ⟨m, f, path, hf, h⟩
    · exact (early.not_gt (after_contact ctx last hb bx h)).elim
    exact ⟨m, f, path, hf, le_antisymm (h.2 _ best.1) (best.2 _ h.1)⟩
  refine ⟨D, best, via, ?_⟩
  intro y hy
  obtain ⟨l, hl, ly, n, small, w⟩ := reach y hy
  refine ⟨l, hl, ly, ?_⟩
  by_contra! early
  obtain ⟨m, f, _, ⟨j, hj, zj, tail⟩, eq⟩ := via l hl early
  have pre := step_walk_sub (subset_insert x P) (k := 0) (s := r) (fun _ _ => rfl) w
  have le := least.2 _ ⟨j, hj, zj, Two.append pre tail⟩
  omega

end GPInterval.Rank.Pair.Top
