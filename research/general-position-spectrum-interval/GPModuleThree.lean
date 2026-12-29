import GPModuleMove
import GPModuleCases
import GPModuleSmall

/-! # Obtaining score three by changing an endpoint

Suppose an old shortest path uses the changed endpoint internally.
If the path to the new sink could be shortened, its new last edge
would be the reverse of the unique old outgoing edge. Its unchanged
prefix would then shorten the original path too. The source case
follows by reversing all the arcs.
-/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} {U D E : Arcs V} {v x y z a b c : V}

/-- A geodesic continuing through v protects the distance to v.
Thus another shortest route to v, passing through y, still witnesses
collinearity after v becomes a sink. -/
private theorem protect_sink (o : Orients U D) (mv : ModuleMove U D E v)
    (sink : ∀ u, ¬ E v u) (unique : ∀ u t, D v u → D v t → u = t)
    (xv : x ≠ v) (yv : y ≠ v) (zv : z ≠ v)
    (via : Between D x y v) (through : Between D x v z) : Between E x y v := by
  obtain ⟨i, j, xy, yv', path⟩ := geo_between via
  have avoid : ¬ Between D x v y := by
    intro bad
    obtain ⟨k, l, p, _, q⟩ := geo_between bad
    have := geo_unique path p
    have := geo_unique xy q
    have := geo_pos yv' yv
    omega
  refine ⟨i, j, (mv.geo xv yv xy avoid).1, mv.sink_walk o sink yv', ?_⟩
  intro k lt walk
  cases k with
  | zero => exact xv walk
  | succ k =>
    obtain ⟨u, pre, uv⟩ := last_arc walk
    have ne : u ≠ v := by rintro rfl; exact sink _ uv
    have old := mv.back xv ne pre
    rcases (o u v).2.2 ((mv.o u v).1 uv) with edge | edge
    · exact path.2 _ lt (append old (show Walk D 1 u v from ⟨v, edge, rfl⟩))
    obtain ⟨m, n, head, tail, all⟩ := geo_between through
    have := geo_unique head path
    cases n with
    | zero => exact zv (show v = z from tail.1).symm
    | succ n =>
      obtain ⟨t, vt, rest⟩ := geo_front tail
      obtain rfl := unique u t edge vt
      exact all.2 (k+n) (by omega) (append old rest.1)

private theorem turn_walk {n : ℕ} (walk : Walk D n x y) : Walk (Bip.rev D) n y x := by
  induction n generalizing x with
  | zero => exact (show x = y from walk).symm
  | succ n ih =>
    obtain ⟨u, xu, rest⟩ := walk
    exact append (ih rest) (show Walk (Bip.rev D) 1 u x from ⟨x, xu, rfl⟩)

private theorem turn_between (bt : Between D x y z) : Between (Bip.rev D) z y x := by
  obtain ⟨i, j, p, q, best⟩ := bt
  exact ⟨j, i, turn_walk q, turn_walk p, fun k lt w => best k (by omega) (turn_walk w)⟩

private theorem protect_source (sym : ∀ u t, U u t ↔ U t u) (o : Orients U D)
    (mv : ModuleMove U D E v) (src : ∀ u, ¬ E u v)
    (unique : ∀ u t, D u v → D t v → u = t)
    (xv : x ≠ v) (yv : y ≠ v) (zv : z ≠ v)
    (via : Between D v y x) (through : Between D z v x) : Between E v y x := by
  have rev : ModuleMove U (Bip.rev D) (Bip.rev E) v :=
    ⟨Bip.orients_rev sym mv.o, fun a b av bv => mv.same b a bv av, .inl src⟩
  exact turn_between (protect_sink (Bip.orients_rev sym o) rev src unique
    xv yv zv (turn_between via) (turn_between through))

/-- When b is the middle vertex, it suffices to preserve both
shortest segments incident to it. -/
private theorem keep_middle (mv : ModuleMove U D E v) (xv : x ≠ v)
    (bv : b ≠ v) (yv : y ≠ v) (left : ¬ Between D x v b) (right : ¬ Between D b v y)
    (bt : Between D x b y) : Between E x b y := by
  obtain ⟨i, j, p, q, all⟩ := geo_between bt
  exact ⟨i, j, (mv.geo xv bv p left).1, (mv.geo bv yv q right).1,
    fun k lt w => all.2 k lt (mv.back xv yv w)⟩

variable [Fintype V] [DecidableEq V] {A B : Finset V} {r s : V → ℕ} {L R w f h : V}

/-- An old collinear triple remains collinear if neither direction
between b and the two other vertices can use v internally. -/
private theorem keep_triple (small : score D ≤ 2) (mv : ModuleMove U D E v)
    (av : a ≠ v) (cv : c ≠ v) (bv : b ≠ v) (ac : a ≠ c) (ab : a ≠ b) (cb : c ≠ b)
    (avoidA : ¬ Between D a v b ∧ ¬ Between D b v a)
    (avoidC : ¬ Between D c v b ∧ ¬ Between D b v c) :
    ¬ General E {v,a,c,b} := by
  intro gen
  have ha : a ∈ ({v,a,c,b} : Finset V) := by simp
  have hb : b ∈ ({v,a,c,b} : Finset V) := by simp
  have hc : c ∈ ({v,a,c,b} : Finset V) := by simp
  rcases score_triples D univ small a (mem_univ _) c (mem_univ _) b (mem_univ _)
      ac ab cb with bt | bt | bt | bt | bt | bt
  · exact gen a ha c hc b hb ac cb ab ((mv.transfer av cv bv bt).resolve_right avoidA.1)
  · exact gen a ha b hb c hc ab cb.symm ac (keep_middle mv av bv cv avoidA.1 avoidC.2 bt)
  · exact gen c hc a ha b hb ac.symm ab cb ((mv.transfer cv av bv bt).resolve_right avoidC.1)
  · exact gen c hc b hb a ha cb ab.symm ac.symm (keep_middle mv cv bv av avoidC.1 avoidA.2 bt)
  · exact gen b hb a ha c hc ab.symm ac cb.symm ((mv.transfer bv av cv bt).resolve_right avoidC.2)
  exact gen b hb c hc a ha cb.symm ac.symm ab.symm
    ((mv.transfer bv cv av bt).resolve_right avoidA.2)

namespace ModuleArc

variable (d : ModuleArc U D A B r s L R w f h)
include d

private theorem unique_out (x y : V) (lx : D L x) (ly : D L y) : x = y := by
  have step (u) (lu : D L u) : u ∈ A ∧ r u = 1 := by
    have hu : u ∈ A ∪ B := by rw [d.cover]; exact mem_univ _
    have left := (mem_union.mp hu).resolve_right fun hB => d.missL u hB ((d.o _ _).1 lu)
    have ne : r u ≠ r L := by
      intro eq
      rw [d.left.inj u left L d.hL eq] at lu
      exact d.loopless L ((d.o L L).1 lu)
    have := d.rL
    have := d.stepA L d.hL u left lu
    exact ⟨left, by omega⟩
  obtain ⟨hx, rx⟩ := step x lx
  obtain ⟨hy, ry⟩ := step y ly
  exact d.left.inj x hx y hy (rx.trans ry.symm)

private theorem unique_in (x y : V) (xr : D x R) (yr : D y R) : x = y := by
  have step (u) (ur : D u R) : u ∈ A ∧ r u + 1 = r R := by
    have hu : u ∈ A ∪ B := by rw [d.cover]; exact mem_univ _
    have left := (mem_union.mp hu).resolve_right fun hB =>
      d.missR u hB ((d.sym u R).mp ((d.o _ _).1 ur))
    have ne : r u ≠ r R := by
      intro eq
      rw [d.left.inj u left R d.hR eq] at ur
      exact d.loopless R ((d.o R R).1 ur)
    have := d.rR
    have := d.left.lt u left
    have := d.stepA u left R d.hR ur
    exact ⟨left, by omega⟩
  obtain ⟨hx, rx⟩ := step x xr
  obtain ⟨hy, ry⟩ := step y yr
  exact d.left.inj x hx y hy (by omega)

/-- From B to L the route via w and R can pass through every c
on the forward segment from w to R. -/
private theorem via_late (hb : b ∈ B) (hc : c ∈ A) (hi : r w < r c)
    (route : Between D w R L) (through : Between D b L z) : Between D b c L := by
  obtain ⟨_, _, bl, _, _⟩ := geo_between through
  obtain ⟨_, wl, len⟩ := d.geoBA_split hb d.hL bl
  obtain ⟨_, _, wr, rl, full⟩ := geo_between route
  have := geo_unique wl full
  have := geo_unique wr (d.geoA d.hw d.hR d.mid.2.le)
  have := d.left.lt c hc
  have := d.rR
  exact ⟨_, _, (d.geoBA hb hc hi.le).1, append (d.geoA hc d.hR (by omega)).1 rl.1,
    fun k lt => bl.2 k (by omega)⟩

/-- From R to B the route via L can pass through every a on the
forward segment from L to w. -/
private theorem via_early (ha : a ∈ A) (hb : b ∈ B) (lo : r a < r w)
    (route : Between D R L b) : Between D R a b := by
  obtain ⟨_, _, rl, lb, full⟩ := geo_between route
  have := geo_unique lb (d.geoAB d.hL hb d.mid.1.le)
  have := d.rL
  exact ⟨_, _, append rl.1 (d.geoA d.hL ha (by omega)).1, (d.geoAB ha hb lo.le).1,
    fun k lt => full.2 k (by omega)⟩

private theorem one_left (small : score D ≤ 2) (mv : ModuleMove U D E L)
    (sink : ∀ u, ¬ E L u) (route : Between D w R L)
    (exclude : ∀ u ∈ A, ∀ t ∈ B, u ≠ L → ¬ Between D u L t)
    (ha : a ∈ A) (hc : c ∈ A) (hb : b ∈ B) (al : a ≠ L) (cl : c ≠ L)
    (lo : r a < r w) (hi : r w < r c) : ¬ General E {L,a,c,b} := by
  intro gen
  have diff (x) (hx : x ∈ A) : x ≠ b := fun eq => disjoint_left.mp d.dis (eq ▸ hx) hb
  have bl := (diff L d.hL).symm
  have avoid (z) (zl : z ≠ L) (bt : Between D b L z) : False :=
    gen b (by simp) c (by simp) L (by simp) (diff c hc).symm cl bl
      (protect_sink d.o mv sink d.unique_out bl cl zl (d.via_late hb hc hi route bt) bt)
  exact keep_triple small mv al cl bl (fun eq => (lo.trans hi).ne (congrArg r eq))
    (diff a ha) (diff c hc) ⟨exclude a ha b hb al, avoid a al⟩
    ⟨exclude c hc b hb cl, avoid c cl⟩ gen

private theorem one_right (small : score D ≤ 2) (mv : ModuleMove U D E R)
    (src : ∀ u, ¬ E u R) (route : ∀ t ∈ B, Between D R L t)
    (exclude : ∀ u ∈ A, ∀ t ∈ B, u ≠ R → ¬ Between D t R u)
    (ha : a ∈ A) (hc : c ∈ A) (hb : b ∈ B) (ar : a ≠ R) (cr : c ≠ R)
    (lo : r a < r w) (hi : r w < r c) : ¬ General E {R,a,c,b} := by
  intro gen
  have diff (x) (hx : x ∈ A) : x ≠ b := fun eq => disjoint_left.mp d.dis (eq ▸ hx) hb
  have rb := diff R d.hR
  have avoid (z) (zr : z ≠ R) (bt : Between D z R b) : False :=
    gen R (by simp) a (by simp) b (by simp) ar.symm (diff a ha) rb
      (protect_source d.sym d.o mv src d.unique_in rb.symm ar zr
        (d.via_early ha hb lo (route b hb)) bt)
  exact keep_triple small mv ar cr rb.symm (fun eq => (lo.trans hi).ne (congrArg r eq))
    (diff a ha) (diff c hc) ⟨avoid a ar, exclude a ha b hb ar⟩
    ⟨avoid c cr, exclude c hc b hb cr⟩ gen

end ModuleArc

/-- When the joined graph is nontraceable and the module has at
least two vertices, the two path orders yield a score-three orientation. -/
theorem module_three (ord : ModuleOrder U A B r s L R w f h) :
    ∃ E, Orients U E ∧ score E = 3 := by
  obtain ⟨D, d⟩ := module_arc ord
  by_cases small : score D ≤ 2
  · rcases d.cases small with ⟨route, exclude⟩ | ⟨route, exclude⟩
    · obtain ⟨E, mv, sink⟩ := d.sink
      refine ⟨E, mv.o, le_antisymm ?_ (module_move_lower d mv (.inl rfl))⟩
      by_contra! big
      obtain ⟨a, ha, c, hc, b, hb, al, cl, lo, hi, gen⟩ :=
        module_reduce d small mv (.inl ⟨rfl, sink, route⟩) big
      exact d.one_left small mv sink route exclude ha hc hb al cl lo hi gen
    obtain ⟨E, mv, src⟩ := d.source
    refine ⟨E, mv.o, le_antisymm ?_ (module_move_lower d mv (.inr rfl))⟩
    by_contra! big
    obtain ⟨a, ha, c, hc, b, hb, ar, cr, lo, hi, gen⟩ :=
      module_reduce d small mv (.inr ⟨rfl, exclude⟩) big
    exact d.one_right small mv src route exclude ha hc hb ar cr lo hi gen
  exact ⟨D, d.o, le_antisymm d.small (by omega)⟩

end GPInterval.Rank.Pair.Top
