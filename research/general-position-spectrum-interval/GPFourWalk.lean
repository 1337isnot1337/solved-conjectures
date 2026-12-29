import GPFourOrder

/-!
# Walks in the three endpoint orientations

Fix the first endpoint as a sink. Reversing the order on the remaining
vertices reverses every walk between them. Moving the sink from the
last endpoint to the first instead keeps each old shortest path to the
first endpoint as a walk.
-/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A : Finset V} {b v x y L p q w R z t : V}
    {r : V → ℕ} {n : ℕ}

theorem FourSide.to_sink (d : FourSide U D A b v r) (hx : x ∈ A) (edge : U x v) :
    Walk (sideWithSink U D A b) 1 x v := by
  have step := ((d.o x v).2.2 edge).resolve_right fun vx => d.sink x (.inl ⟨vx,d.hv,hx⟩)
  exact ⟨v,.inl ⟨step,hx,d.hv⟩,rfl⟩

/-- A walk ending away from the sinks also starts away from them. -/
private theorem avoids (d : FourSide U D A b v r) (hy : y ∈ A) (yv : y ≠ v)
    (walk : Walk (sideWithSink U D A b) n x y) : x ∈ A ∧ x ≠ v := by
  cases n with
  | zero => rw [show x = y from walk]; exact ⟨hy,yv⟩
  | succ n =>
    obtain ⟨u,e,_⟩ := walk
    exact ⟨e.elim (fun h => h.2.1) (fun h => h.1),fun eq => d.sink u (eq ▸ e)⟩

theorem four_reverse_walk (sym : ∀ x y, U x y ↔ U y x) (ord : PathOrder U A r)
    (hp : p ∈ A) (pl : p ≠ L)
    (d : FourSide U D A b L (fun x => A.card - 1 - r x)) (e : FourSide U E A b L r)
    (path : Walk (sideWithSink U E A b) n z p) : Walk (sideWithSink U D A b) n p z := by
  suffices ∀ x, Walk (sideWithSink U E A b) n x p → Walk (sideWithSink U D A b) n p x from
    this z path
  clear path
  induction n with
  | zero => exact fun x walk => (show x = p from walk).symm
  | succ n ih =>
    rintro x ⟨y,xy,tail⟩
    obtain ⟨hy,yl⟩ := avoids e hp pl tail
    have old := xy.resolve_right fun h => e.out (h.2.1 ▸ hy)
    have hx := old.2.1
    have xl : x ≠ L := fun eq => e.sink y (eq ▸ xy)
    obtain ⟨edge,step⟩ := (e.inner x hx y hy xl yl).mp old.1
    have rev : D y x := by
      refine (d.inner y hy x hx yl xl).mpr ⟨(sym _ _).mp edge,?_⟩
      have := ord.lt x hx
      have := ord.lt y hy
      omega
    exact append (ih y tail) (show Walk (sideWithSink U D A b) 1 y x from
      ⟨x,.inl ⟨rev,hy,hx⟩,rfl⟩)

/-- The first orientation reverses walks in the third away from L and b. -/
theorem four_turn (ord : FourOrder U A b r L p q w R)
    (d : FourSide U D A b L (fun x => A.card - 1 - r x)) (e : FourSide U E A b L r)
    (path : Walk (sideWithSink U E A b) n w p) : Walk (sideWithSink U D A b) n p w := by
  have pl : p ≠ L := by
    intro eq
    have := congrArg r eq
    have := ord.rp
    have := ord.rL
    omega
  exact four_reverse_walk ord.sym ord.ord ord.hp pl d e path

/-- A shortest route to L in the second orientation cannot visit R.
Only the last arc touches L, and it still points into L in the third. -/
theorem FourSide.survives (d : FourSide U D A b R r)
    (e : FourSide U E A b L r) (lr : L ≠ R)
    (g : Geo (sideWithSink U D A b) w L n) : Walk (sideWithSink U E A b) n w L := by
  suffices ∀ x, Geo (sideWithSink U D A b) x L n → Walk (sideWithSink U E A b) n x L from
    this w g
  clear g
  induction n with
  | zero => exact fun _ geo => geo.1
  | succ n ih =>
    intro x geo
    obtain ⟨y,xy,tail⟩ := geo_front geo
    obtain ⟨hy,yr⟩ := avoids d e.hv lr tail.1
    have old := xy.resolve_right fun h => d.out (h.2.1 ▸ hy)
    have hx := old.2.1
    have xr : x ≠ R := fun eq => d.sink y (eq ▸ xy)
    by_cases yl : y = L
    · subst y
      have len := geo_unique tail (geo_zero _ _)
      subst n
      exact e.to_sink hx ((d.o x L).1 old.1)
    have xl : x ≠ L := fun eq => geo.2 0 (by omega) eq
    have step := (d.inner x hx y hy xr yr).mp old.1
    exact ⟨y,.inl ⟨(e.inner x hx y hy xl yl).mpr step,hx,hy⟩,ih y tail⟩

theorem four_transfer (ord : FourOrder U A b r L p q w R)
    (d : FourSide U D A b R r) (e : FourSide U E A b L r)
    (g : Geo (sideWithSink U D A b) w L n) : Walk (sideWithSink U E A b) n w L := by
  have lr : L ≠ R := by
    intro eq
    have := congrArg r eq
    have := ord.rL
    have := ord.mid
    omega
  exact d.survives e lr g

/-- Exiting the order at t reaches z before a route through w can do so. -/
theorem four_early_exit (d : FourSide U D A b v r)
    (hx : x ∈ A) (ht : t ∈ A) (hw : w ∈ A) (xv : x ≠ v) (tv : t ≠ v) (wv : w ≠ v)
    (xt : r x ≤ r t) (tw : r t < r w) (wz : w ≠ z)
    (edge : Walk (sideWithSink U D A b) 1 t z) :
    ¬ Between (sideWithSink U D A b) x w z := by
  intro bet
  obtain ⟨i, j, gx, gz, g⟩ := geo_between bet
  have := geo_unique gx (d.forward x hx w hw xv wv (xt.trans tw.le))
  have := geo_pos gz wz
  have pre := d.forward x hx t ht xv tv xt
  exact g.2 (r t - r x + 1) (by omega) (Two.append pre.1 edge)

theorem four_end_walk (ord : PathOrder U A r)
    (hR : R ∈ A) (rR : r R+1 = A.card) (hx : x ∈ A) (lt : r x < r R)
    (d : FourSide U D A b R r) : Walk (sideWithSink U D A b) (r R - r x) x R := by
  obtain ⟨t, ht, rt⟩ := ord.onto (r R - 1) (by omega)
  have tr : t ≠ R := ne_of_apply_ne r (by omega)
  have pre := d.forward x hx t ht (ne_of_apply_ne r lt.ne) tr (by omega)
  have last := d.to_sink ht (ord.next t ht R hR (by omega))
  rw [show r R - r x = r t - r x + 1 by omega]
  exact Two.append pre.1 last

end GPInterval.Rank.Pair.Top

/-!
# Compatible triples containing an endpoint sink

The endpoint v and the added vertex b are sinks. A forbidden triple in
{x,y,v,b} must therefore start at x or y, pass through the other vertex,
and end at one of the two sinks.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {E : Arcs V} {x y v b : V}

private theorem no_departure {n : ℕ} (sink : ∀ z, ¬ E x z) (xy : x ≠ y) :
    ¬ Walk E n x y := by
  cases n with
  | zero => exact xy
  | succ n =>
    rintro ⟨z, edge, _⟩
    exact sink z edge

private theorem two_sinks [DecidableEq V] (sv : ∀ z, ¬ E v z) (sb : ∀ z, ¬ E b z)
    (xv : x ≠ v) (yv : y ≠ v) (xb : x ≠ b) (yb : y ≠ b) (xy : x ≠ y) :
    General E (insert b {x,y,v}) ↔
    ¬ (Between E x y v ∨ Between E x y b ∨ Between E y x v ∨ Between E y x b) := by
  constructor
  · intro g
    have hx : x ∈ insert b ({x,y,v} : Finset V) := by simp
    have hy : y ∈ insert b ({x,y,v} : Finset V) := by simp
    have hv : v ∈ insert b ({x,y,v} : Finset V) := by simp
    have hb : b ∈ insert b ({x,y,v} : Finset V) := mem_insert_self ..
    rintro (h | h | h | h)
    · exact g x hx y hy v hv xy yv xv h
    · exact g x hx y hy b hb xy yb xb h
    · exact g y hy x hx v hv xy.symm xv yv h
    exact g y hy x hx b hb xy.symm xb yb h
  intro none u hu w hw t ht uw wt ut via
  have start {p q : V} {n : ℕ} (hp : p ∈ insert b ({x,y,v} : Finset V))
      (ne : p ≠ q) (walk : Walk E n p q) : p = x ∨ p = y := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | h | h | rfl
    · exact (no_departure sb ne walk).elim
    · exact .inl h
    · exact .inr h
    exact (no_departure sv ne walk).elim
  obtain ⟨_, _, l, r, _⟩ := Two.geo_between via
  have first := start hu uw l.1
  have middle := start hw wt r.1
  simp only [mem_insert, mem_singleton] at ht
  grind

variable [DecidableEq V] {U D : Arcs V} {A : Finset V} {r : V → ℕ}
    (d : FourSide U D A b v r)
include d

/-- If no three vertices of A can be selected with the added sink, every
test pair produces a shortest route through one member to one sink. -/
theorem FourSide.fail (hx : x ∈ A) (hy : y ∈ A) (xv : x ≠ v) (yv : y ≠ v)
    (xy : x ≠ y) (small : sinkScore U D A b < 3) :
    Between (sideWithSink U D A b) x y v ∨ Between (sideWithSink U D A b) x y b ∨
    Between (sideWithSink U D A b) y x v ∨ Between (sideWithSink U D A b) y x b := by
  by_contra none
  have sb : ∀ z, ¬ sideWithSink U D A b b z := by
    intro z
    simp [sideWithSink, restricted, d.out]
  have gen := (two_sinks d.sink sb xv yv (ne_of_mem_of_not_mem hx d.out)
    (ne_of_mem_of_not_mem hy d.out) xy).mpr none
  have sub : ({x,y,v} : Finset V) ⊆ A :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr d.hv))
  have bound := sinkScore_bound U D A b _ sub gen
  rw [card_insert_of_notMem (by simp [xy, xv]), card_pair yv] at bound
  exact small.not_ge bound

/-- With x also a sink, only y can start a nontrivial walk in the selection. -/
theorem FourSide.leaf (hx : x ∈ A) (hy : y ∈ A) (xv : x ≠ v) (yv : y ≠ v)
    (xy : x ≠ y) (sink : ∀ z, ¬ sideWithSink U D A b x z) : 3 ≤ sinkScore U D A b := by
  by_contra! small
  rcases d.fail hx hy xv yv xy small with
    ⟨_, _, p, _, _⟩ | ⟨_, _, p, _, _⟩ | ⟨_, _, _, p, _⟩ | ⟨_, _, _, p, _⟩
  · exact no_departure sink xy p
  · exact no_departure sink xy p
  · exact no_departure sink xv p
  exact no_departure sink (ne_of_mem_of_not_mem hx d.out) p

end GPInterval.Rank.Pair.Top
