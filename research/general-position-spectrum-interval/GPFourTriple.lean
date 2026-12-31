import GPFourWalk

/-!
# The orientation from the final vertex towards the first successor

Make L a sink and follow the order backwards on the other vertices.
If the two sinks cannot be selected with p and R, the only possible
obstruction runs from p through R to the added sink. Its last step
before R supplies the chord for the next orientation.
-/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A : Finset V} {r : V → ℕ}
    {b L p q w R x y z : V}

/-- The first test only needs an internal last contact of rank
at least two. The first and last contacts may coincide. -/
theorem four_initial [DecidableEq V] (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U A r)
    (hL : L ∈ A) (rL : r L = 0) (hp : p ∈ A) (rp : r p = 1)
    (hR : R ∈ A) (rR : r R+1 = A.card) (hz : z ∈ A) (zb' : U z b)
    (lo : 2 ≤ r z) (hi : r z < r R) (last : ∀ u ∈ A, U u b → r u ≤ r z)
    (chord : ∃ x ∈ A, U x L ∧ 1 < r x)
    (d : FourSide U D A b L (fun x => A.card - 1 - r x)) (e : FourSide U E A b L r)
    (small : sinkScore U D A b < 3) :
    (∃ i ∈ A, U i R ∧ 0 < r i ∧ r i < r z) ∧
      ∀ n, Walk (sideWithSink U E A b) n z p → r R - r z + 1 ≤ n := by
  have pl : p ≠ L := ne_of_apply_ne r (by omega)
  have pr : p ≠ R := ne_of_apply_ne r (by omega)
  have rl : R ≠ L := ne_of_apply_ne r (by omega)
  have pb := ne_of_mem_of_not_mem hp d.out
  have rb := ne_of_mem_of_not_mem hR d.out
  have down {x y} (hx : x ∈ A) (hy : y ∈ A) (pos : 0 < r y) (le : r y ≤ r x) :
      Geo (sideWithSink U D A b) x y (r x - r y) := by
    have xl : x ≠ L := ne_of_apply_ne r (by omega)
    have yl : y ≠ L := ne_of_apply_ne r (by omega)
    have := ord.lt x hx
    have g := d.forward x hx y hy xl yl (by omega)
    rwa [show A.card - 1 - r y - (A.card - 1 - r x) = r x - r y by omega] at g
  have zb : Walk (sideWithSink U D A b) 1 z b := ⟨b,.inr ⟨hz,rfl,zb'⟩,rfl⟩
  have rz := down hR hz (by omega) (by omega)
  have rpGeo := down hR hp (by omega) (by omega)
  have target : Geo (sideWithSink U D A b) R b (r R - r z + 1) := by
    refine ⟨append rz.1 zb,?_⟩
    intro n lt walk
    cases n with
    | zero => exact rb walk
    | succ n =>
      obtain ⟨u,front,exit⟩ := last_arc walk
      obtain ⟨hu,_,ub⟩ := exit.resolve_left (fun e => d.out e.2.2)
      have upper := last u hu ub
      have pos : 0 < r u := Nat.pos_of_ne_zero fun eq =>
        d.miss (ord.inj _ hu _ hL (eq.trans rL.symm) ▸ ub)
      exact (down hR hu pos (by omega)).2 n (by omega) front
  rcases d.fail hp hR pl rl pr small with via | via | via | via
  · obtain ⟨j,k,u,v,g⟩ := geo_between via
    have := geo_pos u pr
    have := geo_pos v rl
    have edge := (sym L p).mp (ord.next L hL p hp (by omega))
    exact (g.2 1 (by omega) (d.to_sink hp edge)).elim
  · obtain ⟨j,k,a,b',g⟩ := geo_between via
    have := geo_pos a pr
    have := geo_unique b' target
    constructor
    · cases j with
      | zero => omega
      | succ j =>
        obtain ⟨i,pi,ir⟩ := last_arc a.1
        have il : i ≠ L := fun eq => d.sink R (eq ▸ ir)
        obtain ⟨edge,hi,_⟩ := ir.resolve_right (fun w => rb w.2.1)
        have diff : r i ≠ r L := fun eq => il (ord.inj _ hi _ hL eq)
        refine ⟨i,hi,(d.o _ _).1 edge,by omega,?_⟩
        by_contra! le
        have := ord.lt i hi
        exact g.2 (j + (r i - r z) + 1) (by omega)
          (append (append pi (down hi hz (by omega) le).1) zb)
    intro n walk
    by_contra! lt
    exact g.2 (n + 1) (by omega) (append (four_reverse_walk sym ord hp pl d e walk) zb)
  · obtain ⟨j,k,u,v,g⟩ := geo_between via
    have := geo_unique u rpGeo
    have := geo_pos v pl
    obtain ⟨x,hx,edge,early⟩ := chord
    have := ord.lt x hx
    have walk := down hR hx (by omega) (by omega)
    exact (g.2 (r R - r x + 1) (by omega) (append walk.1 (d.to_sink hx edge))).elim
  obtain ⟨j,k,u,v,g⟩ := geo_between via
  have := geo_unique u rpGeo
  have := geo_pos v pb
  have := geo_unique g target
  omega

/-- Failure of the first test gives a chord into R from before the last
contact. It also gives a lower bound in the forward orientation on every
walk from the last contact to the first successor. -/
theorem four_first [DecidableEq V] (ord : FourOrder U A b r L p q w R)
    (d : FourSide U D A b L (fun x => A.card - 1 - r x))
    (e : FourSide U E A b L r) (chord : ∃ x ∈ A, U x L ∧ 1 < r x)
    (small : sinkScore U D A b < 3) :
    (∃ i ∈ A, U i R ∧ r i < r w) ∧
      ∀ n, Walk (sideWithSink U E A b) n w p → r R - r w + 1 ≤ n := by
  obtain ⟨edge,lower⟩ := four_initial ord.sym ord.ord ord.hL ord.rL ord.hp ord.rp ord.hR
    ord.rR ord.hw ord.wb (by have := ord.mid; omega) ord.mid.2.2 ord.last chord d e small
  obtain ⟨i,hi,ir,_,lt⟩ := edge
  exact ⟨⟨i,hi,ir,lt⟩,lower⟩

end GPInterval.Rank.Pair.Top

/-! # Moving the endpoint sink

With R a sink, failure of the triple R, L, w forces a shortest route
from w through L to R. Its initial segment still reaches L when L
becomes the sink. This gives a shorter route than any going through p.
-/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A : Finset V} {r : V → ℕ}
  {b L p q w R v x y z t : V}

private theorem direct_excludes (xy : x ≠ y) (yz : y ≠ z) (edge : Walk D 1 x z) :
    ¬ Between D x y z := by
  intro bet
  obtain ⟨i, j, gx, gy, g⟩ := geo_between bet
  have := geo_pos gx xy
  have := geo_pos gy yz
  exact g.2 1 (by omega) edge

variable [DecidableEq V]

/-- A chord and an early contact rule out both exits from L through w.
Since w is itself a contact, the remaining obstruction must end at R. -/
private theorem second_route (ord : FourOrder U A b r L p q w R)
    (d : FourSide U D A b R r) (chord : ∃ i ∈ A, U i R ∧ r i < r w)
    (small : sinkScore U D A b < 3) :
    ∃ n ≤ r R - r w, Geo (sideWithSink U D A b) w L n := by
  obtain ⟨i, hi, ir, iw⟩ := chord
  obtain ⟨hq, qw, wr⟩ := ord.mid
  have := ord.rL
  have lr : L ≠ R := ne_of_apply_ne r (by omega)
  have lw : L ≠ w := ne_of_apply_ne r (by omega)
  have wr' : w ≠ R := ne_of_apply_ne r wr.ne
  have wb : Walk (sideWithSink U D A b) 1 w b := ⟨b, .inr ⟨ord.hw, rfl, ord.wb⟩, rfl⟩
  rcases d.fail ord.hL ord.hw lr wr' lw small with bet | bet | bet | bet
  · exact (four_early_exit d ord.hL hi ord.hw lr (ne_of_apply_ne r (by omega)) wr'
      (by omega) iw wr' (d.to_sink hi ir) bet).elim
  · exact (four_early_exit d ord.hL ord.hq ord.hw lr (ne_of_apply_ne r (by omega)) wr'
      (by omega) qw (ne_of_mem_of_not_mem ord.hw ord.out)
      ⟨b, .inr ⟨ord.hq, rfl, ord.qb⟩, rfl⟩ bet).elim
  · obtain ⟨n, m, g, _, total⟩ := geo_between bet
    have le : n+m ≤ r R - r w :=
      le_of_not_gt fun lt => total.2 _ lt (four_end_walk ord.ord ord.hR ord.rR ord.hw wr d)
    exact ⟨n, by omega, g⟩
  exact (direct_excludes lw.symm (ne_of_mem_of_not_mem ord.hL ord.out) wb bet).elim

/-- In the third orientation the triple L, p, w is compatible with b. -/
theorem four_finish (ord : FourOrder U A b r L p q w R)
    (d : FourSide U D A b R r) (e : FourSide U E A b L r)
    (chord : ∃ i ∈ A, U i R ∧ r i < r w)
    (lower : ∀ n, Walk (sideWithSink U E A b) n w p → r R - r w + 1 ≤ n)
    (small : sinkScore U D A b < 3) : 3 ≤ sinkScore U E A b := by
  obtain ⟨n, le, geo⟩ := second_route ord d chord small
  have short := four_transfer ord d e geo
  obtain ⟨hq, qw, _⟩ := ord.mid
  have := ord.rL
  have := ord.rp
  have pl : p ≠ L := ne_of_apply_ne r (by omega)
  have wl : w ≠ L := ne_of_apply_ne r (by omega)
  have pw : p ≠ w := ne_of_apply_ne r (by omega)
  by_contra! low
  rcases e.fail ord.hp ord.hw pl wl pw low with bet | bet | bet | bet
  · have lp := ord.ord.next L ord.hL p ord.hp (by omega)
    exact direct_excludes pw wl (e.to_sink ord.hp ((ord.sym L p).mp lp)) bet
  · exact four_early_exit e ord.hp ord.hq ord.hw pl (ne_of_apply_ne r (by omega)) wl
      (by omega) qw (ne_of_mem_of_not_mem ord.hw ord.out)
      ⟨b, .inr ⟨ord.hq, rfl, ord.qb⟩, rfl⟩ bet
  · obtain ⟨i, j, wp, _, least⟩ := bet
    have := lower i wp
    exact least n (by omega) short
  exact direct_excludes pw.symm (ne_of_mem_of_not_mem ord.hp ord.out)
    ⟨b, .inr ⟨ord.hw, rfl, ord.wb⟩, rfl⟩ bet

end GPInterval.Rank.Pair.Top

/-!
# Three vertices compatible with the extra sink

If the initial vertex has only one neighbour, it too becomes a sink
in the reverse order with the other endpoint made a sink. Otherwise
try three orientations. Failure of the first gives a chord and a
distance bound, forcing success of the second or third.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V]
    {U D : Arcs V} {A B : Finset V} {a b L p q w R : V} {r : V → ℕ}

private theorem leaf_triple (ord : FourOrder U A b r L p q w R)
    (d : FourSide U D A b R (fun x => A.card - 1 - r x))
    (leaf : ¬ ∃ x ∈ A, U x L ∧ 1 < r x) : 3 ≤ sinkScore U D A b := by
  have := ord.mid
  have := ord.rL
  have lr : L ≠ R := ne_of_apply_ne r (by omega)
  refine d.leaf ord.hL ord.hq lr (ne_of_apply_ne r (by omega)) (ne_of_apply_ne r (by omega)) ?_
  rintro x (edge | direct)
  · have xr : x ≠ R := by
      intro eq
      have ux := (d.o L x).1 edge.1
      rw [eq] at ux
      exact leaf ⟨R,ord.hR,(ord.sym _ _).mp ux,by omega⟩
    obtain ⟨ux,step⟩ := (d.inner L ord.hL x edge.2.2 lr xr).mp edge.1
    have low : r x ≤ 1 :=
      le_of_not_gt fun high => leaf ⟨x,edge.2.2,(ord.sym _ _).mp ux,high⟩
    omega
  exact ord.missL direct.2.2

/-- A single spanning order with two internal contacts and neither
endpoint a contact suffices for an orientation with a compatible triple. -/
theorem FourOrder.triple [Fintype V] (ord : FourOrder U A b r L p q w R) :
    ∃ D, Orients U D ∧ scoreOn D A = 3 ∧ sinkScore U D A b = 3 := by
  have build {F v s} (d : FourSide U F A b v s) (high : 3 ≤ sinkScore U F A b) :
      ∃ D, Orients U D ∧ scoreOn D A = 3 ∧ sinkScore U D A b = 3 := by
    have upper := d.small
    have lower := sinkScore_le U F d.out
    exact ⟨F,d.o,by omega,by omega⟩
  have back := turn_segment ord.sym ord.ord
  have := ord.rR
  have := ord.rL
  by_cases chord : ∃ x ∈ A, U x L ∧ 1 < r x
  · obtain ⟨D,d⟩ := four_side ord.sym ord.loopless ord.out ord.hL ord.missL back
      (.inr (by omega))
    rcases lt_or_ge (sinkScore U D A b) 3 with first | high
    · obtain ⟨E,e⟩ := four_side ord.sym ord.loopless ord.out ord.hR ord.missR ord.ord (.inr ord.rR)
      rcases lt_or_ge (sinkScore U E A b) 3 with second | high
      · obtain ⟨F,f⟩ := four_side ord.sym ord.loopless ord.out ord.hL ord.missL ord.ord
          (.inl ord.rL)
        obtain ⟨edge,lower⟩ := four_first ord d f chord first
        exact build f (four_finish ord e f edge lower second)
      exact build e high
    exact build d high
  obtain ⟨D,d⟩ := four_side ord.sym ord.loopless ord.out ord.hR ord.missR back
    (.inl (by omega))
  exact build d (leaf_triple ord d chord)

/-- When no Hamilton path in A starts at a contact and at least
two contacts exist, the ordinary and compatible scores can both be three. -/
theorem four_triple [Fintype V] (cut : SplitCut U A B a b) (path : HasPath U A)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (left : ¬ ∀ x ∈ A, U x b → x = a) :
    ∃ D, Orients U D ∧ scoreOn D A = 3 ∧ sinkScore U D A b = 3 := by
  obtain ⟨_,_,_,_,_,_,ord⟩ := four_order cut path hard left
  exact ord.triple

end GPInterval.Rank.Pair.Top
