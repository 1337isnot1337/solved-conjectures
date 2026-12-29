import GPSingleDefs

/-!
# A contact with at least two vertices on each side

Let p be the first successor, x the vertex after the contact z, and
L and R the endpoints. The first test bounds the length of routes
from z to p. The second gives a short route from x to L. The third
forces a long route from x through p to z. Comparing its length with
each possible chord across z gives the claimed edge restrictions.
-/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} [DecidableEq V] {U D E : Arcs V} {A : Finset V} {r : V → ℕ}
    {b L p z R x y : V}

/-- A shortest route to the added sink ends with the edge from z. -/
private theorem SingleGap.through_contact (h : SingleGap U A z b) (hy : y ∈ A)
    (via : Between (sideWithSink U D A b) x y b) :
    Between (sideWithSink U D A b) x y z := by
  obtain ⟨i, j, first, second, least⟩ := via
  cases j with
  | zero => exact (ne_of_mem_of_not_mem hy h.out second).elim
  | succ j =>
    obtain ⟨u, pre, last⟩ := last_arc second
    obtain ⟨hu, _, ub⟩ := last.resolve_left fun e => h.out e.2.2
    rw [h.only u hu ub] at pre
    refine ⟨i, j, first, pre, ?_⟩
    intro n lt walk
    have edge : Walk (sideWithSink U D A b) 1 z b := ⟨b, .inr ⟨h.hz, rfl, h.zb⟩, rfl⟩
    exact least _ (by omega) (append walk edge)

/-- On a shortest route from x through L to z, the predecessor of L
must follow z. Otherwise the forward order from there to z is shorter.
This supplies a short route to L when L becomes the sink. -/
private theorem SingleGap.via_left (h : SingleGap U A z b) (ord : PathOrder U A r)
    (hL : L ∈ A) (rL : r L = 0) (rR : r R + 1 = A.card)
    (hx : x ∈ A) (rx : r x = r z + 1) (xr : r x < r R)
    (d : FourSide U D A b R r) (e : FourSide U E A b L r)
    (via : Between (sideWithSink U D A b) x L z) :
    ∃ n ≤ r R - r x, Walk (sideWithSink U E A b) n x L := by
  have xl : x ≠ L := ne_of_apply_ne r (by omega)
  have lr : L ≠ R := ne_of_apply_ne r (by omega)
  have zr : z ≠ R := ne_of_apply_ne r (by omega)
  obtain ⟨m, n, pre, post, total⟩ := geo_between via
  have := geo_unique post (d.forward L hL z h.hz lr zr (by omega))
  cases m with
  | zero => exact (xl pre.1).elim
  | succ m =>
    obtain ⟨j, path, last⟩ := last_arc pre.1
    have jr : j ≠ R := fun eq => d.sink L (eq ▸ last)
    obtain ⟨edge, hj, _⟩ := last.resolve_right fun w => h.out (w.2.1 ▸ hL)
    have after : r z < r j := by
      by_contra! le
      have forward := d.forward j hj z h.hz jr zr le
      exact total.2 _ (by omega) (append path forward.1)
    have jl : j ≠ L := ne_of_apply_ne r (by omega)
    have left := e.to_sink hj ((d.o j L).1 edge)
    have route := e.forward x hx j hj xl jl (by omega)
    have lt : r j < r R := by
      have := ord.lt j hj
      exact lt_of_le_of_ne (by omega) (fun eq => jr (ord.inj j hj R d.hv eq))
    exact ⟨_, by omega, append route.1 left⟩

/-- The second test yields a short route to L, still available when L
is the sink. A chord from before z excludes an exit via x to R,
and the contact itself excludes an exit via x to the added sink. -/
private theorem SingleGap.second (h : SingleGap U A z b) (ord : PathOrder U A r)
    (hL : L ∈ A) (rL : r L = 0) (hR : R ∈ A) (rR : r R + 1 = A.card)
    (hx : x ∈ A) (rx : r x = r z + 1) (xr : r x < r R)
    (d : FourSide U D A b R r) (e : FourSide U E A b L r)
    (chord : ∃ i ∈ A, U i R ∧ 0 < r i ∧ r i < r z) :
    ∃ n ≤ r R - r x, Walk (sideWithSink U E A b) n x L := by
  obtain ⟨i, hi, ir, _, iz⟩ := chord
  have lr : L ≠ R := ne_of_apply_ne r (by omega)
  have lx : L ≠ x := ne_of_apply_ne r (by omega)
  have xr' : x ≠ R := ne_of_apply_ne r xr.ne
  rcases d.fail hL hx lr xr' lx (h.low d) with via | via | via | via
  · exact (four_early_exit d hL hi hx lr (ne_of_apply_ne r (by omega)) xr'
      (by omega) (by omega) xr' (d.to_sink hi ir) via).elim
  · exact (four_early_exit d hL h.hz hx lr (ne_of_apply_ne r (by omega)) xr'
      (by omega) (by omega) (ne_of_mem_of_not_mem hx h.out)
      ⟨b, .inr ⟨h.hz, rfl, h.zb⟩, rfl⟩ via).elim
  · obtain ⟨m, n, pre, _, total⟩ := geo_between via
    have le : m + n ≤ r R - r x :=
      le_of_not_gt fun lt => total.2 _ lt (four_end_walk ord hR rR hx xr d)
    exact ⟨m, by omega, d.survives e lr pre⟩
  exact h.via_left ord hL rL rR hx rx xr d e (h.through_contact hL via)

/-- In the third test the only remaining obstruction is a shortest
route from x through p to z. Prepending the step from z to x bounds
the first leg from below. The second leg follows the forward order. -/
private theorem SingleGap.third (h : SingleGap U A z b) (ord : PathOrder U A r)
    (hL : L ∈ A) (rL : r L = 0) (hp : p ∈ A) (rp : r p = 1)
    (rR : r R + 1 = A.card) (lo : 2 ≤ r z)
    (hx : x ∈ A) (rx : r x = r z + 1) (e : FourSide U E A b L r)
    (lower : ∀ n, Walk (sideWithSink U E A b) n z p → r R - r z + 1 ≤ n)
    (short : ∃ n ≤ r R - r x, Walk (sideWithSink U E A b) n x L) :
    ∀ n, Walk (sideWithSink U E A b) n x z → A.card - 2 ≤ n := by
  have pl : p ≠ L := ne_of_apply_ne r (by omega)
  have zl : z ≠ L := ne_of_apply_ne r (by omega)
  have xl : x ≠ L := ne_of_apply_ne r (by omega)
  have px : p ≠ x := ne_of_apply_ne r (by omega)
  have bound (m) (path : Walk (sideWithSink U E A b) m x p) : r R - r z ≤ m := by
    have zx := e.forward z h.hz x hx zl xl (by omega)
    have := lower _ (append zx.1 path)
    omega
  rcases e.fail hp hx pl xl px (h.low e) with via | via | via | via
  · obtain ⟨m, n, pre, post, total⟩ := geo_between via
    have := geo_pos pre px
    have := geo_pos post xl
    have lp := ord.next L hL p hp (by omega)
    exact (total.2 1 (by omega) (e.to_sink hp ((h.sym _ _).mp lp))).elim
  · exact (four_early_exit e hp h.hz hx pl zl xl
      (by omega) (by omega) (ne_of_mem_of_not_mem hx h.out)
      ⟨b, .inr ⟨h.hz, rfl, h.zb⟩, rfl⟩ via).elim
  · obtain ⟨m, _, pre, _, least⟩ := via
    obtain ⟨n, le, route⟩ := short
    have := bound m pre
    have := ord.lt x hx
    exact (least n (by omega) route).elim
  obtain ⟨m, n, pre, post, total⟩ := geo_between (h.through_contact hp via)
  have := bound m pre.1
  have := geo_unique post (e.forward p hp z h.hz pl zl (by omega))
  intro k path
  exact le_of_not_gt fun lt => total.2 k (by omega) path

/-- A chord from i to j across z gives a route of length r i − r j.
The lower bound on the distance from x to z forces both ranks. -/
private theorem SingleGap.cross_chord (h : SingleGap U A z b) (ord : PathOrder U A r)
    (rL : r L = 0) (lo : 2 ≤ r z) (hx : x ∈ A) (rx : r x = r z + 1)
    (e : FourSide U E A b L r)
    (price : ∀ n, Walk (sideWithSink U E A b) n x z → A.card - 2 ≤ n)
    (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ A) (zi : r z < r i) (pos : 0 < r j)
    (jz : r j ≤ r z) (gap : r j + 1 < r i) (edge : U i j) :
    r i + 1 = A.card ∧ r j = 1 := by
  have il : i ≠ L := ne_of_apply_ne r (by omega)
  have jl : j ≠ L := ne_of_apply_ne r (by omega)
  have head := e.forward x hx i hi (ne_of_apply_ne r (by omega)) il (by omega)
  have chord := (e.inner i hi j hj il jl).mpr ⟨edge, .inr gap⟩
  have step : Walk (sideWithSink U E A b) 1 i j := ⟨j, .inl ⟨chord, hi, hj⟩, rfl⟩
  have tail := e.forward j hj z h.hz jl (ne_of_apply_ne r (by omega)) jz
  have := price _ (append (append head.1 step) tail.1)
  have := ord.lt i hi
  omega

/-- If the single contact has at least two vertices on each side, the
only chord across it, excluding the initial endpoint, must join R to p.
The first test ensures that this chord exists. -/
theorem SingleGap.middle [Fintype V] (h : SingleGap U A z b) (ord : PathOrder U A r)
    (lo : 2 ≤ r z) (hi : r z + 3 ≤ A.card) :
    (∀ R ∈ A, r R + 1 = A.card → ∀ p ∈ A, r p = 1 → U R p) ∧
    ∀ x ∈ A, ∀ y ∈ A, r z < r x → 0 < r y → r y ≤ r z → r y + 1 < r x →
      U x y → r x + 1 = A.card ∧ r y = 1 := by
  obtain ⟨L, hL, rL⟩ := ord.onto 0 (by omega)
  obtain ⟨R, hR, top⟩ := ord.onto (A.card - 1) (by omega)
  have rR : r R + 1 = A.card := by omega
  obtain ⟨p, hp, rp⟩ := ord.onto 1 (by omega)
  obtain ⟨x, hx, rx⟩ := ord.onto (r z + 1) (by omega)
  obtain ⟨_, first⟩ := h.side (turn_segment h.sym ord) hL (.inr (by omega))
  obtain ⟨_, second⟩ := h.side ord hR (.inr rR)
  obtain ⟨_, third⟩ := h.side ord hL (.inl rL)
  obtain ⟨v,hv,vl,late,_⟩ := h.chord ord hL rL
  obtain ⟨chord,lower⟩ := four_initial h.sym ord hL rL hp rp hR rR h.hz h.zb lo
    (by omega) (fun u hu ub => (congrArg r (h.only u hu ub)).le)
    ⟨v,hv,vl,late⟩ first third (h.low first)
  have short := h.second ord hL rL hR rR hx rx (by omega) second third chord
  have long := h.third ord hL rL hp rp rR lo hx rx third lower short
  have cross := h.cross_chord ord rL lo hx rx third long
  refine ⟨?_, cross⟩
  obtain ⟨i, hi', ir, pos, iz⟩ := chord
  have ri := (h.sym _ _).mp ir
  have rank := (cross R hR i hi' (by omega) pos iz.le (by omega) ri).2
  intro u hu ru v hv rv
  rw [ord.inj u hu R hR (by omega), ord.inj v hv i hi' (by omega)]
  exact ri

end GPInterval.Rank.Pair.Top
