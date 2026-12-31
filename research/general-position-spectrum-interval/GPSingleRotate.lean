import GPSingleMiddle

/-! # Excluding a contact with at least two vertices on each side -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {A : Finset V}
  {z b : V} {r : V → ℕ}

/-- A chord forced by the middle test supplies a rotation. The new endpoint
either obstructs the contact or forces a second rotation across a forbidden edge. -/
theorem SingleGap.extreme (h : SingleGap U A z b) (ord : PathOrder U A r) :
    r z = 1 ∨ r z + 2 = A.card := by
  by_contra fail
  have left := h.hard _ ord
  have right := h.hard _ (turn_segment h.sym ord)
  have lo : 2 ≤ r z := by omega
  have hi : r z + 3 ≤ A.card := by omega
  obtain ⟨link, forbid⟩ := h.middle ord lo hi
  obtain ⟨p, hp, one⟩ := ord.onto 1 (by omega)
  obtain ⟨R, hR, last⟩ := ord.onto (A.card - 1) (by omega)
  -- Turn at pR to obtain L, p, R, ..., p₂.
  let s v := if r v ≤ r p then r v else A.card + r p - r v
  have spun : PathOrder U A s := suffix_rotate h.sym ord hp hR (by omega)
    ((h.sym _ _).mp (link R hR (by omega) p hp one))
  have pos : s z + r z = A.card + 1 := by unfold s; split <;> omega
  have stop := h.hard _ (turn_segment h.sym spun)
  -- At old rank three, z now needs an earlier chord. Whichever side
  -- contains its other endpoint, the original order or its reverse forbids it.
  by_cases three : r z = 3
  · obtain ⟨x, hx, xz, early⟩ := h.penChord spun (by omega)
    have := ord.lt x hx
    have apart : r x + 1 < r z ∨ r z + 1 < r x := by
      unfold s at early
      split_ifs at early <;> omega
    rcases apart with west | east
    · have rev := (h.middle (turn_segment h.sym ord) (by omega) (by omega)).2
      have := rev x hx z h.hz (by omega) (by omega) (by omega) (by omega) xz
      omega
    have := forbid x hx z h.hz (by omega) (by omega) le_rfl east xz
    omega
  -- Every middle order has an edge from its start to its penultimate vertex.
  have back {w} (path : PathOrder U A w) (low : 2 ≤ w z) (high : w z + 3 ≤ A.card)
      {u v} (hu : u ∈ A) (hv : v ∈ A) (start : w u = 0) (pen : w v + 2 = A.card) : U u v :=
    (h.middle (turn_segment h.sym path) (by omega) (by omega)).1 u hu (by omega) v hv (by omega)
  obtain ⟨L, hL, zero⟩ := ord.onto 0 (by omega)
  obtain ⟨a, ha, ra⟩ := ord.onto 3 (by omega)
  have La := back spun (by omega) (by omega) hL ha
    (by unfold s; split <;> omega) (by unfold s; split <;> omega)
  -- Turning the original prefix before a = p₃ makes p₂ the first vertex.
  let t v := if r v < r a then r a - 1 - r v else r v
  have shift : PathOrder U A t := prefix_rotate h.sym ord hL ha zero La
  have tz : t z = r z := by unfold t; split <;> omega
  obtain ⟨u, hu, two⟩ := ord.onto 2 (by omega)
  obtain ⟨v, hv, pen⟩ := ord.onto (A.card - 2) (by omega)
  have uv := back shift (by omega) (by omega) hu hv
    (by unfold t; split <;> omega) (by unfold t; split <;> omega)
  have := forbid v hv u hu (by omega) (by omega) (by omega) (by omega) ((h.sym _ _).mp uv)
  omega

end GPInterval.Rank.Pair.Top

/-!
# A test when the only contact is penultimate

Make R a sink and follow the rest of the order backwards. Every arc
into u comes from z, so a shortest walk to either sink cannot pass
through u. The two-step walk from u to R via w leaves only a shortest
walk from u through L to the added sink. This forces the edge Lz and
rules out all edges from intermediate vertices to z.
-/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} {U D : Arcs V} {A : Finset V} {z b L u w R t : V} {r : V → ℕ}

/-- Leave the unique predecessor of u directly for the sink. -/
private theorem bypass (lu : L ≠ u) (ut : u ≠ t)
    (pred : ∀ x, D x u → x = z) (edge : Walk D 1 z t) : ¬ Between D L u t := by
  intro via
  obtain ⟨i,j,left,right,total⟩ := geo_between via
  have := geo_pos right ut
  cases i with
  | zero => exact lu left.1
  | succ i =>
    obtain ⟨x,pre,xu⟩ := last_arc left.1
    have eq := pred x xu
    subst x
    exact total.2 (i+1) (by omega) (append pre edge)

variable [DecidableEq V]

/-- The test on R, u, L gives all the possible neighbours of z in A. -/
theorem SingleGap.penultimate [Fintype V] (h : SingleGap U A z b) (ord : PathOrder U A r)
    (hL : L ∈ A) (rL : r L = 0) (hR : R ∈ A) (rR : r R+1 = A.card)
    (rz : r z+2 = A.card) (hu : u ∈ A) (ru : r u+3 = A.card)
    (hw : w ∈ A) (rw : r w+4 = A.card) (size : 5 ≤ A.card)
    (N_u : ∀ y ∈ A, U u y → y = z ∨ y = w) (wr : U w R) :
    U L z ∧ ∀ y ∈ A, U y z → y = L ∨ y = u ∨ y = R := by
  obtain ⟨D,d⟩ := h.side (turn_segment h.sym ord) hR (.inl (by omega))
  have lu : L ≠ u := ne_of_apply_ne r (by omega)
  have lR : L ≠ R := ne_of_apply_ne r (by omega)
  have uR : u ≠ R := ne_of_apply_ne r (by omega)
  have wR : w ≠ R := ne_of_apply_ne r (by omega)
  have zR : z ≠ R := ne_of_apply_ne r (by omega)
  have pred (x : V) (xu : sideWithSink U D A b x u) : x = z := by
    obtain ⟨edge,hx,_⟩ := xu.resolve_right (fun e => h.out (e.2.1 ▸ hu))
    rcases N_u x hx ((h.sym u x).mpr ((d.o x u).1 edge)) with eq | eq
    · exact eq
    subst x
    have := ((d.inner w hw u hu wR uR).mp edge).2
    omega
  have zb : Walk (sideWithSink U D A b) 1 z b := ⟨b, .inr ⟨h.hz,rfl,h.zb⟩, rfl⟩
  have dist := d.forward u hu L hL uR lR (by omega)
  rcases d.fail hL hu lR uR lu (h.low d) with via | via | via | via
  · have edge := ord.next z h.hz R hR (by omega)
    exact (bypass lu uR pred (d.to_sink h.hz edge) via).elim
  · exact (bypass lu (ne_of_mem_of_not_mem hu h.out) pred zb via).elim
  · obtain ⟨i,j,left,right,total⟩ := geo_between via
    have := geo_unique left dist
    have := geo_pos right lR
    have uw := d.forward u hu w hw uR wR (by omega)
    exact (total.2 _ (by omega) (append uw.1 (d.to_sink hw wr))).elim
  obtain ⟨i,j,left,right,total⟩ := geo_between via
  have := geo_unique left dist
  have lb := ne_of_mem_of_not_mem hL h.out
  cases j with
  | zero => exact (lb right.1).elim
  | succ j =>
    obtain ⟨x,pre,xb⟩ := geo_back right
    have endstep := xb.resolve_left (fun e => h.out e.2.2)
    have eq := h.only x endstep.1 endstep.2.2
    subst x
    have lz : L ≠ z := ne_of_apply_ne r (by omega)
    have := geo_pos pre lz
    have early (y : V) (hy : y ∈ A) (rank : r y < r u) (yz : U y z) : y = L := by
      by_contra ne
      have pos : 0 < r y := Nat.pos_of_ne_zero fun e => ne (ord.inj y hy L hL (e.trans rL.symm))
      have yR : y ≠ R := ne_of_apply_ne r (by omega)
      have front := d.forward u hu y hy uR yR (by omega)
      have arc := (d.inner y hy z h.hz yR zR).mpr ⟨yz,.inr (by omega)⟩
      have short : Walk (sideWithSink U D A b) 2 y b := ⟨z,.inl ⟨arc,hy,h.hz⟩,zb⟩
      exact total.2 _ (by omega) (append front.1 short)
    constructor
    · cases j with
      | zero => omega
      | succ j =>
        obtain ⟨y,_,yz⟩ := last_arc pre.1
        have yR : y ≠ R := fun e => d.sink z (e ▸ yz)
        obtain ⟨edge,hy,_⟩ := yz.resolve_right (fun e => h.out (e.2.1 ▸ h.hz))
        obtain ⟨adj,step⟩ := (d.inner y hy z h.hz yR zR).mp edge
        have := ord.lt y hy
        have diff : r y ≠ r R := fun e => yR (ord.inj y hy R hR e)
        exact early y hy (by omega) adj ▸ adj
    intro y hy yz
    have := ord.lt y hy
    have diff : r y ≠ r z := fun e => h.loopless z (ord.inj y hy z h.hz e ▸ yz)
    rcases lt_or_ge (r y) (r u) with lt | ge
    · exact .inl (early y hy lt yz)
    rcases ge.eq_or_lt with eq | lt
    · exact .inr (.inl (ord.inj y hy u hu eq.symm))
    exact .inr (.inr (ord.inj y hy R hR (by omega)))

end GPInterval.Rank.Pair.Top
