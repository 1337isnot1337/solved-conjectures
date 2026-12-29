import GPCycleInterval

namespace GPInterval.Copies
open Finset Two
variable {V : Type*} {m : ℕ}

def prev (m i : ℕ) : ℕ := if i = 0 then m - 1 else i - 1

def post (m i : ℕ) : ℕ := if i+1 = m then 0 else i+1

def Apart (m i j : ℕ) : Prop := i ≠ j ∧ ¬ Next m i j ∧ ¬ Next m j i

def Far (m i j : ℕ) : Prop := Apart m i j ∧
  ¬ Next m (post m i) j ∧ ¬ Next m (post m j) i

def PairOK (m i j : ℕ) : Prop := Apart m i j ∧ (m = 5 ∨ Far m i j)

namespace Cycle
variable (C : Cycle V m)

def Transit (D : Arcs V) (x : V) (s : Bool) : Prop :=
  let a := C.rep (prev m (C.pos x))
  let b := C.rep (post m (C.pos x))
  if s then D a x ∧ D x b else D b x ∧ D x a

def Split (D : Arcs V) (i : ℕ) : Prop :=
  ∀ s : Bool, ∃ x, C.pos x = i ∧ C.Transit D x s

def Signed (D : Arcs V) (i : ℕ) (s : Bool) (x : V) : Prop :=
  C.pos x = i ∧ ¬ C.Transit D x (!s)

def markArc (R : Finset V) : Arcs V := fun x y =>
  (x ∉ R ∧ y ∉ R ∧ C.cyclic x y) ∨ ((x ∈ R ∨ y ∈ R) ∧ C.cyclic y x)

def Ready (R : Finset V) : Prop := ∀ i < m, C.rep i ∉ R

def Marked (R : Finset V) (i : ℕ) : Prop := ∃ x ∈ R, C.pos x = i

def Only (R : Finset V) (i : ℕ) : Prop := C.Ready R ∧ C.Marked R i ∧
  ∀ x ∈ R, C.pos x = i

def Both (R : Finset V) (i j : ℕ) : Prop := C.Ready R ∧ C.Marked R i ∧ C.Marked R j ∧
  (∀ x ∈ R, C.pos x = i ∨ C.pos x = j) ∧ PairOK m i j

def tag [DecidableEq V] (R : Finset V) (x : V) : ℕ × Bool := (C.pos x, decide (x ∈ R))

variable [Fintype V]

noncomputable def chosen (D : Arcs V) (i : ℕ) (s : Bool) : Finset V := by
  classical
  exact univ.filter (C.Signed D i s)

@[simp] theorem mem_chosen (D : Arcs V) (i : ℕ) (s : Bool) (x : V) :
    x ∈ C.chosen D i s ↔ C.Signed D i s x := by
  classical
  simp [chosen]

def size (i : ℕ) : ℕ := (C.fiber i).card

structure Top (i j k : ℕ) : Prop where
  hi : i < m
  hj : j < m
  hk : k < m
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  a : C.size j ≤ C.size i
  b : C.size k ≤ C.size j
  rest : ∀ t < m, t ≠ i → t ≠ j → C.size t ≤ C.size k

def Special (i j k : ℕ) : Prop :=
  C.size j < C.size i ∧ C.size i % 2 = 0 ∧ C.size j % 2 = 0 ∧
  2 * C.size k ≤ C.size j ∧ PairOK m i j

noncomputable def goal (i j k : ℕ) : ℕ := by
  classical
  exact if C.Special i j k then (C.size i + C.size j)/2
    else min (C.size i) ((C.size i + C.size j + 2)/2)

end Cycle
end GPInterval.Copies

namespace GPInterval.Copies.Cycle
variable {V : Type*} {m : ℕ} (C : Cycle V m)

/-- Reverse the orientation exactly on edges with at least one marked endpoint. -/
theorem mark_orients (R : Finset V) : Orients C.graph (C.markArc R) := by
  intro x y
  have a := C.cyclic_orients x y
  have b := C.cyclic_orients y x
  have s := C.sym x y
  unfold markArc
  by_cases xr : x ∈ R
  · simp only [xr,not_true_eq_false,false_and,true_or,or_true,true_and,false_or]
    tauto
  by_cases yr : y ∈ R
  · simp [yr]
    tauto
  simpa [xr,yr] using a

end GPInterval.Copies.Cycle

/-! # Local geometry of an enlarged cycle position

Only the two neighbouring representatives can be used to enter or
leave a copy. Two copies with a common transit sign cannot be joined
in fewer than four steps. An opposite copy attains the bound.
-/

namespace GPInterval.Copies.Cycle
open Two
variable {V : Type*} {m : ℕ} (C : Cycle V m)
    {D : Arcs V} {u v x y z : V} {s : Bool}

/-- Each neighbour of an enlarged position is a singleton. -/
theorem neighbors (big : ¬ C.Single (C.pos x)) (edge : C.graph x y) :
    y = C.rep (prev m (C.pos x)) ∨ y = C.rep (post m (C.pos x)) := by
  have hx := C.lt x
  have hy := C.lt y
  rcases edge with e | e
  · have eq : C.pos y = post m (C.pos x) := by
      unfold Next at e
      unfold post
      split <;> omega
    exact .inr ((C.sparse _ hx _ hy e).resolve_left big y rfl |>.trans (congrArg C.rep eq))
  have eq : C.pos y = prev m (C.pos x) := by
    unfold Next at e
    unfold prev
    split <;> omega
  exact .inl ((C.sparse _ hy _ hx e).resolve_right big y rfl |>.trans (congrArg C.rep eq))

/-- An internal visit uses the two neighbours in one of the two orders. -/
theorem sign_internal (o : Orients C.graph D) (big : ¬ C.Single (C.pos x))
    (ux : D u x) (xv : D x v) : ∃ s, C.Transit D x s := by
  have l := C.neighbors big ((C.sym _ _).mp ((o u x).1 ux))
  have r := C.neighbors big ((o x v).1 xv)
  rcases l with rfl | rfl <;> rcases r with rfl | rfl
  · exact ((o _ _).2.1 ux xv).elim
  · exact ⟨true, ux, xv⟩
  · exact ⟨false, ux, xv⟩
  exact ((o _ _).2.1 ux xv).elim

/-- A transit copy has only one sign. -/
theorem sign_unique (o : Orients C.graph D) (h : C.Transit D x s) : ¬ C.Transit D x (!s) := by
  intro h'
  cases s <;> simp only [Transit, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h h'
  all_goals exact (o _ _).2.1 h.1 h'.2

/-- The neighbours of a position are nonadjacent. -/
theorem no_triangle (uv : C.graph u v) (vx : C.graph v x) (xu : C.graph x u) : False := by
  have := C.hm
  have := C.lt u
  have := C.lt v
  have := C.lt x
  unfold graph Next at uv vx xu
  omega

/-- For length at least five, if one opposite pair in a closed
four-step walk occupies distinct positions, the other pair shares a position. -/
theorem common_position (hm : 5 ≤ m) (ux : C.graph u x) (xv : C.graph x v)
    (vy : C.graph v y) (yu : C.graph y u) (ne : C.pos u ≠ C.pos v) :
    C.pos x = C.pos y := by
  have := C.lt x
  have := C.lt y
  have := C.lt u
  have := C.lt v
  unfold graph Next at ux xv vy yu
  omega

/-- Opposite signs give a two-step walk through a common neighbour. -/
theorem opposite_walk (xy : C.pos x = C.pos y)
    (tx : C.Transit D x s) (ty : C.Transit D y (!s)) : Walk D 2 x y := by
  cases s <;> simp [Transit, ← xy] at tx ty
  all_goals exact ⟨_, tx.2, y, ty.1, rfl⟩

/-- Equal signs preclude a two-step walk. Independence and the absence
of triangles exclude the remaining positive lengths below four. -/
theorem four_bound (o : Orients C.graph D) (xz : C.pos x = C.pos z)
    (ne : x ≠ z) (tx : C.Transit D x s) (tz : C.Transit D z s) :
    ∀ n < 4, ¬ Walk D n x z := by
  have big : ¬ C.Single (C.pos x) := fun single =>
    ne ((single _ rfl).trans (single z xz.symm).symm)
  intro n short w
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ne w
  · obtain ⟨v, xv, vz⟩ := w
    have edge := (o x z).1 ((show v = z from vz) ▸ xv)
    have := C.hm
    unfold graph Next at edge
    omega
  · obtain ⟨u, xu, v, uv, vz⟩ := w
    have uz : D u z := (show v = z from vz) ▸ uv
    have side := C.neighbors big ((o _ _).1 xu)
    cases s <;> simp [Transit, ← xz] at tx tz
    · rcases side with rfl | rfl
      · exact (o _ _).2.1 uz tz.2
      exact (o _ _).2.1 xu tx.1
    rcases side with rfl | rfl
    · exact (o _ _).2.1 xu tx.1
    exact (o _ _).2.1 uz tz.2
  obtain ⟨u, xu, v, uv, w, vw, wz⟩ := w
  have vx : C.graph v x := by
    rw [graph, xz]
    exact (o _ z).1 ((show w = z from wz) ▸ vw)
  exact C.no_triangle ((o _ _).1 xu) ((o _ _).1 uv) vx

/-- An opposite copy lies on a four-step geodesic between any two
distinct copies of one sign. -/
theorem four_between (o : Orients C.graph D) (xy : C.pos x = C.pos y)
    (xz : C.pos x = C.pos z) (ne : x ≠ z)
    (tx : C.Transit D x s) (ty : C.Transit D y (!s)) (tz : C.Transit D z s) :
    Between D x y z := by
  exact ⟨2, 2, C.opposite_walk xy tx ty,
    C.opposite_walk (xy.symm.trans xz) ty (by simpa using tz), C.four_bound o xz ne tx tz⟩

end GPInterval.Copies.Cycle

/-! # Direction through an enlarged position on a shortest walk

Two successive internal edges cannot reverse their cyclic direction.
Such a reversal would use two copies at one position and would repeat
the other neighbour. At an unsplit endpoint the missing transit sign
also prevents a reversal on the first pair of edges.
-/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m : ℕ} (C : Cycle V m) {D : Arcs V}
  {p q u v x y z : V}

/-- The two arcs at an internal copy have the direction of its sign. -/
private theorem sign_at (o : Orients C.graph D) (big : ¬ C.Single (C.pos x))
    (ux : D u x) (xv : D x v) :
    ∃ s, C.Transit D x s ∧ (C.cyclic u x ↔ s = true) ∧ (C.cyclic x v ↔ s = true) := by
  have hm := C.hm
  have hx := C.lt x
  have before : C.cyclic (C.rep (prev m (C.pos x))) x := by
    unfold cyclic
    rw [C.at_rep _ (by unfold prev; split <;> omega)]
    unfold Next prev
    split <;> omega
  have after : C.cyclic x (C.rep (post m (C.pos x))) := by
    unfold cyclic
    rw [C.at_rep _ (by unfold post; split <;> omega)]
    unfold Next post
    split <;> omega
  have l := C.neighbors big ((C.sym _ _).mp ((o u x).1 ux))
  have r := C.neighbors big ((o x v).1 xv)
  rcases l with rfl | rfl <;> rcases r with rfl | rfl
  · exact ((o _ _).2.1 ux xv).elim
  · exact ⟨true, ⟨ux, xv⟩, iff_of_true before rfl, iff_of_true after rfl⟩
  · exact ⟨false, ⟨ux, xv⟩, iff_of_false ((C.cyclic_orients _ _).2.1 after) (by decide),
      iff_of_false ((C.cyclic_orients _ _).2.1 before) (by decide)⟩
  exact ((o _ _).2.1 ux xv).elim

private theorem straight (o : Orients C.graph D) (xy : D x y) (yz : D y z)
    (ne : C.pos x ≠ C.pos z) : C.cyclic x y ↔ C.cyclic y z := by
  have hx := C.lt x
  have hy := C.lt y
  have hz := C.lt z
  have first := (o _ _).1 xy
  have last := (o _ _).1 yz
  unfold graph Next at first last
  unfold cyclic Next
  omega

/-- Around a reversal in the interior the two outer vertices coincide. -/
private theorem repeated (o : Orients C.graph D) (px : D p x) (xy : D x y)
    (yz : D y z) (zq : D z q) (same : C.pos x = C.pos z) : p = q := by
  have ne : x ≠ z := fun e => (o _ _).2.1 xy (e ▸ yz)
  have big : ¬ C.Single (C.pos x) := fun single =>
    ne ((single _ rfl).trans (single z same.symm).symm)
  have hp := C.neighbors big ((C.sym _ _).mp ((o _ _).1 px))
  have hy := C.neighbors big ((o _ _).1 xy)
  have hq := C.neighbors (show ¬ C.Single (C.pos z) from same ▸ big) ((o _ _).1 zq)
  rw [← same] at hq
  have py : p ≠ y := fun e => (o _ _).2.1 xy (e ▸ px)
  have qy : q ≠ y := fun e => (o _ _).2.1 yz (e ▸ zq)
  rcases hy with h | h
  · exact (hp.resolve_left (fun e => py (e.trans h.symm))).trans
      (hq.resolve_left (fun e => qy (e.trans h.symm))).symm
  exact (hp.resolve_right (fun e => py (e.trans h.symm))).trans
    (hq.resolve_right (fun e => qy (e.trans h.symm))).symm

/-- The second and penultimate edges of a shortest walk agree in direction. -/
private theorem inner_steps (o : Orients C.graph D) {n : ℕ}
    (px : D p x) (xy : D x y) (mid : Walk D n y z) (zu : D z u) (uq : D u q)
    (least : ∀ k < n+4, ¬ Walk D k p q) : C.cyclic x y ↔ C.cyclic z u := by
  induction n generalizing p x y with
  | zero =>
    obtain rfl : y = z := mid
    exact C.straight o xy zu (fun e => least 0 (by omega) (C.repeated o px xy zu uq e))
  | succ n ih =>
    obtain ⟨b, yb, bz⟩ := mid
    have tail := Two.append bz (show Walk D 2 z q from ⟨u, zu, q, uq, rfl⟩)
    obtain ⟨c, bc, cq⟩ := tail
    have ne : C.pos x ≠ C.pos b := by
      intro e
      have same := C.repeated o px xy yb bc e
      exact least (n+1) (by omega) (same ▸ cq)
    exact (C.straight o xy yb ne).trans (ih xy yb bz (fun k lt w =>
      least (k+1) (by omega) ⟨x, px, w⟩))

/-- Copies at separated positions cannot be joined in fewer than two steps. -/
private theorem two_steps (o : Orients C.graph D) {n : ℕ} (walk : Walk D n x y)
    (ne : C.pos x ≠ C.pos y) (away : ¬ C.graph x y) : 2 ≤ n := by
  by_contra! small
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact ne (congrArg C.pos (show x = y from walk))
  obtain ⟨v, xv, eq⟩ := walk
  exact away ((o x y).1 ((show v = y from eq) ▸ xv))

/-- On a shortest route from one copy of the unsplit position j to another,
a visit to the enlarged position i must use the sole possible transit sign at j.
The same sign works for every choice of the two endpoint copies. -/
theorem unsplit_middle (o : Orients C.graph D) (_hm : 5 ≤ m) {i j : ℕ}
    (_hi : i < m) (_hj : j < m) (bi : ¬ C.Single i) (bj : ¬ C.Single j)
    (apart : Apart m i j) (sj : ¬ C.Split D j) :
    ∃ t : Bool, ∀ {x y z : V}, C.pos x = j → C.pos y = i → C.pos z = j →
      x ≠ z → Between D x y z → C.Transit D y t := by
  obtain ⟨b, missing⟩ := not_forall.mp sj
  have agree {w : V} {s : Bool} (hw : C.pos w = j) (tr : C.Transit D w s) :
      s = !b := Bool.eq_not_of_ne (fun h => missing ⟨w, hw, h ▸ tr⟩)
  refine ⟨!b, ?_⟩
  intro x y z hx hy hz _ between
  obtain ⟨l, r, left, right, least⟩ := between
  have away {u : V} (hu : C.pos u = j) : ¬ C.graph y u := by
    rw [graph, hy, hu]
    exact fun e => e.elim apart.2.1 apart.2.2
  have ll := C.two_steps o left (by rw [hx, hy]; exact apart.1.symm)
    (fun e => away hx ((C.sym _ _).mp e))
  have rr := C.two_steps o right (by rw [hz, hy]; exact apart.1) (away hz)
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 2 := ⟨l-2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 2 := ⟨r-2, by omega⟩
  obtain ⟨p, _, pz⟩ := Two.last_arc right
  obtain ⟨q, yq, rest⟩ := right
  obtain ⟨u, xu, v, uv, vy⟩ := left
  -- The last neighbour cannot be reached directly from x.
  have px : D p x := by
    have edge : C.graph p x := by
      rw [graph, hx, ← hz]
      exact (o _ _).1 pz
    exact ((o _ _).2.2 edge).resolve_right (fun xp =>
      least 2 (by omega) ⟨p, xp, z, pz, rfl⟩)
  obtain ⟨s, tr, _, dir⟩ := C.sign_at o (hx ▸ bj) px xu
  rw [agree hx tr] at dir
  -- If the first two steps return to j, both copies have the same sign.
  have second : C.cyclic u v ↔ (!b) = true := by
    by_cases eq : C.pos x = C.pos v
    · have hv : C.pos v = j := eq.symm.trans hx
      obtain ⟨w, vw, _⟩ := Two.append vy (show Walk D 1 y q from ⟨q,yq,rfl⟩)
      obtain ⟨s', tr', entry, _⟩ := C.sign_at o (hv ▸ bj) uv vw
      rwa [agree hv tr'] at entry
    exact (C.straight o xu uv eq).symm.trans dir
  have finish {w : V} (wy : D w y) (direction : C.cyclic w y ↔ (!b) = true) :
      C.Transit D y (!b) := by
    obtain ⟨t, ty, entry, _⟩ := C.sign_at o (hy ▸ bi) wy yq
    exact (Bool.eq_iff_iff.mpr (entry.symm.trans direction)) ▸ ty
  cases n with
  | zero =>
    obtain rfl : v = y := vy
    exact finish uv second
  | succ n =>
    obtain ⟨w, mid, wy⟩ := Two.last_arc vy
    apply finish wy
    refine Iff.trans (C.inner_steps o xu uv mid wy yq ?_).symm second
    intro k lt walk
    exact least (k+(d+1)) (by omega) (Two.append walk rest)

end GPInterval.Copies.Cycle
