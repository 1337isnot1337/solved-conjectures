import GPCycleGates

/-!
# Lower bounds on lengths of walks between transit vertices

Stripping the first and last arcs leaves a walk between two neighbours
of the endpoints. In each cyclic direction a mismatched sign at either
endpoint contributes two extra steps. If the neighbours coincide, the
endpoints are just two steps apart in the matching direction.
-/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m : ℕ} (C : Cycle V m)
  {i j k n a b : ℕ} {D : Arcs V} {x y z : V} {p q : Bool}

private theorem one_step (hi : i < m) (ha : a < m) (hj : j < m)
    (edge : Next m i a ∨ Next m a i)
    (rest : cw m a j ≤ n ∨ cw m j a ≤ n) :
    cw m i j ≤ n+1 ∨ cw m j i ≤ n+1 := by
  unfold Next at edge
  unfold cw at rest ⊢
  split_ifs at * <;> omega

/-- A walk costs at least the shorter of the two cyclic spacings. -/
theorem walk_cw_bound (o : Orients C.graph D) (w : Walk D n x y) :
    cw m (C.pos x) (C.pos y) ≤ n ∨ cw m (C.pos y) (C.pos x) ≤ n := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = y := w
    simp [cw]
  | succ n ih =>
    obtain ⟨u,xu,uy⟩ := w
    exact one_step (C.lt x) (C.lt u) (C.lt y) ((o _ _).1 xu) (ih uy)

/-- Moving an endpoint by one step changes the two cyclic spacings
in opposite ways, provided the step does not touch the other endpoint. -/
private theorem adjust (hi : i < m) (ha : a < m) (hk : k < m) (ik : i ≠ k) (ak : a ≠ k)
    (step : if p then Next m i a else Next m a i) :
    cw m i k + cost p = cw m a k + 1 ∧ cw m k i + cost (!p) = cw m k a + 1 := by
  cases p <;> simp [Next,cost,cw] at step ⊢ <;> split_ifs <;> omega

private theorem endpoints (hi : i < m) (hj : j < m) (ha : a < m) (hb : b < m)
    (apart : Apart m i j) (first : if p then Next m i a else Next m a i)
    (last : if q then Next m b j else Next m j b)
    (rest : cw m a b ≤ n ∨ cw m b a ≤ n) :
    cw m i j + cost p + cost q ≤ n+2 ∨ cw m j i + cost (!p) + cost (!q) ≤ n+2 := by
  have ij := apart.1
  by_cases ab : a = b
  · subst b
    cases p <;> cases q <;> simp [Next,cost,cw] at first last ⊢ <;> split_ifs <;> omega
  have aj : a ≠ j := by
    rintro rfl
    split at first
    · exact apart.2.1 first
    exact apart.2.2 first
  have h := adjust hi ha hj ij aj first
  have h' := adjust (p := !q) hj hb ha aj.symm (Ne.symm ab) (by cases q <;> exact last)
  simp only [Bool.not_not] at h'
  omega

/-- A walk between prescribed transit vertices costs at least one of
the two cyclic spacings with the corresponding sign corrections. -/
theorem signed_bound (o : Orients C.graph D) (si : C.Split D i) (sj : C.Split D j)
    (apart : Apart m i j) (xi : C.pos x = i) (yj : C.pos y = j)
    (tx : C.Transit D x p) (ty : C.Transit D y q) (w : Walk D n x y) :
    cw m i j + cost p + cost q ≤ n ∨ cw m j i + cost (!p) + cost (!q) ≤ n := by
  have hi := xi ▸ C.lt x
  have hj := yj ▸ C.lt y
  match n with
  | 0 =>
    obtain rfl : x = y := w
    exact (apart.1 (xi.symm.trans yj)).elim
  | 1 =>
    have edge := (o x y).1 (by simpa [Walk] using w)
    rw [graph,xi,yj] at edge
    exact (edge.elim apart.2.1 apart.2.2).elim
  | n+2 =>
    obtain ⟨u,xu,tail⟩ := w
    obtain ⟨v,mid,vy⟩ := last_arc tail
    refine endpoints hi hj (C.lt u) (C.lt v) apart ?_ ?_ (C.walk_cw_bound o mid)
    · have eq := C.transit_out o si xi tx xu
      rw [eq,C.at_rep _ (by unfold prev post; split_ifs <;> omega)]
      cases p <;> unfold Next prev post <;> split_ifs <;> omega
    have eq := C.transit_in o sj yj ty vy
    rw [eq,C.at_rep _ (by unfold prev post; split_ifs <;> omega)]
    cases q <;> unfold Next prev post <;> split_ifs <;> omega

end GPInterval.Copies.Cycle

/-!
# Walks with prescribed signs at two split positions

A transit copy can follow its own sign immediately. To leave in the
other direction, visit the nearer singleton and cross back through
an opposite copy. This costs two additional steps. The same detour
on arrival reaches any prescribed copy at the final position.
-/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m : ℕ} (C : Cycle V m)
    {i j n : ℕ} {D : Arcs V} {x y : V} {p q : Bool}

/-- The costs of leaving and arriving, in both cyclic directions. -/
private theorem signed_ends (si : C.Split D i) (xi : C.pos x = i) (tx : C.Transit D x p) :
    (Walk D (cost p + 1) x (C.rep (post m i)) ∧
     Walk D (cost p + 1) (C.rep (prev m i)) x) ∧
    (Walk D (cost (!p) + 1) x (C.rep (prev m i)) ∧
     Walk D (cost (!p) + 1) (C.rep (post m i)) x) := by
  obtain ⟨u, ui, tu⟩ := si (!p)
  cases p <;> simp [Transit, xi, ui] at tx tu
  · exact ⟨⟨⟨_, tx.2, u, tu.1, _, tu.2, rfl⟩, ⟨u, tu.1, _, tu.2, x, tx.1, rfl⟩⟩,
      ⟨⟨_, tx.2, rfl⟩, ⟨x, tx.1, rfl⟩⟩⟩
  exact ⟨⟨⟨_, tx.2, rfl⟩, ⟨x, tx.1, rfl⟩⟩,
    ⟨⟨_, tx.2, u, tu.1, _, tu.2, rfl⟩, ⟨u, tu.1, _, tu.2, x, tx.1, rfl⟩⟩⟩

private theorem passage (h : Walk (C.fwd D) n x y) :
    Walk D n x y ∧ Walk (rev D) n y x := by
  induction n generalizing x with
  | zero => exact ⟨h, (show x = y from h).symm⟩
  | succ n ih =>
    obtain ⟨u, xu, tail⟩ := h
    obtain ⟨a,b⟩ := ih tail
    exact ⟨⟨u,xu.1,a⟩, append b (show Walk (rev D) 1 u x from ⟨x,xu.1,rfl⟩)⟩

/-- Follow a clockwise passage between two split positions, using
the prescribed transit copies at the endpoints. -/
theorem signed_walk (_o : Orients C.graph D) (si : C.Split D i) (sj : C.Split D j)
    (apart : Apart m i j) (xi : C.pos x = i) (yj : C.pos y = j)
    (tx : C.Transit D x p) (ty : C.Transit D y q) (lane : C.Lane D i j) :
    Walk D (cw m i j + cost p + cost q) x y := by
  have size : 2 ≤ cw m i j := by
    have := C.lt x
    unfold Apart Next at apart
    unfold cw
    split <;> omega
  have a := (C.signed_ends si xi tx).1.1
  have b := (C.signed_ends sj yj ty).1.2
  have path := append (append a (C.passage lane).1) b
  exact (show (cost p + 1) + (cw m i j - 2) + (cost q + 1) =
    cw m i j + cost p + cost q by omega) ▸ path

/-- Follow a counterclockwise passage, with the opposite costs. -/
theorem signed_back (_o : Orients C.graph D) (si : C.Split D i) (sj : C.Split D j)
    (apart : Apart m i j) (xi : C.pos x = i) (yj : C.pos y = j)
    (tx : C.Transit D x p) (ty : C.Transit D y q) (lane : C.Lane (rev D) j i) :
    Walk D (cw m j i + cost (!p) + cost (!q)) x y := by
  have size : 2 ≤ cw m j i := by
    have := C.lt y
    unfold Apart Next at apart
    unfold cw
    split <;> omega
  have a := (C.signed_ends si xi tx).2.1
  have b := (C.signed_ends sj yj ty).2.2
  have mid : Walk D (cw m j i - 2) (C.rep (prev m i)) (C.rep (post m j)) :=
    (C.passage lane).2
  have path := append (append a mid) b
  exact (show (cost (!p) + 1) + (cw m j i - 2) + (cost (!q) + 1) =
    cw m j i + cost (!p) + cost (!q) by omega) ▸ path

end GPInterval.Copies.Cycle

/-! # A split position near the midpoint of a bidirectional arc

The two traversals of the same edge of the underlying cycle cannot
both use the same pair of copies. Apply this at the central edge, then
cut the two traversals at an enlarged endpoint.
-/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m : ℕ} (C : Cycle V m)
  {i j k n a b : ℕ} {D : Arcs V} {x y z : V}

private theorem mid_cw_lt (hi : i < m) (hj : j < m) : cw m i j < m := by
  unfold cw
  split <;> omega

private theorem mid_cw_eq (hi : i < m) (hj : j < m) (hk : k < m)
    (eq : cw m i j = cw m i k) : j = k := by
  unfold cw at eq
  split_ifs at eq <;> omega

private theorem mid_cw_sum (hi : i < m) (hj : j < m) (hk : k < m)
    (lt : cw m i k < cw m i j) : cw m i k + cw m k j = cw m i j := by
  unfold cw at lt ⊢
  split_ifs at lt ⊢ <;> omega

private theorem mid_apart (hi : i < m) (hj : j < m)
    (lo : 2 ≤ cw m i j) (hi' : cw m i j + 1 < m) : Apart m i j := by
  unfold Apart Next
  unfold cw at lo hi'
  split_ifs at lo hi' <;> omega

private theorem mid_before (bk : ¬ C.Single k) (hk : k < m)
    (edge : Next m (C.pos x) k) : x = C.rep (prev m k) := by
  have hx := C.lt x
  have eq : C.pos x = prev m k := by
    unfold Next at edge
    unfold prev
    split <;> omega
  exact ((C.sparse _ hx _ hk edge).resolve_right bk x rfl).trans (congrArg C.rep eq)

private theorem mid_after (bk : ¬ C.Single k) (hk : k < m)
    (edge : Next m k (C.pos x)) : x = C.rep (post m k) := by
  have hx := C.lt x
  have eq : C.pos x = post m k := by
    unfold Next at edge
    unfold post
    split <;> omega
  exact ((C.sparse _ hk _ hx edge).resolve_left bk x rfl).trans (congrArg C.rep eq)

/-- Add the initial step from i to its successor to the measured length. -/
private theorem mid_prefix (hi : i < m) (short : n + 1 < m)
    (w : Walk (C.fwd D) n (C.rep (post m i)) x) :
    cw m i (C.pos x) = n + 1 := by
  have hp : post m i < m := by unfold post; split <;> omega
  have eq := C.fwd_step w (by omega)
  rw [C.at_rep _ hp] at eq
  have hx := C.lt x
  unfold cw at eq ⊢
  unfold post at eq
  split_ifs at eq ⊢ <;> omega

/-- Read off the edge starting halfway along a passage. -/
private theorem mid_edge (hi : i < m) (hj : j < m) (large : 4 ≤ cw m i j)
    (lane : C.Lane D i j) :
    ∃ x y, D x y ∧ cw m i (C.pos x) = cw m i j / 2 ∧
      cw m i (C.pos y) = cw m i j / 2 + 1 := by
  have bound := mid_cw_lt hi hj
  unfold Lane at lane
  obtain ⟨x, wx, tail⟩ := C.fwd_cut lane (show cw m i j / 2 - 1 ≤ cw m i j - 2 by omega)
  rw [show cw m i j - 2 - (cw m i j / 2 - 1) = cw m i j - cw m i j / 2 - 2 + 1
    by omega] at tail
  obtain ⟨y, xy, _⟩ := tail
  have wy := Two.append wx (show Walk (C.fwd D) 1 x y from ⟨y, xy, rfl⟩)
  have eqx := C.mid_prefix hi (by omega) wx
  have eqy := C.mid_prefix hi (by omega) wy
  exact ⟨x, y, xy.1, by omega, by omega⟩

private theorem mid_large (force : C.Forced D i j) (both : C.DualLane D i j)
    (large : 4 ≤ cw m i j) :
    ∃ k < m, ¬ C.Single k ∧
      (cw m i k = cw m i j / 2 ∨ cw m i k = cw m i j / 2 + 1) := by
  obtain ⟨x, y, xy, hx, hy⟩ := C.mid_edge force.hi force.hj large both.1
  obtain ⟨u, v, vu, hu, hv⟩ := C.mid_edge force.hi force.hj large both.2
  by_cases sx : C.Single (C.pos x)
  · refine ⟨_, C.lt y, ?_, .inr hy⟩
    intro sy
    have ux := mid_cw_eq force.hi (C.lt u) (C.lt x) (hu.trans hx.symm)
    have vy := mid_cw_eq force.hi (C.lt v) (C.lt y) (hv.trans hy.symm)
    have eu := (sx u ux).trans (sx x rfl).symm
    have ev := (sy v vy).trans (sy y rfl).symm
    exact (force.o x y).2.1 xy (by rw [← eu, ← ev]; exact vu)
  exact ⟨_, C.lt x, sx, .inl hx⟩

/-- At an enlarged interior position the entering and leaving neighbours
are uniquely determined. Removing these two steps gives the two lanes. -/
private theorem mid_cut (hi : i < m) (hj : j < m) (hk : k < m)
    (bk : ¬ C.Single k) (ik : 2 ≤ cw m i k) (kj : 2 ≤ cw m k j)
    (sum : cw m i k + cw m k j = cw m i j) (lane : C.Lane D i j) :
    C.Lane D i k ∧ C.Lane D k j ∧ ∃ z, C.pos z = k ∧ C.Transit D z true := by
  have bound := mid_cw_lt hi hj
  unfold Lane at lane
  obtain ⟨z, first, last⟩ := C.fwd_cut lane (show cw m i k - 1 ≤ cw m i j - 2 by omega)
  have hz := C.mid_prefix hi (by omega) first
  have zk := mid_cw_eq hi (C.lt z) hk (by omega)
  rw [show cw m i k - 1 = cw m i k - 2 + 1 by omega] at first
  rw [show cw m i j - 2 - (cw m i k - 1) = cw m k j - 2 + 1 by omega] at last
  obtain ⟨u, left, uz⟩ := Two.last_arc first
  obtain ⟨v, zv, right⟩ := last
  have eu := C.mid_before (x := u) bk hk (zk ▸ uz.2)
  have ev := C.mid_after (x := v) bk hk (zk ▸ zv.2)
  subst u v
  refine ⟨left, right, z, zk, ?_⟩
  simpa [Transit, zk] using And.intro uz.1 zv.1

/-- A bidirectional arc of length at least four has an interior split
position. The two resulting bidirectional arcs differ in length by at
most two. -/
theorem dual_mid (force : C.Forced D i j) (both : C.DualLane D i j)
    (large : 4 ≤ cw m i j) :
    ∃ k < m, C.Split D k ∧ Apart m i k ∧ Apart m k j ∧
      cw m i k + cw m k j = cw m i j ∧ cw m i k ≤ cw m k j + 2 ∧
      cw m k j ≤ cw m i k + 2 ∧ C.DualLane D i k ∧ C.DualLane D k j := by
  obtain ⟨k, hk, bk, centre⟩ := C.mid_large force both large
  have bound := mid_cw_lt force.hi force.hj
  have sum := mid_cw_sum force.hi force.hj hk (by omega)
  have ik : 2 ≤ cw m i k := by omega
  -- The second candidate may be the final gate, but that gate is a singleton.
  have kj : 2 ≤ cw m k j := by
    by_contra! small
    have one : cw m k j = 1 := by omega
    have edge : Next m k j := by
      have := force.hj
      unfold Next
      unfold cw at one
      split at one <;> omega
    exact C.split_big force.o force.sj ((C.sparse k hk j force.hj edge).resolve_left bk)
  obtain ⟨f, g, x, hx, tx⟩ := C.mid_cut force.hi force.hj hk bk ik kj sum both.1
  obtain ⟨u, v, y, hy, ty⟩ := C.mid_cut force.hi force.hj hk bk ik kj sum both.2
  refine ⟨k, hk, ?_, mid_apart force.hi hk ik (by omega), mid_apart hk force.hj kj (by omega),
    sum, by omega, by omega, ⟨f, u⟩, ⟨g, v⟩⟩
  intro s
  cases s with
  | false => exact ⟨y, hy, C.rev_transit ty⟩
  | true => exact ⟨x, hx, tx⟩

end GPInterval.Copies.Cycle

/-!
# A long bidirectional arc forces a noncollinear triple

Use positive copies at the two ends and a negative copy at a split
position near the midpoint. The two shorter pieces have opposite signs
at their ends, so each costs its clockwise length plus two in either
direction. The complementary arc is longer than the imbalance between
these pieces.
-/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m i j : ℕ} {D : Arcs V} {x y z : V}

private theorem swap_gap (apart : Apart m i j) : Apart m j i :=
  ⟨apart.1.symm, apart.2.2, apart.2.1⟩

private theorem detour {a b c : ℕ}
    (xy : ∀ n, Walk D n x y → a ≤ n) (yz : ∀ n, Walk D n y z → b ≤ n)
    (xz : Walk D c x z) (lt : c < a + b) : ¬ Between D x y z := by
  rintro ⟨u, v, l, r, short⟩
  have := xy u l
  have := yz v r
  exact short c (by omega) xz

variable (C : Cycle V m)

private theorem opposite_lengths {p : Bool} (o : Orients C.graph D)
    (si : C.Split D i) (sj : C.Split D j) (apart : Apart m i j)
    (xi : C.pos x = i) (yj : C.pos y = j)
    (tx : C.Transit D x p) (ty : C.Transit D y (!p))
    (lane : C.DualLane D i j) (near : cw m i j ≤ cw m j i) :
    Walk D (cw m i j + 2) x y ∧ Walk D (cw m i j + 2) y x ∧
    (∀ n, Walk D n x y → cw m i j + 2 ≤ n) ∧
    (∀ n, Walk D n y x → cw m i j + 2 ≤ n) := by
  have out := C.signed_walk o si sj apart xi yj tx ty lane.1
  have back := C.signed_back o sj si (swap_gap apart) yj xi ty tx lane.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases p <;> simpa [cost] using out
  · cases p <;> simpa [cost] using back
  · intro n walk
    have h := C.signed_bound o si sj apart xi yj tx ty walk
    cases p <;> simp [cost] at h <;> omega
  · intro n walk
    have h := C.signed_bound o sj si (swap_gap apart) yj xi ty tx walk
    cases p <;> simp [cost] at h <;> omega

/-- No bidirectional arc can be the longer arc, or tie for length,
when the complementary arc has at least three edges and a forward passage. -/
theorem long_impossible (force : C.Forced D i j) (both : C.DualLane D i j)
    (back : C.Lane D j i) (three : 3 ≤ cw m j i) (lg : cw m j i ≤ cw m i j) : False := by
  have not_three := C.three_block force both
  obtain ⟨k, hk, sk, ik, kj, sum, left, right, first, last⟩ :=
    C.dual_mid force both (by omega)
  obtain ⟨x, xi, tx⟩ := force.si true
  obtain ⟨y, yj, ty⟩ := force.sj true
  obtain ⟨z, zk, tz⟩ := sk false
  have col := force.col xi yj tx ty (z := z) (by rwa [zk]) (by rw [zk]; exact swap_gap kj)
  have loop := cw_total force.hi force.hj force.apart.1
  have li := cw_total force.hi hk ik.1
  have lj := cw_total hk force.hj kj.1
  obtain ⟨xz, zx, lbxz, lbzx⟩ :=
    C.opposite_lengths force.o force.si sk ik xi zk tx tz first (by omega)
  obtain ⟨zy, yz, lbzy, lbyz⟩ :=
    C.opposite_lengths force.o sk force.sj kj zk yj tz ty last (by omega)
  have xy : Walk D (cw m i j) x y := by
    simpa [cost] using C.signed_walk force.o force.si force.sj force.apart xi yj tx ty both.1
  have yx : Walk D (cw m j i) y x := by
    simpa [cost] using C.signed_walk force.o force.sj force.si (swap_gap force.apart)
      yj xi ty tx back
  have lbxy : ∀ n, Walk D n x y → cw m j i ≤ n := by
    intro n walk
    have h := C.signed_bound force.o force.si force.sj force.apart xi yj tx ty walk
    omega
  have lbyx : ∀ n, Walk D n y x → cw m j i ≤ n := by
    intro n walk
    have h := C.signed_bound force.o force.sj force.si (swap_gap force.apart) yj xi ty tx walk
    omega
  rcases col with h | h | h | h | h | h
  · exact detour lbxy lbyz xz (by omega) h
  · exact detour lbxz lbzy xy (by omega) h
  · exact detour lbyx lbxz yz (by omega) h
  · exact detour lbyz lbzx yx (by omega) h
  · exact detour lbzx lbxy zy (by omega) h
  · exact detour lbzy lbyx zx (by omega) h

end GPInterval.Copies.Cycle
