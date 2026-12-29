import GPCycleLong

/-!
# Extending a shortest path through an inward pair

A bidirectional passage gives a shortcut from the first vertex to the
outgoing neighbour of the second. Thus any shortest path continuing
past the second vertex must use the complementary arc of the cycle.
-/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m i j : ℕ} {D : Arcs V} {x y z : V}

/-- The part between the first exit and second entry has to be
short enough that a direct walk to the second exit gives no saving. -/
private theorem extended_geo {u v w : V} {s : ℕ} (xy : x ≠ y)
    (skip : ¬ D x y) (yz : y ≠ z)
    (exit : ∀ t, D x t → t = u) (entry : ∀ t, D t y → t = v) (leave : ∀ t, D y t → t = w)
    (shortcut : Walk D (s-2) u w) (h : Between D x y z) :
    ∃ n, n < s ∧ Geo D u v n := by
  obtain ⟨a, b, left, right, whole⟩ := geo_between h
  cases a with
  | zero => exact (xy left.1).elim
  | succ a =>
    obtain ⟨p, xp, tail⟩ := geo_front left
    cases a with
    | zero => exact (skip ((show p = y from tail.1) ▸ xp)).elim
    | succ n =>
      obtain ⟨q, mid, qy⟩ := geo_back tail
      cases b with
      | zero => exact (yz right.1).elim
      | succ b =>
        obtain ⟨r, yr, rest⟩ := geo_front right
        obtain rfl := exit p xp
        obtain rfl := entry q qy
        obtain rfl := leave r yr
        refine ⟨n, ?_, mid⟩
        by_contra! large
        exact whole.2 (s-2+1+b) (by omega)
          (append (show Walk D (s-2+1) x r from ⟨p, xp, shortcut⟩) rest.1)

private theorem cw_post_eq (hi : i < m) (hj : j < m) :
    cw m (post m i) (post m j) = cw m i j := by
  unfold cw post
  split_ifs <;> omega

private theorem cw_prev_eq (hi : i < m) (hj : j < m) :
    cw m (prev m i) (prev m j) = cw m i j := by
  unfold cw prev
  split_ifs <;> omega

variable (C : Cycle V m)

private theorem pre_gate (hi : i < m) (big : ¬ C.Single i) :
    C.pos (C.rep (prev m i)) = prev m i ∧ C.Single (prev m i) := by
  have hm := C.hm
  have lt : prev m i < m := by unfold prev; split <;> omega
  exact ⟨C.at_rep _ lt, (C.sparse _ lt _ hi (by unfold Next prev; split <;> omega)).resolve_right big⟩

private theorem post_gate (hi : i < m) (big : ¬ C.Single i) :
    C.pos (C.rep (post m i)) = post m i ∧ C.Single (post m i) := by
  have lt : post m i < m := by unfold post; split <;> omega
  exact ⟨C.at_rep _ lt, (C.sparse _ hi _ lt (by unfold Next post; split <;> omega)).resolve_left big⟩

/-- Removing two clockwise steps across an enlarged position leaves
the singleton neighbour on the opposite side. -/
private theorem across_gate (hi : i < m) (big : ¬ C.Single i) (w : Walk (C.fwd D) 2 x y) :
    x = C.rep (prev m i) ↔ y = C.rep (post m i) := by
  obtain ⟨u, xu, v, uv, vy⟩ := w
  obtain rfl : v = y := vy
  have hx := C.lt x
  have hu := C.lt u
  have hv := C.lt v
  have first := xu.2
  have last := uv.2
  unfold cyclic Next at first last
  obtain ⟨pre, left⟩ := C.pre_gate hi big
  obtain ⟨nxt, right⟩ := C.post_gate hi big
  constructor
  · intro e
    have start := (congrArg C.pos e).trans pre
    apply right
    unfold prev at start
    unfold post
    split_ifs at start ⊢ <;> omega
  intro e
  have finish := (congrArg C.pos e).trans nxt
  apply left
  unfold post at finish
  unfold prev
  split_ifs at finish ⊢ <;> omega

/-- If a shortest walk visits both inward copies before a third vertex,
the complementary route must be available and no longer than the given one. -/
theorem inward_stop (force : C.Forced D i j) (both : C.DualLane D i j)
    (xi : C.pos x = i) (yj : C.pos y = j) (tx : C.Transit D x true) (ty : C.Transit D y false)
    (zx : Apart m i (C.pos z)) (zy : Apart m j (C.pos z))
    (h : Between D x y z ∨ Between D y x z) :
    cw m j i ≤ cw m i j ∧ (C.Lane D j i ∨ C.Lane (rev D) j i) := by
  have bi := C.split_big force.o force.si
  have bj := C.split_big force.o force.sj
  have two := (cw_apart force.hi force.hj force.apart).2
  have xy : x ≠ y := ne_of_apply_ne C.pos (by rw [xi, yj]; exact force.apart.1)
  have non : ¬ C.graph x y := by
    rw [graph, xi, yj]
    exact fun e => e.elim force.apart.2.1 force.apart.2.2
  rcases h with h | h
  · -- The two gates in this order are the successors of i and j.
    have yz : y ≠ z := ne_of_apply_ne C.pos (by rw [yj]; exact zy.1)
    obtain ⟨n, lt, g⟩ := extended_geo (s := cw m i j) xy (fun e => non ((force.o _ _).1 e)) yz
      (fun _ => C.transit_out force.o force.si xi tx)
      (fun _ => C.transit_in force.o force.sj yj ty)
      (fun _ => C.transit_out force.o force.sj yj ty) (C.fwd_walk both.1) h
    change Geo D (C.rep (post m i)) (C.rep (post m j)) n at g
    obtain ⟨pi, si⟩ := C.post_gate force.hi bi
    obtain ⟨pj, sj⟩ := C.post_gate force.hj bj
    have ways := C.gate_geo (a := n) (b := 0) force.o (pi.symm ▸ si) (pj.symm ▸ sj) g g.1 rfl
    rw [Nat.add_zero, pi, pj, cw_post_eq force.hi force.hj, cw_post_eq force.hj force.hi] at ways
    obtain ⟨rfl, _, path⟩ := ways.resolve_left (fun e => lt.ne e.1)
    obtain ⟨w, before, tail⟩ := C.fwd_cut path (Nat.sub_le _ 2)
    rw [show cw m j i - (cw m j i - 2) = 2 by omega] at tail
    have eq := (C.across_gate force.hi bi tail).mpr rfl
    rw [eq] at before
    exact ⟨lt.le, .inr before⟩
  -- In the other order the gates are the predecessors of j and i.
  have xz : x ≠ z := ne_of_apply_ne C.pos (by rw [xi]; exact zx.1)
  obtain ⟨n, lt, g⟩ := extended_geo (s := cw m i j) xy.symm
    (fun e => non ((C.sym y x).mp ((force.o _ _).1 e))) xz
    (fun _ => C.transit_out force.o force.sj yj ty)
    (fun _ => C.transit_in force.o force.si xi tx)
    (fun _ => C.transit_out force.o force.si xi tx) (rev_walk (C.fwd_walk both.2)) h
  change Geo D (C.rep (prev m j)) (C.rep (prev m i)) n at g
  obtain ⟨pi, si⟩ := C.pre_gate force.hi bi
  obtain ⟨pj, sj⟩ := C.pre_gate force.hj bj
  have ways := C.gate_geo (a := n) (b := 0) force.o (pj.symm ▸ sj) (pi.symm ▸ si) g g.1 rfl
  rw [Nat.add_zero, pj, pi, cw_prev_eq force.hj force.hi, cw_prev_eq force.hi force.hj] at ways
  obtain ⟨rfl, path, _⟩ := ways.resolve_right (fun e => lt.ne e.1)
  obtain ⟨w, head, after⟩ := C.fwd_cut path two
  have eq := (C.across_gate force.hj bj head).mp rfl
  rw [eq] at after
  exact ⟨lt.le, .inl after⟩

end GPInterval.Copies.Cycle

/-! # Access to the exterior segment

If there is no exterior route, a shortest path through the inward pair
cannot extend beyond it. Every vertex away from the pair must therefore
reach a split position. Reversal supplies access in the other direction.
-/

namespace GPInterval.Copies.Cycle
open Two
variable {V : Type*} {m : ℕ} (C : Cycle V m) {D : Arcs V} {i j : ℕ}

theorem reach_split (force : C.Forced D i j) (both : C.DualLane D i j)
    (no : ¬ (C.Lane D j i ∨ C.Lane (rev D) j i))
    (u : V) (ai : Apart m i (C.pos u)) (aj : Apart m j (C.pos u)) :
    ∃ x, (C.pos x = i ∨ C.pos x = j) ∧ ∃ n, Walk D n u x := by
  obtain ⟨x,xi,tx⟩ := force.si true
  obtain ⟨y,yj,ty⟩ := force.sj false
  have stop := fun h => no (C.inward_stop force both xi yj tx ty ai aj h).2
  rcases force.col xi yj tx ty ai aj with h | h | h | h | h | h
  · exact (stop (.inl h)).elim
  · obtain ⟨_,n,_,w,_⟩ := h
    exact ⟨y,.inr yj,n,w⟩
  · exact (stop (.inr h)).elim
  · obtain ⟨_,n,_,w,_⟩ := h
    exact ⟨x,.inl xi,n,w⟩
  · obtain ⟨n,_,w,_⟩ := h
    exact ⟨x,.inl xi,n,w⟩
  obtain ⟨n,_,w,_⟩ := h
  exact ⟨y,.inr yj,n,w⟩

theorem from_split (force : C.Forced D i j) (both : C.DualLane D i j)
    (no : ¬ (C.Lane D j i ∨ C.Lane (rev D) j i))
    (u : V) (ai : Apart m i (C.pos u)) (aj : Apart m j (C.pos u)) :
    ∃ x, (C.pos x = i ∨ C.pos x = j) ∧ ∃ n, Walk D n x u := by
  obtain ⟨x,hx,n,w⟩ := C.reach_split (C.rev_forced force) both.symm
    (fun h => no h.symm) u ai aj
  exact ⟨x,hx,n,rev_walk w⟩

end GPInterval.Copies.Cycle

/-! # Excluding the shorter bidirectional arc

Let s be the length of the bidirectional arc, and b the length of the
opposite arc. Choose a vertex z on the latter at distances p from its
first position and q from its last, with p and q differing by at most one.
We count the steps adjacent to the split positions in p and q.
-/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {D : Arcs V} {x y z : V} {m i j k s b p q n : ℕ}

private structure ShortArc (s b p q : ℕ) : Prop where
  short : s < b
  two : 2 ≤ s
  left : 2 ≤ p
  right : 2 ≤ q
  balance : p ≤ q + 1
  balance' : q ≤ p + 1
  total : p + q = b

private theorem geo_le (g : Geo D x y n) (w : Walk D k x y) : n ≤ k :=
  le_of_not_gt fun lt => g.2 k lt w

/-- With the inward signs, z must come before both chosen copies.
Whichever of them z reaches directly determines the other distance. -/
private theorem inward_distances (arc : ShortArc s b p q)
    (col : Col D x y z) (stop : ¬ (Between D x y z ∨ Between D y x z))
    (xy : Geo D x y (s+2)) (yx : Geo D y x (s+2))
    (zx : ∀ n, Walk D n z x → q ≤ n) (zy : ∀ n, Walk D n z y → p ≤ n)
    (xz : ∀ n, Walk D n x z → q+2 ≤ n ∨ s+p ≤ n)
    (yz : ∀ n, Walk D n y z → p+2 ≤ n ∨ s+q ≤ n) :
    (Walk D q z x → Geo D z y (q+s+2)) ∧ (Walk D p z y → Geo D z x (p+s+2)) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := arc
  rcases col with h | h | h | h | h | h
  · exact (stop (.inl h)).elim
  · obtain ⟨a, c, u, v, w⟩ := geo_between h
    have := geo_unique xy w
    have := xz a u.1
    have := zy c v.1
    omega
  · exact (stop (.inr h)).elim
  · obtain ⟨a, c, u, v, w⟩ := geo_between h
    have := geo_unique yx w
    have := yz a u.1
    have := zx c v.1
    omega
  · obtain ⟨a, c, u, v, w⟩ := geo_between h
    have := geo_unique xy v
    have := zx a u.1
    constructor
    · intro route
      have := geo_le u route
      rwa [show q+s+2 = a+c by omega]
    intro route
    have := geo_le w route
    omega
  · obtain ⟨a, c, u, v, w⟩ := geo_between h
    have := geo_unique yx v
    have := zy a u.1
    constructor
    · intro route
      have := geo_le w route
      omega
    intro route
    have := geo_le u route
    rwa [show p+s+2 = a+c by omega]

/-- For the two negative signs, only lower bounds are needed on the two
shorter distances. If s = 2 the weaker bound can lose one step, but then
b ≥ 4 still makes the competing route too long. -/
private theorem negative_contradiction (arc : ShortArc s b p q) (col : Col D x y z)
    (xz : Geo D x z (p+s+2)) (zy : Geo D z y (q+s+2))
    (zx : Walk D (q+2) z x) (yz : Walk D (p+2) y z)
    (xy : Walk D (s+4) x y) (yx : Walk D s y x)
    (lz : ∀ n, Walk D n z x → q+2 ≤ n ∨ s+p ≤ n)
    (rz : ∀ n, Walk D n y z → p+2 ≤ n ∨ s+q ≤ n)
    (long : ∀ n, Walk D n x y → s+4 ≤ n ∨ b ≤ n) : False := by
  obtain ⟨_, _, _, _, _, _, _⟩ := arc
  rcases col with h | h | h | h | h | h <;> obtain ⟨a, c, u, v, w⟩ := geo_between h
  · have := geo_unique xz w
    have := long a u.1
    have := rz c v.1
    omega
  · have := geo_unique xz u
    have := geo_unique zy v
    have := geo_le w xy
    omega
  · have := geo_unique xz v
    have := geo_le w yz
    omega
  · have := rz a u.1
    have := lz c v.1
    have := geo_le w yx
    omega
  · have := geo_unique zy w
    have := lz a u.1
    have := long c v.1
    omega
  · have := geo_unique zy u
    have := geo_le w zx
    omega

private structure Midpoint (m i j k p q : ℕ) : Prop where
  arc : ShortArc (cw m i j) (cw m j i) p q
  ik : Apart m i k
  jk : Apart m j k
  ki : cw m k i = q
  jk_len : cw m j k = p
  ik_len : cw m i k = cw m i j + p
  kj : cw m k j = cw m i j + q

private theorem apart_cw (hi : i < m) (hk : k < m) (low : 2 ≤ cw m i k)
    (high : cw m i k + 2 ≤ m) : Apart m i k ∧ Apart m k i := by
  unfold Apart Next
  unfold cw at low high
  split_ifs at * <;> omega

private theorem first_step (hi : i < m) (hk : k < m)
    (short : cw m (post m i) k + 1 < m) : cw m i k = cw m (post m i) k + 1 := by
  unfold cw post at *
  split_ifs at * <;> omega

private theorem last_step (hi : i < m) (hk : k < m)
    (short : cw m k (prev m i) + 1 < m) : cw m k i = cw m k (prev m i) + 1 := by
  unfold cw prev at *
  split_ifs at * <;> omega

private theorem post_cost (hi : i < m) (hk : k < m)
    (rest : cw m (post m i) k ≤ n ∨ cw m k (post m i) ≤ n) :
    cw m k i + 2 ≤ n+1 ∨ cw m i k ≤ n+1 := by
  unfold cw at rest ⊢
  unfold post at rest
  split_ifs at * <;> omega

private theorem prev_cost (hi : i < m) (hk : k < m)
    (rest : cw m (prev m i) k ≤ n ∨ cw m k (prev m i) ≤ n) :
    cw m i k + 2 ≤ n+1 ∨ cw m k i ≤ n+1 := by
  unfold cw at rest ⊢
  unfold prev at rest
  split_ifs at * <;> omega

variable (C : Cycle V m)

/-- Cut the complementary directed passage at a midpoint. Both adjacent
split positions are at least two steps away. -/
private theorem middle_short (force : C.Forced D i j) (back : C.Lane D j i)
    (three : 3 ≤ cw m j i) (sm : cw m i j < cw m j i) :
    ∃ z p q, Midpoint m i j (C.pos z) p q ∧
      Walk D (p-1) (C.rep (post m j)) z ∧ Walk D (q-1) z (C.rep (prev m i)) := by
  have tot := cw_total force.hi force.hj force.apart.1
  have two := (cw_apart force.hi force.hj force.apart).1
  have hm := force.hm
  let p := cw m j i / 2
  let q := cw m j i - p
  have arc : ShortArc (cw m i j) (cw m j i) p q := by
    unfold q p
    constructor <;> omega
  have hp := arc.left
  have hq := arc.right
  have len := arc.total
  obtain ⟨z, left, right⟩ := C.fwd_cut back (show p-1 ≤ cw m j i - 2 by omega)
  rw [show cw m j i - 2 - (p-1) = q-1 by omega] at right
  have a := C.fwd_step left (by omega)
  have c := C.fwd_step right (by omega)
  have hi := force.hi
  have hj := force.hj
  rw [C.at_rep (post m j) (by unfold post; split <;> omega)] at a
  rw [C.at_rep (prev m i) (by unfold prev; split <;> omega)] at c
  have jk : cw m j (C.pos z) = p := by
    rw [first_step hj (C.lt z) (by omega), a]
    omega
  have ki : cw m (C.pos z) i = q := by
    rw [last_step hi (C.lt z) (by omega), c]
    omega
  have az := (apart_cw (C.lt z) hi (by omega) (by omega)).2
  have bz := (apart_cw hj (C.lt z) (by omega) (by omega)).1
  have := cw_total hi (C.lt z) az.1
  have := cw_total hj (C.lt z) bz.1
  exact ⟨z, p, q, ⟨arc, az, bz, ki, jk, by omega, by omega⟩, C.fwd_walk left, C.fwd_walk right⟩

private theorem left_cost (force : C.Forced D i j) (mid : Midpoint m i j (C.pos z) p q)
    (xi : C.pos x = i) (tx : C.Transit D x true) :
    ∀ n, Walk D n x z → q+2 ≤ n ∨ cw m i j + p ≤ n := by
  rintro (_ | n) walk
  · exact (mid.ik.1 (xi.symm.trans (congrArg C.pos (show x = z from walk)))).elim
  obtain ⟨v, xv, vz⟩ := walk
  have eq : v = C.rep (post m i) := C.transit_out force.o force.si xi tx xv
  have rest := C.walk_cw_bound force.o vz
  have hi := force.hi
  rw [eq, C.at_rep (post m i) (by unfold post; split <;> omega)] at rest
  simpa only [mid.ki, mid.ik_len] using post_cost hi (C.lt z) rest

private theorem right_cost (force : C.Forced D i j) (mid : Midpoint m i j (C.pos z) p q)
    (yj : C.pos y = j) (ty : C.Transit D y false) :
    ∀ n, Walk D n y z → p+2 ≤ n ∨ cw m i j + q ≤ n := by
  rintro (_ | n) walk
  · exact (mid.jk.1 (yj.symm.trans (congrArg C.pos (show y = z from walk)))).elim
  obtain ⟨v, yv, vz⟩ := walk
  have eq : v = C.rep (prev m j) := C.transit_out force.o force.sj yj ty yv
  have rest := C.walk_cw_bound force.o vz
  have hj := force.hj
  rw [eq, C.at_rep (prev m j) (by unfold prev; split <;> omega)] at rest
  simpa only [mid.jk_len, mid.kj] using prev_cost hj (C.lt z) rest

private theorem inward_short (force : C.Forced D i j) (both : C.DualLane D i j)
    (mid : Midpoint m i j (C.pos z) p q) (xi : C.pos x = i) (yj : C.pos y = j)
    (tx : C.Transit D x true) (ty : C.Transit D y false) :
    (Walk D q z x → Geo D z y (q + cw m i j + 2)) ∧
    (Walk D p z y → Geo D z x (p + cw m i j + 2)) := by
  have sm := mid.arc.short
  have ap := (C.swap_forced force).apart
  have xy : Geo D x y (cw m i j + 2) := by
    refine ⟨C.signed_walk force.o force.si force.sj force.apart xi yj tx ty both.1, ?_⟩
    intro n lt w
    have := C.signed_bound force.o force.si force.sj force.apart xi yj tx ty w
    simp [cost] at this
    omega
  have yx : Geo D y x (cw m i j + 2) := by
    refine ⟨C.signed_back force.o force.sj force.si ap yj xi ty tx both.2, ?_⟩
    intro n lt w
    have := C.signed_bound force.o force.sj force.si ap yj xi ty tx w
    simp [cost] at this
    omega
  have col := force.col xi yj tx ty mid.ik mid.jk
  refine inward_distances mid.arc col (fun h =>
    sm.not_ge (C.inward_stop force both xi yj tx ty mid.ik mid.jk h).1)
    xy yx ?_ ?_ (C.left_cost force mid xi tx) (C.right_cost force mid yj ty)
  · intro n w
    have h := C.walk_cw_bound force.o w
    rw [xi, mid.ki, mid.ik_len] at h
    have := mid.arc.two
    have := mid.arc.balance'
    omega
  intro n w
  have h := C.walk_cw_bound force.o w
  rw [yj, mid.kj, mid.jk_len] at h
  have := mid.arc.two
  have := mid.arc.balance
  omega

/-- The shorter arc cannot be traversable both ways when the longer
complementary arc admits a clockwise passage. -/
theorem short_impossible (force : C.Forced D i j) (both : C.DualLane D i j)
    (back : C.Lane D j i) (three : 3 ≤ cw m j i) (sm : cw m i j < cw m j i) : False := by
  obtain ⟨z, p, q, mid, before, after⟩ := C.middle_short force back three sm
  obtain ⟨x, xi, tx⟩ := force.si false
  obtain ⟨y, yj, ty⟩ := force.sj false
  obtain ⟨u, ui, tu⟩ := force.si true
  obtain ⟨v, vj, tv⟩ := force.sj true
  -- A clockwise walk runs from v through z to u.
  have zu : Walk D q z u := by
    have arc := tu
    simp [Transit, ui] at arc
    have := mid.arc.right
    have route := append after (show Walk D 1 (C.rep (prev m i)) u from ⟨u, arc.1, rfl⟩)
    rwa [show q - 1 + 1 = q by omega] at route
  have vz : Walk D p v z := by
    have arc := tv
    simp [Transit, vj] at arc
    have := mid.arc.left
    have route : Walk D (p-1+1) v z := ⟨_, arc.2, before⟩
    rwa [show p - 1 + 1 = p by omega] at route
  -- Apply the inward argument in both orientations.
  have zy := (C.inward_short force both mid ui yj tu ty).1 zu
  have flip := C.rev_forced force
  have xr : C.Transit (rev D) x true := C.rev_transit tx
  have vr : C.Transit (rev D) v false := C.rev_transit tv
  have zx := (C.inward_short flip ⟨both.2, both.1⟩ mid xi vj xr vr).2 (rev_walk vz)
  have xz : Geo D x z (p + cw m i j + 2) :=
    ⟨rev_walk zx.1, fun n h w => zx.2 n h (rev_walk w)⟩
  -- The two negative copies must also be collinear with z.
  refine negative_contradiction mid.arc (force.col xi yj tx ty mid.ik mid.jk) xz zy
    (append zu (C.opposite_walk (ui.trans xi.symm) tu tx)) ?_
    (C.signed_walk force.o force.si force.sj force.apart xi yj tx ty both.1)
    (C.signed_back force.o force.sj force.si (C.swap_forced force).apart yj xi ty tx both.2)
    (fun n w => C.left_cost flip mid xi xr n (rev_walk w)) (C.right_cost force mid yj ty) ?_
  · rw [Nat.add_comm]
    exact append (C.opposite_walk (yj.trans vj.symm) ty tv) vz
  intro n w
  exact C.signed_bound force.o force.si force.sj force.apart xi yj tx ty w

end GPInterval.Copies.Cycle
