import GPCycleGates

/-! # The middle of three split positions

Remove one edge from each end of the shortest path. The remaining
path joins singleton positions, so it follows one cyclic direction
through the middle copy. Cutting at the intervening singletons gives
the two passages required by its transit sign.
-/

namespace GPInterval.Copies.Cycle
open Two
variable {V : Type*} {m i j k n a b : ℕ} (C : Cycle V m)
  {D : Arcs V} {x y z u v : V} {p q : Bool}

/-- One end of the walk is the middle split position. At the other
end the first or last edge of the geodesic has already been removed. -/
private theorem window {r s : ℕ}
    (hi : i < m) (hj : j < m) (hr : r < m) (hs : s < m)
    (ij : Apart m i j)
    (side : ((Next m i r ∨ Next m r i) ∧ s = j) ∨ (r = i ∧ (Next m j s ∨ Next m s j))) :
    cw m i j ≤ cw m r s + 1 ∧
      cw m r (post m i) + (cw m i j - 2) ≤ cw m r s := by
  unfold Apart Next at ij
  unfold Next at side
  rcases side with ⟨e, rfl⟩ | ⟨rfl, e⟩ <;>
    unfold cw post <;> split_ifs <;> omega

private theorem clockwise_order (hi : i < m) (hj : j < m) (hk : k < m)
    (ik : Apart m i k) (short : cw m i j + cw m j k ≤ m+1) :
    cw m i j + cw m j k = cw m i k := by
  unfold Apart Next at ik
  unfold cw at *
  split_ifs at * <;> omega

private theorem cw_right {r : ℕ} (hi : i < m) (hj : j < m) (hr : r < m)
    (eq : cw m i j = cw m i r) : j = r := by
  unfold cw at eq
  split_ifs at eq <;> omega

private theorem gate_spacing (hi : i < m) (hj : j < m) (ij : Apart m i j) :
    cw m (post m i) (prev m j) = cw m i j - 2 := by
  unfold Apart Next at ij
  unfold cw post prev
  split_ifs <;> omega

private theorem single_side (hi : i < m) (hj : j < m) (bi : ¬ C.Single i)
    (adj : Next m i j ∨ Next m j i) : C.Single j := by
  rcases adj with h | h
  · exact (C.sparse _ hi _ hj h).resolve_left bi
  exact (C.sparse _ hj _ hi h).resolve_right bi

/-- Cut out the part between the two singleton neighbours facing each other. -/
private theorem passage
    (hi : i < m) (hj : j < m) (bi : ¬ C.Single i) (bj : ¬ C.Single j)
    (ij : Apart m i j) (walk : Walk (C.fwd D) n u v) (short : n < m)
    (side : ((Next m i (C.pos u) ∨ Next m (C.pos u) i) ∧ C.pos v = j) ∨
      (C.pos u = i ∧ (Next m j (C.pos v) ∨ Next m (C.pos v) j))) :
    cw m i j ≤ n + 1 ∧ C.Lane D i j := by
  have room := window hi hj (C.lt u) (C.lt v) ij side
  rw [C.fwd_step walk short] at room
  have hm := C.hm
  have hp : post m i < m := by unfold post; split <;> omega
  have hq : prev m j < m := by unfold prev; split <;> omega
  obtain ⟨r, head, tail⟩ := C.fwd_cut walk (a := cw m (C.pos u) (post m i)) (by omega)
  have pr := cw_right (C.lt u) (C.lt r) hp (C.fwd_step head (by omega))
  obtain ⟨s, mid, _⟩ := C.fwd_cut tail (a := cw m i j - 2) (by omega)
  have ps : C.pos s = prev m j := by
    apply cw_right (C.lt r) (C.lt s) hq
    rw [C.fwd_step mid (by omega), pr, gate_spacing hi hj ij]
  have left := C.single_side hi hp bi (.inl (by unfold Next post; split <;> omega))
  have right := C.single_side hj hq bj (.inr (by unfold Next prev; split <;> omega))
  rw [left r pr, right s ps] at mid
  exact ⟨room.1, mid⟩

private theorem clockwise_pass (o : Orients C.graph D)
    (si : C.Split D i) (sj : C.Split D j) (sk : C.Split D k)
    (ij : Apart m i j) (jk : Apart m j k) (ik : Apart m i k)
    (hi : i < m) (yj : C.pos y = j) (hk : k < m)
    (start : Next m i (C.pos u) ∨ Next m (C.pos u) i)
    (finish : Next m k (C.pos v) ∨ Next m (C.pos v) k)
    (ty : C.Transit D y q) (short : a+b < m)
    (left : Walk (C.fwd D) a u y) (right : Walk (C.fwd D) b y v) :
    q = true ∧ cw m i j + cw m j k = cw m i k ∧ C.Lane D i j ∧ C.Lane D j k := by
  have hj : j < m := yj ▸ C.lt y
  have bj := C.split_big o sj
  obtain ⟨l, passageL⟩ := C.passage hi hj (C.split_big o si) bj ij left
    (by omega) (.inl ⟨start, yj⟩)
  obtain ⟨r, passageR⟩ := C.passage hj hk bj (C.split_big o sk) jk right
    (by omega) (.inr ⟨yj, finish⟩)
  refine ⟨?_, clockwise_order hi hj hk ik (by omega), passageL, passageR⟩
  have := (cw_apart hj hk jk).1
  obtain ⟨d, rfl⟩ : ∃ d, b = d+1 := ⟨b-1, by omega⟩
  obtain ⟨w, step, _⟩ := right
  cases q with
  | true => rfl
  | false =>
    have hm := C.hm
    have hp : prev m j < m := by unfold prev; split <;> omega
    have pos : w = C.rep (prev m j) := C.transit_out o sj yj ty step.1
    have dir := step.2
    rw [cyclic, yj, pos, C.at_rep _ hp] at dir
    unfold Next prev at dir
    split at dir <;> omega

private theorem apart_reverse (ij : Apart m i j) : Apart m j i :=
  ⟨ij.1.symm, ij.2.2, ij.2.1⟩

/-- On a shortest path meeting three split positions, the middle sign
fixes the direction of both incident passages and the cyclic order. -/
theorem middle_pass (o : Orients C.graph D)
    (si : C.Split D i) (sj : C.Split D j) (sk : C.Split D k)
    (ij : Apart m i j) (jk : Apart m j k) (ik : Apart m i k)
    (xi : C.pos x = i) (yj : C.pos y = j) (zk : C.pos z = k)
    (ty : C.Transit D y q) (bet : Between D x y z) :
    (q = true ∧ cw m i j + cw m j k = cw m i k ∧ C.Lane D i j ∧ C.Lane D j k) ∨
    (q = false ∧ cw m k j + cw m j i = cw m k i ∧ C.Lane (rev D) k j ∧ C.Lane (rev D) j i) := by
  subst i j k
  obtain ⟨l, r, gl, gr, g⟩ := geo_between bet
  have lp := geo_pos gl (ne_of_apply_ne C.pos ij.1)
  have rp := geo_pos gr (ne_of_apply_ne C.pos jk.1)
  obtain ⟨a, rfl⟩ : ∃ a, l = a+1 := ⟨l-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = b+1 := ⟨r-1, by omega⟩
  obtain ⟨u, xu, left⟩ := gl.1
  obtain ⟨v, right, vz⟩ := last_arc gr.1
  have mid : Geo D u v (a+b) := by
    refine ⟨Two.append left right, ?_⟩
    intro n hn w
    exact g.2 (n+2) (by omega) ⟨u, xu, Two.append w (show Walk D 1 v z from ⟨z, vz, rfl⟩)⟩
  have start := (o _ _).1 xu
  have finish := (C.sym _ _).mp ((o _ _).1 vz)
  have hu := C.lt u
  have hv := C.lt v
  have su := C.single_side (C.lt x) hu (C.split_big o si) start
  have sv := C.single_side (C.lt z) hv (C.split_big o sk) finish
  rcases C.gate_geo o su sv mid left right with ⟨eq, f, g⟩ | ⟨eq, f, g⟩
  · have short : a+b < m := by unfold cw at eq; split at eq <;> omega
    exact .inl (C.clockwise_pass o si sj sk ij jk ik (C.lt x) rfl (C.lt z) start finish
      ty short f g)
  have short : b+a < m := by unfold cw at eq; split at eq <;> omega
  have revPass := C.clockwise_pass (C.rev_orients o) (C.rev_split sk) (C.rev_split sj)
    (C.rev_split si) (apart_reverse jk) (apart_reverse ij) (apart_reverse ik)
    (C.lt z) rfl (C.lt x) finish start (C.rev_transit ty) short f g
  exact .inr ⟨by simpa using revPass.1, revPass.2⟩

end GPInterval.Copies.Cycle

/-!
# A third split forces a passage in both directions

Choose the signs at three split positions independently. If each position
had a sign preventing it from being the middle of a geodesic, those three
choices would contradict forced collinearity. At a position that works as
middle with either sign, the cyclic order fixes the same two gaps for
both passages. When this is the third position we join the passages.
-/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m : ℕ} (C : Cycle V m)
  {i j k : ℕ} {D : Arcs V} {x y z : V} {q : Bool}

/-- The clockwise transit at an intermediate split position joins
the two passages between the singleton neighbours. -/
theorem lane_join (hk : k < m) (hi : i < m) (hj : j < m)
    (ik : Apart m i k) (jk : Apart m j k) (sk : C.Split D k)
    (eq : cw m i k + cw m k j = cw m i j)
    (left : C.Lane D i k) (right : C.Lane D k j) : C.Lane D i j := by
  obtain ⟨u, uk, tr⟩ := sk true
  simp only [Transit, uk, ↓reduceIte] at tr
  have via : Walk (C.fwd D) 2 (C.rep (prev m k)) (C.rep (post m k)) := by
    refine ⟨u, ⟨tr.1, ?_⟩, _, ⟨tr.2, ?_⟩, rfl⟩
    · rw [cyclic, uk, C.at_rep _ (by unfold prev; split <;> omega)]
      unfold Next prev
      split <;> omega
    rw [cyclic, uk, C.at_rep _ (by unfold post; split <;> omega)]
    unfold Next post
    split <;> omega
  have := (cw_apart hi hk ik).1
  have := (cw_apart hj hk jk).2
  unfold Lane at left right ⊢
  rw [show cw m i j - 2 = cw m i k - 2 + 2 + (cw m k j - 2) by omega]
  exact Two.append (Two.append left via) right

private theorem turn_apart (h : Apart m i j) : Apart m j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- A necessary condition for j to be the middle, with its given sign.
The order of the two endpoints is left open. -/
private def Possible (D : Arcs V) (i j k : ℕ) (q : Bool) : Prop :=
  let E := if q then D else rev D
  (cw m i j + cw m j k = cw m i k ∧ C.Lane E i j ∧ C.Lane E j k) ∨
  (cw m k j + cw m j i = cw m k i ∧ C.Lane E k j ∧ C.Lane E j i)

private theorem possible_of_middle (o : Orients C.graph D)
    (si : C.Split D i) (sj : C.Split D j) (sk : C.Split D k)
    (ij : Apart m i j) (jk : Apart m j k) (ik : Apart m i k)
    (xi : C.pos x = i) (yj : C.pos y = j) (zk : C.pos z = k)
    (ty : C.Transit D y q) (bet : Between D x y z ∨ Between D z y x) :
    C.Possible D i j k q := by
  rcases bet with bet | bet
  · rcases C.middle_pass o si sj sk ij jk ik xi yj zk ty bet with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl h
    exact Or.inr h
  rcases C.middle_pass o sk sj si (turn_apart jk) (turn_apart ij) (turn_apart ik)
    zk yj xi ty bet with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inr h
  exact Or.inl h

/-- The two cyclic orders cannot both be clockwise. Hence changing
the middle sign supplies the missing direction on the same gaps. -/
private theorem both_possible (hi : i < m) (hj : j < m) (hk : k < m)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (both : ∀ q, C.Possible D i j k q) :
    (cw m i j + cw m j k = cw m i k ∧ C.DualLane D i j ∧ C.DualLane D j k) ∨
    (cw m k j + cw m j i = cw m k i ∧ C.DualLane D k j ∧ C.DualLane D j i) := by
  have := cw_total hi hj ij
  have := cw_total hj hk jk
  have := cw_total hi hk ik
  rcases both true with ⟨ord, a, b⟩ | ⟨ord, a, b⟩ <;>
    rcases both false with ⟨other, c, d⟩ | ⟨other, c, d⟩
  · exact Or.inl ⟨ord, ⟨a, c⟩, b, d⟩
  · omega
  · omega
  exact Or.inr ⟨ord, ⟨a, c⟩, b, d⟩

/-- If all sign choices are collinear, one of the three positions
must allow the middle role for both signs. -/
private theorem common_middle (force : C.Forced D i j) (sk : C.Split D k)
    (ik : Apart m i k) (jk : Apart m j k) :
    (∀ p, C.Possible D j i k p) ∨ (∀ q, C.Possible D i j k q) ∨
      (∀ r, C.Possible D i k j r) := by
  by_contra! no
  obtain ⟨⟨p, np⟩, ⟨q, nq⟩, r, nr⟩ := no
  obtain ⟨x, xi, tx⟩ := force.si p
  obtain ⟨y, yj, ty⟩ := force.sj q
  obtain ⟨z, zk, tz⟩ := sk r
  have col := force.col xi yj tx ty (z := z) (zk.symm ▸ ik) (zk.symm ▸ jk)
  have nx := mt (C.possible_of_middle force.o force.sj force.si sk
    (turn_apart force.apart) ik jk yj xi zk tx) np
  have ny := mt (C.possible_of_middle force.o force.si force.sj sk
    force.apart jk ik xi yj zk ty) nq
  have nz := mt (C.possible_of_middle force.o force.si sk force.sj
    ik (turn_apart jk) force.apart xi zk yj tz) nr
  rcases col with h | h | h | h | h | h
  · exact ny (.inl h)
  · exact nz (.inl h)
  · exact nx (.inl h)
  · exact nz (.inr h)
  · exact nx (.inr h)
  exact ny (.inr h)

/-- A third split forces one of the two arcs between the original
positions to admit travel in both directions. -/
theorem third_split (force : C.Forced D i j) (sk : C.Split D k) (hk : k < m)
    (ik : Apart m i k) (jk : Apart m j k) : C.DualLane D i j ∨ C.DualLane D j i := by
  have ij := force.apart.1
  rcases C.common_middle force sk ik jk with h | h | h
  · rcases C.both_possible force.hj force.hi hk ij.symm ik.1 jk.1 h with a | b
    · exact .inr a.2.1
    exact .inl b.2.2
  · rcases C.both_possible force.hi force.hj hk ij jk.1 ik.1 h with a | b
    · exact .inl a.2.1
    exact .inr b.2.2
  rcases C.both_possible force.hi hk force.hj ik.1 jk.1.symm ij h with
    ⟨eq, a, b⟩ | ⟨eq, a, b⟩
  · exact .inl ⟨C.lane_join hk force.hi force.hj ik jk sk eq a.1 b.1,
      C.lane_join hk force.hi force.hj ik jk (C.rev_split sk) eq a.2 b.2⟩
  exact .inr ⟨C.lane_join hk force.hj force.hi jk ik sk eq a.1 b.1,
    C.lane_join hk force.hj force.hi jk ik (C.rev_split sk) eq a.2 b.2⟩

end GPInterval.Copies.Cycle
