import GPCycleSelection

/-! # Clockwise distances and directed passages between split positions -/

namespace GPInterval.Copies
open Two
variable {V : Type*} {m i j : ℕ}

/-- The nonnegative clockwise distance, zero at equal positions. -/
def cw (m i j : ℕ) : ℕ := if i ≤ j then j-i else j+m-i

/-- Reverse all directed edges. -/
def rev (D : Arcs V) : Arcs V := fun a b => D b a

/-- A sign mismatch at a split endpoint costs two extra steps. -/
def cost (p : Bool) : ℕ := if p then 0 else 2

namespace Cycle
variable (C : Cycle V m) {D : Arcs V}

/-- Edges which point clockwise. -/
def fwd (D : Arcs V) : Arcs V := fun x y => D x y ∧ C.cyclic x y

/-- A clockwise passage between the first and last interior singleton positions. -/
def Lane (D : Arcs V) (i j : ℕ) : Prop :=
  Walk (C.fwd D) (cw m i j - 2) (C.rep (post m i)) (C.rep (prev m j))

def DualLane (D : Arcs V) (i j : ℕ) : Prop := C.Lane D i j ∧ C.Lane (rev D) i j

/-- Two split positions whose transit classes are forced onto geodesics with every
vertex away from their closed neighbourhoods. -/
structure Forced (D : Arcs V) (i j : ℕ) : Prop where
  hm : 6 ≤ m
  o : Orients C.graph D
  hi : i < m
  hj : j < m
  apart : Apart m i j
  si : C.Split D i
  sj : C.Split D j
  col : ∀ {x y z : V} {p q : Bool}, C.pos x = i → C.pos y = j →
    C.Transit D x p → C.Transit D y q →
    Apart m i (C.pos z) → Apart m j (C.pos z) → Col D x y z

end Cycle
end GPInterval.Copies

/-! # Reversal, neighbouring singletons and clockwise subwalks -/

namespace GPInterval.Copies
open Two
variable {V : Type*} {m i j n a : ℕ} {D : Arcs V} {x y z : V} {p : Bool}

theorem rev_walk (w : Walk D n x y) : Walk (rev D) n y x := by
  induction n generalizing x with
  | zero => exact (show x = y from w).symm
  | succ n ih =>
    obtain ⟨v,h,t⟩ := w
    exact append (ih t) (show Walk (rev D) 1 v x from ⟨x,h,rfl⟩)

private theorem rev_between (h : Between D x y z) : Between (rev D) z y x := by
  obtain ⟨i,j,u,v,g⟩ := h
  exact ⟨j,i,rev_walk v,rev_walk u,fun k hk p => g k (by omega) (rev_walk p)⟩

private theorem rev_col (h : Col D x y z) : Col (rev D) x y z := by
  rcases h with h|h|h|h|h|h
  all_goals have := rev_between h; unfold Col; tauto

theorem cw_total (hi : i < m) (hj : j < m) (ne : i ≠ j) : cw m i j + cw m j i = m := by
  unfold cw
  split_ifs <;> omega

theorem cw_apart (hi : i < m) (hj : j < m) (apart : Apart m i j) :
    2 ≤ cw m i j ∧ 2 ≤ cw m j i := by
  unfold Apart Next at apart
  unfold cw
  split_ifs <;> omega

namespace Cycle
variable (C : Cycle V m)

theorem rev_transit (tx : C.Transit D x p) : C.Transit (rev D) x (!p) := by
  cases p <;> simp [Transit, rev] at tx ⊢ <;> exact tx.symm

theorem rev_split (si : C.Split D i) : C.Split (rev D) i := by
  intro s
  obtain ⟨u,hu,tu⟩ := si (!s)
  exact ⟨u, hu, by simpa using C.rev_transit tu⟩

theorem rev_orients (o : Orients C.graph D) : Orients C.graph (rev D) := by
  intro u v
  exact ⟨fun h => (C.sym v u).mp ((o v u).1 h), (o v u).2.1, fun h => ((o u v).2.2 h).symm⟩

theorem rev_forced (force : C.Forced D i j) : C.Forced (rev D) i j := by
  refine ⟨force.hm,C.rev_orients force.o,force.hi,force.hj,force.apart,
    C.rev_split force.si,C.rev_split force.sj,?_⟩
  intro x y z p q xi yj tx ty az bz
  exact rev_col (force.col xi yj (C.rev_transit tx) (C.rev_transit ty) az bz)

theorem swap_forced (force : C.Forced D i j) : C.Forced D j i := by
  refine ⟨force.hm,force.o,force.hj,force.hi,
    ⟨force.apart.1.symm,force.apart.2.2,force.apart.2.1⟩,force.sj,force.si,?_⟩
  intro x y z p q xi yj tx ty az bz
  have := force.col yj xi ty tx bz az
  unfold Col at *
  tauto

theorem split_big (o : Orients C.graph D) (si : C.Split D i) : ¬ C.Single i := by
  intro one
  obtain ⟨x,hx,tx⟩ := si true
  obtain ⟨y,hy,ty⟩ := si false
  rw [one x hx] at tx
  rw [one y hy] at ty
  exact C.sign_unique o tx ty

theorem transit_in (o : Orients C.graph D) (si : C.Split D i) (xi : C.pos x = i)
    (tx : C.Transit D x p) (yx : D y x) : y = C.rep (if p then prev m i else post m i) := by
  subst i
  have l := C.neighbors (C.split_big o si) ((C.sym _ _).mp ((o y x).1 yx))
  cases p <;> simp [Transit] at tx ⊢
  · exact l.resolve_left fun eq => (o _ _).2.1 tx.2 (eq ▸ yx)
  exact l.resolve_right fun eq => (o _ _).2.1 tx.2 (eq ▸ yx)

theorem transit_out (o : Orients C.graph D) (si : C.Split D i) (xi : C.pos x = i)
    (tx : C.Transit D x p) (xy : D x y) : y = C.rep (if p then post m i else prev m i) := by
  have := C.transit_in (C.rev_orients o) (C.rev_split si) xi (C.rev_transit tx) xy
  cases p <;> exact this

theorem fwd_step (w : Walk (C.fwd D) n x y) (short : n < m) : cw m (C.pos x) (C.pos y) = n := by
  induction n generalizing x with
  | zero =>
    rw [show x = y from w]
    simp [cw]
  | succ n ih =>
    obtain ⟨v,h,t⟩ := w
    have e := ih t (by omega)
    have step := h.2
    have := C.lt x
    have := C.lt y
    have := C.lt v
    unfold cyclic Next at step
    unfold cw at e ⊢
    split_ifs at e ⊢ <;> omega

theorem fwd_cut (w : Walk (C.fwd D) n x y) (le : a ≤ n) :
    ∃ z, Walk (C.fwd D) a x z ∧ Walk (C.fwd D) (n-a) z y := by
  induction a generalizing n x with
  | zero => exact ⟨x,rfl,by simpa using w⟩
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,h,t⟩ := w
      obtain ⟨z,f,g⟩ := ih t (by omega)
      exact ⟨z,⟨v,h,f⟩,by simpa using g⟩

theorem fwd_walk (w : Walk (C.fwd D) n x y) : Walk D n x y := by
  induction n generalizing x with
  | zero => exact w
  | succ n ih =>
    obtain ⟨v,h,t⟩ := w
    exact ⟨v,h.1,ih t⟩

theorem three_block (force : C.Forced D i j) (both : C.DualLane D i j) : cw m i j ≠ 3 := by
  intro eq
  unfold DualLane Lane at both
  rw [eq] at both
  obtain ⟨⟨x,h,hx⟩,⟨y,g,hy⟩⟩ := both
  have xe : x = C.rep (prev m j) := hx
  have ye : y = C.rep (prev m j) := hy
  subst x y
  exact (force.o _ _).2.1 h.1 g.1

end Cycle
end GPInterval.Copies

/-! # Reduction of the lower bound to the geometry of two split positions -/

namespace GPInterval.Copies.Cycle
open Two
variable {V : Type*} {m : ℕ} (C : Cycle V m) {D : Arcs V} {i j k : ℕ}

private theorem split_apart (o : Orients C.graph D) (hi : i < m) (hj : j < m)
    (ne : i ≠ j) (si : C.Split D i) (sj : C.Split D j) : Apart m i j := by
  have bi := C.split_big o si
  have bj := C.split_big o sj
  exact ⟨ne,fun h => bj ((C.sparse i hi j hj h).resolve_left bi),
    fun h => bi ((C.sparse j hj i hi h).resolve_left bj)⟩

/-- Three split positions require six or more positions. -/
private theorem three_splits (hi : i < m) (hj : j < m) (hk : k < m)
    (ij : Apart m i j) (ik : Apart m i k) (jk : Apart m j k) : 6 ≤ m := by
  unfold Apart Next at ij ik jk
  omega

/-- If the numerical lower bound failed, either two classes would be at distance
two on a cycle of length at least six, or a third class would have to split. -/
theorem below_goal [Fintype V] (hm : 5 ≤ m) (o : Orients C.graph D) (top : C.Top i j k)
    (low : score D < C.goal i j k) :
    C.Forced D i j ∧
      (¬ Far m i j ∨ (C.Split D k ∧ Apart m i k ∧ Apart m j k)) := by
  classical
  have a := top.a
  have strict : score D < min (C.size i) ((C.size i + C.size j + 2)/2) := by
    unfold goal at low
    split at low <;> omega
  obtain ⟨si,sj,lt,ei,ej,sum,ti,tj,last,h⟩ := C.saturated hm o top strict
  have ij := C.split_apart o top.hi top.hj top.ij si sj
  have bad : ¬ C.Special i j k := by
    intro sp
    rw [show C.goal i j k = (C.size i + C.size j)/2 by simp [goal,sp]] at low
    omega
  have geom : 6 ≤ m ∧ (¬ Far m i j ∨ (C.Split D k ∧ Apart m i k ∧ Apart m j k)) := by
    by_cases sk : C.Split D k
    · have ik := C.split_apart o top.hi top.hk top.ik si sk
      have jk := C.split_apart o top.hj top.hk top.jk sj sk
      exact ⟨three_splits top.hi top.hj top.hk ij ik jk,.inr ⟨sk,ik,jk⟩⟩
    have no : ¬ (m = 5 ∨ Far m i j) :=
      fun sep => bad ⟨lt,ei,ej,last sk,ij,sep⟩
    exact ⟨by by_contra h; exact no (.inl (by omega)),.inl fun f => no (.inr f)⟩
  refine ⟨⟨geom.1,o,top.hi,top.hj,ij,si,sj,?_⟩,geom.2⟩
  intro x' y' z p q xi yj tx' ty' b c
  obtain ⟨x,y,sx,sy,col⟩ := h p q z b c
  refine C.col_twin o ?_ ?_ ?_ (xi.trans sx.1.symm) (yj.trans sy.1.symm)
    ((ti p).2 x sx) ((tj q).2 y sy) tx' ty' col
  · rwa [sx.1,sy.1]
  · rwa [sx.1]
  rwa [sy.1]

end GPInterval.Copies.Cycle

/-! # Shortest walks between singleton positions

Retain a specified subdivision of a shortest walk. Each edge in both
parts points in one cyclic direction. Counting from the last singleton
then gives the exact length, including a possible empty part.
-/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m : ℕ} (C : Cycle V m) {D : Arcs V}
  {a b n : ℕ} {p q x y z : V} {s : Bool}

/-- After deleting a prefix, the new start is either the original
singleton or still has its predecessor on a shortest walk. -/
private def Start (D : Arcs V) (x z : V) (n : ℕ) : Prop :=
  (∀ k < n, ¬ Walk D k x z) ∧
  (C.Single (C.pos x) ∨ ∃ p, D p x ∧ ∀ k < n+1, ¬ Walk D k p z)

private theorem drop_first (h : C.Start D x z (n+1)) (xy : D x y) : C.Start D y z n :=
  ⟨fun k lt w => h.1 (k+1) (by omega) ⟨y, xy, w⟩, .inr ⟨x, xy, h.1⟩⟩

/-- Returning to the same position would visit two different copies.
Neither can be an endpoint. The neighbours immediately before and
after this return must coincide, contradicting shortestness. -/
private theorem distinct_positions (o : Orients C.graph D)
    (h : C.Start D x z (n+2)) (sz : C.Single (C.pos z))
    (xy : D x y) (yq : D y q) (rest : Walk D n q z) : C.pos x ≠ C.pos q := by
  intro eq
  have xq : x ≠ q := fun e => (o _ _).2.1 xy (e ▸ yq)
  have big : ¬ C.Single (C.pos x) :=
    fun single => xq ((single _ rfl).trans (single q eq.symm).symm)
  obtain ⟨p, px, least⟩ := h.2.resolve_left big
  cases n with
  | zero =>
    obtain rfl : q = z := rest
    exact big (eq ▸ sz)
  | succ n =>
    obtain ⟨v, qv, vz⟩ := rest
    have hp := C.neighbors big ((C.sym _ _).mp ((o _ _).1 px))
    have hy := C.neighbors big ((o _ _).1 xy)
    have hv := C.neighbors (show ¬ C.Single (C.pos q) from eq ▸ big) ((o _ _).1 qv)
    rw [← eq] at hv
    have py : p ≠ y := fun e => (o _ _).2.1 xy (e ▸ px)
    have vy : v ≠ y := fun e => (o _ _).2.1 yq (e ▸ qv)
    have pv : p = v := by
      rcases hy with e | e
      · exact (hp.resolve_left (fun f => py (f.trans e.symm))).trans
          (hv.resolve_left (fun f => vy (f.trans e.symm))).symm
      exact (hp.resolve_right (fun f => py (f.trans e.symm))).trans
        (hv.resolve_right (fun f => vy (f.trans e.symm))).symm
    exact least n (by omega) (pv ▸ vz)

/-- An arc in the indicated direction, with true for clockwise. -/
private def directed (D : Arcs V) (s : Bool) : Arcs V := fun x y =>
  D x y ∧ (C.cyclic x y ↔ s = true)

private theorem forget_direction (w : Walk (C.directed D s) n x y) : Walk D n x y := by
  induction n generalizing x with
  | zero => exact w
  | succ n ih =>
    obtain ⟨v, xv, w⟩ := w
    exact ⟨v, xv.1, ih w⟩

private theorem add_first (o : Orients C.graph D) (sz : C.Single (C.pos z))
    (h : C.Start D x z (n+2)) (xy : D x y)
    (w : Walk (C.directed D s) (n+1) y z) : C.directed D s x y := by
  obtain ⟨q, yq, rest⟩ := w
  have ne := C.distinct_positions o h sz xy yq.1 (C.forget_direction rest)
  refine ⟨xy, Iff.trans ?_ yq.2⟩
  have := C.lt x
  have := C.lt y
  have := C.lt q
  have first := (o _ _).1 xy
  have second := (o _ _).1 yq.1
  unfold graph Next at first second
  unfold cyclic Next
  omega

/-- Extend a consistently directed suffix back to the first singleton.
A zero-length suffix permits either direction. -/
private theorem extend_direction (o : Orients C.graph D) (sz : C.Single (C.pos z))
    (h : C.Start D x z (a+b)) (u : Walk D a x y)
    (last : C.Start D y z b → ∃ s, Walk (C.directed D s) b y z) :
    ∃ s, Walk (C.directed D s) a x y ∧ Walk (C.directed D s) b y z := by
  induction a generalizing x with
  | zero =>
    obtain rfl : x = y := u
    rw [zero_add] at h
    obtain ⟨s, w⟩ := last h
    exact ⟨s, rfl, w⟩
  | succ a ih =>
    obtain ⟨v, xv, vy⟩ := u
    rw [Nat.succ_add] at h
    obtain ⟨s, left, right⟩ := ih (C.drop_first h xv) vy
    have joined := Two.append left right
    cases eq : a+b with
    | zero =>
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      obtain rfl : v = y := left
      obtain rfl : v = z := right
      by_cases forward : C.cyclic x v
      · exact ⟨true, ⟨v, ⟨xv, iff_of_true forward rfl⟩, rfl⟩, rfl⟩
      exact ⟨false, ⟨v, ⟨xv, iff_of_false forward (by decide)⟩, rfl⟩, rfl⟩
    | succ n =>
      rw [eq] at joined h
      exact ⟨s, ⟨v, C.add_first o sz h xv joined, left⟩, right⟩

/-- A singleton target cannot be visited early. Each successive edge
therefore reduces the remaining cyclic distance by one. -/
private theorem measured (o : Orients C.graph D) (sz : C.Single (C.pos z))
    (least : ∀ k < n, ¬ Walk D k x z) (w : Walk (C.directed D s) n x z) :
    n = if s then cw m (C.pos x) (C.pos z) else cw m (C.pos z) (C.pos x) := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = z := w
    simp [cw]
  | succ n ih =>
    obtain ⟨y, xy, tail⟩ := w
    have remaining := ih (fun k lt t => least (k+1) (by omega) ⟨y, xy.1, t⟩) tail
    have ne : C.pos x ≠ C.pos z := fun h =>
      least 0 (by omega) ((sz x h).trans (sz z rfl).symm)
    have := C.lt x
    have := C.lt y
    have := C.lt z
    have edge : C.cyclic x y ∨ C.cyclic y x := (o _ _).1 xy.1
    have dir := xy.2
    cases s <;> simp [cw, cyclic, Next] at dir edge remaining ⊢ <;>
      split_ifs at remaining ⊢ <;> omega

private theorem as_forward (w : Walk (C.directed D true) n x z) :
    Walk (C.fwd D) n x z := by
  induction n generalizing x with
  | zero => exact w
  | succ n ih =>
    obtain ⟨y, xy, tail⟩ := w
    exact ⟨y, ⟨xy.1, xy.2.mpr rfl⟩, ih tail⟩

private theorem as_backward (o : Orients C.graph D) (w : Walk (C.directed D false) n x z) :
    Walk (C.fwd (rev D)) n z x := by
  induction n generalizing x with
  | zero => exact (show x = z from w).symm
  | succ n ih =>
    obtain ⟨y, xy, tail⟩ := w
    have yx : C.cyclic y x := ((o x y).1 xy.1).resolve_left
      (fun h => Bool.false_ne_true (xy.2.mp h))
    exact Two.append (ih tail) (show Walk (C.fwd (rev D)) 1 y x from ⟨x, ⟨xy.1, yx⟩, rfl⟩)

/-- Every shortest walk between singleton gates follows a single
cyclic direction. The two directed pieces retain the given midpoint. -/
theorem gate_geo (o : Orients C.graph D) (sx : C.Single (C.pos x)) (sz : C.Single (C.pos z))
    (g : Geo D x z (a+b)) (u : Walk D a x y) (v : Walk D b y z) :
    (a+b = cw m (C.pos x) (C.pos z) ∧ Walk (C.fwd D) a x y ∧ Walk (C.fwd D) b y z) ∨
    (a+b = cw m (C.pos z) (C.pos x) ∧ Walk (C.fwd (rev D)) b z y ∧ Walk (C.fwd (rev D)) a y x) := by
  have right (h : C.Start D y z b) : ∃ s, Walk (C.directed D s) b y z := by
    obtain ⟨s, w, _⟩ := C.extend_direction o sz (b := 0) h v (fun _ => ⟨true, rfl⟩)
    exact ⟨s, w⟩
  obtain ⟨s, left, tail⟩ := C.extend_direction o sz ⟨g.2, .inl sx⟩ u right
  have length := C.measured o sz g.2 (Two.append left tail)
  cases s with
  | false => exact .inr ⟨length, C.as_backward o tail, C.as_backward o left⟩
  | true => exact .inl ⟨length, C.as_forward left, C.as_forward tail⟩

end GPInterval.Copies.Cycle
