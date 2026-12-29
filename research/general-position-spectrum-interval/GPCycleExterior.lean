import GPCycleGates

/-!
# Reachability on a segment of a cycle with copies

Suppose every interior position can reach an end and can be reached
from an end. If neither end could reach the other, every position
would communicate with just one end. Consecutive positions have a
directed connection in at least one direction, so this is impossible.
-/

namespace GPInterval.Copies.Cycle
open Finset Two
variable {V : Type*} {m : ℕ} {D : Arcs V}

/-- The connection between consecutive positions can be a longer
passage, for example a two-edge link between singleton positions. -/
private theorem chain_reaches {α : Type*} (R : α → α → Prop)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (u : ℕ → α) (n : ℕ)
    (first : R (u 0) (u 0))
    (link : ∀ i < n, R (u i) (u (i+1)) ∨ R (u (i+1)) (u i))
    (into : ∀ i ≤ n, R (u 0) (u i) ∨ R (u n) (u i))
    (out : ∀ i ≤ n, R (u i) (u 0) ∨ R (u i) (u n)) :
    R (u 0) (u n) ∨ R (u n) (u 0) := by
  by_contra no
  have same (i : ℕ) (hi : i ≤ n) : R (u 0) (u i) ∧ R (u i) (u 0) := by
    induction i with
    | zero => exact ⟨first, first⟩
    | succ i ih =>
      obtain ⟨toI, fromI⟩ := ih (by omega)
      rcases link i hi with step | step
      · have fwd := trans toI step
        exact ⟨fwd, (out _ hi).resolve_right fun edge => no (.inl (trans fwd edge))⟩
      have back := trans step fromI
      exact ⟨(into _ hi).resolve_right fun edge => no (.inr (trans edge back)), back⟩
  exact no (.inl (same n le_rfl).1)

private theorem turn_walk {a b : V} {n : ℕ} (w : Walk D n a b) :
    Walk (fun x y => D y x) n b a := by
  induction n generalizing a with
  | zero => exact (show a = b from w).symm
  | succ n ih =>
    obtain ⟨v, edge, rest⟩ := w
    exact append (ih rest) (show Walk (fun x y => D y x) 1 v a from ⟨a, edge, rfl⟩)

variable (C : Cycle V m) {i j : ℕ} {a b : V} {n : ℕ}

/-- Retain the arcs between positions in [i,j] with no wraparound. -/
def segment (D : Arcs V) (i j : ℕ) : Arcs V := fun x y =>
  D x y ∧ i ≤ C.pos x ∧ C.pos x ≤ j ∧ i ≤ C.pos y ∧ C.pos y ≤ j ∧
    (C.pos x + 1 = C.pos y ∨ C.pos y + 1 = C.pos x)

/-- A walk that has gone below the position of a singleton must pass
through that same vertex to return to or beyond its position. -/
private theorem return_single
    (step : ∀ u v, D u v → C.pos u + 1 = C.pos v ∨ C.pos v + 1 = C.pos u)
    {x : V} (one : C.Single (C.pos a))
    (xa : C.pos x ≤ C.pos a) (ab : C.pos a ≤ C.pos b) (w : Walk D n x b) :
    ∃ k ≤ n, Walk D k a b := by
  induction n generalizing x with
  | zero =>
    have eq : x = b := w
    have pos : C.pos b = C.pos a := by subst x; omega
    exact ⟨0, le_rfl, (one a rfl).trans (one b pos).symm⟩
  | succ n ih =>
    rcases xa.eq_or_lt with eq | lt
    · have same := (one a rfl).trans (one x eq).symm
      exact ⟨n+1, le_rfl, same.symm ▸ w⟩
    obtain ⟨y, xy, tail⟩ := w
    have := step x y xy
    obtain ⟨k, bound, path⟩ := ih (by omega : C.pos y ≤ C.pos a) tail
    exact ⟨k, by omega, path⟩

/-- Remove detours from a walk to the highest position. From each
singleton the next forward link has one step or two. -/
private theorem compress_walk
    (step : ∀ u v, D u v → C.pos u + 1 = C.pos v ∨ C.pos v + 1 = C.pos u)
    (top : ∀ u v, D u v → C.pos v ≤ C.pos b)
    (one : C.Single (C.pos a)) (ab : C.pos a ≤ C.pos b) (w : Walk D n a b) :
    Walk D (C.pos b - C.pos a) a b := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rcases ab.eq_or_lt with eq | lt
    · rw [eq, Nat.sub_self]
      exact (one a rfl).trans (one b eq.symm).symm
    cases n with
    | zero => exact (lt.ne (congrArg C.pos (show a = b from w))).elim
    | succ n =>
      obtain ⟨x, ax, tail⟩ := w
      rcases step a x ax with advance | back
      · by_cases sx : C.Single (C.pos x)
        · have rest := ih n (by omega) sx (by omega) tail
          rw [show C.pos b - C.pos a = C.pos b - C.pos x + 1 by omega]
          exact ⟨x, ax, rest⟩
        cases n with
        | zero =>
          obtain rfl : x = b := tail
          rw [show C.pos x - C.pos a = 1 by omega]
          exact ⟨x, ax, rfl⟩
        | succ n =>
          obtain ⟨y, xy, fin⟩ := tail
          rcases step x y xy with up | down
          · have sy := (C.sparse _ (C.lt x) _ (C.lt y) (.inl up)).resolve_left sx
            have upper := top x y xy
            have rest := ih n (by omega) sy upper fin
            rw [show C.pos b - C.pos a = C.pos b - C.pos y + 2 by omega]
            exact ⟨x, ax, y, xy, rest⟩
          have same := (one y (by omega)).trans (one a rfl).symm
          exact ih n (by omega) one ab (same ▸ fin)
      obtain ⟨k, bound, path⟩ := C.return_single step one (by omega : C.pos x ≤ C.pos a) ab tail
      exact ih k (by omega) one ab path

/-- Stop a walk the first time it reaches an endpoint of the segment.
While its current vertex lies strictly inside, the next step must remain
in the segment, even when an endpoint is at the cyclic wrap. -/
private theorem leave_segment (edges : ∀ a b, D a b → C.graph a b)
    (jm : j < m) (si : C.Single i) (sj : C.Single j)
    (lo : i ≤ C.pos a) (hi : C.pos a ≤ j)
    (out : C.pos b ≤ i ∨ j ≤ C.pos b) (w : Walk D n a b) :
    (∃ l, Walk (C.segment D i j) l a (C.rep i)) ∨
      (∃ l, Walk (C.segment D i j) l a (C.rep j)) := by
  induction n generalizing a with
  | zero =>
    have eq : a = b := w
    subst b
    rcases out with left | right
    · exact .inl ⟨0, si a (by omega)⟩
    exact .inr ⟨0, sj a (by omega)⟩
  | succ n ih =>
    rcases lo.eq_or_lt with left | lt
    · exact .inl ⟨0, si a left.symm⟩
    rcases hi.eq_or_lt with right | rt
    · exact .inr ⟨0, sj a right⟩
    obtain ⟨x, ax, tail⟩ := w
    have raw := edges a x ax
    unfold graph Next at raw
    have step : C.pos a + 1 = C.pos x ∨ C.pos x + 1 = C.pos a := by omega
    have lx : i ≤ C.pos x := by omega
    have xj : C.pos x ≤ j := by omega
    have arc : C.segment D i j a x := ⟨ax, lo, hi, lx, xj, step⟩
    rcases ih lx xj tail with ⟨l, p⟩ | ⟨l, p⟩
    · exact .inl ⟨l+1, x, arc, p⟩
    exact .inr ⟨l+1, x, arc, p⟩

/-- A walk entering the segment can be truncated in the reverse
orientation, retaining the part after its last visit to an endpoint. -/
private theorem enter_segment (edges : ∀ a b, D a b → C.graph a b)
    (jm : j < m) (si : C.Single i) (sj : C.Single j)
    (lo : i ≤ C.pos a) (hi : C.pos a ≤ j)
    (out : C.pos b ≤ i ∨ j ≤ C.pos b) (w : Walk D n b a) :
    (∃ l, Walk (C.segment D i j) l (C.rep i) a) ∨
      (∃ l, Walk (C.segment D i j) l (C.rep j) a) := by
  have rev : C.segment (fun x y => D y x) i j = fun x y => C.segment D i j y x := by
    funext x y
    apply propext
    simp only [segment]
    tauto
  have h := C.leave_segment (D := fun x y => D y x)
    (fun x y e => (C.sym _ _).mp (edges y x e)) jm si sj lo hi out (turn_walk w)
  rw [rev] at h
  rcases h with ⟨l, p⟩ | ⟨l, p⟩
  · exact .inl ⟨l, turn_walk p⟩
  exact .inr ⟨l, turn_walk p⟩

/-- If each interior vertex can both reach the exterior and be reached
from it, a directed route traverses the entire segment in one direction.
The route stays within the segment and takes exactly one step per gap. -/
theorem segment_direction (o : Orients C.graph D)
    (ij : i < j) (jm : j < m) (si : C.Single i) (sj : C.Single j)
    (enter : ∀ u, i < C.pos u → C.pos u < j →
      ∃ x, (C.pos x ≤ i ∨ j ≤ C.pos x) ∧ ∃ n, Walk D n x u)
    (exit : ∀ u, i < C.pos u → C.pos u < j →
      ∃ x, (C.pos x ≤ i ∨ j ≤ C.pos x) ∧ ∃ n, Walk D n u x) :
    Walk (C.segment D i j) (j-i) (C.rep i) (C.rep j) ∨
    Walk (C.segment D i j) (j-i) (C.rep j) (C.rep i) := by
  let u := fun k => C.rep (i+k)
  let R := fun x y => ∃ n, Walk (C.segment D i j) n x y
  have left : u 0 = C.rep i := rfl
  have right : u (j-i) = C.rep j := by unfold u; rw [Nat.add_sub_of_le ij.le]
  have pos (k) (hk : k ≤ j-i) : C.pos (u k) = i+k := C.at_rep _ (by omega)
  have edges (x y) := (o x y).1
  have link (k : ℕ) (hk : k < j-i) : R (u k) (u (k+1)) ∨ R (u (k+1)) (u k) := by
    have := pos k hk.le
    have := pos (k+1) hk
    have step : C.pos (u k) + 1 = C.pos (u (k+1)) := by omega
    rcases (o (u k) (u (k+1))).2.2 (.inl (.inl step)) with arc | arc
    · exact .inl ⟨1, _, ⟨arc, by omega, by omega, by omega, by omega, .inl step⟩, rfl⟩
    exact .inr ⟨1, _, ⟨arc, by omega, by omega, by omega, by omega, .inr step⟩, rfl⟩
  have into (k) (hk : k ≤ j-i) : R (u 0) (u k) ∨ R (u (j-i)) (u k) := by
    by_cases start : k = 0
    · exact .inl ⟨0, by rw [start]; rfl⟩
    rcases hk.eq_or_lt with eq | lt
    · exact .inr ⟨0, by rw [eq]; rfl⟩
    have := pos k hk
    obtain ⟨x, out, n, w⟩ := enter (u k) (by omega) (by omega)
    rw [left, right]
    exact C.enter_segment edges jm si sj (by omega) (by omega) out w
  have out (k) (hk : k ≤ j-i) : R (u k) (u 0) ∨ R (u k) (u (j-i)) := by
    by_cases start : k = 0
    · exact .inl ⟨0, by rw [start]; rfl⟩
    rcases hk.eq_or_lt with eq | lt
    · exact .inr ⟨0, by rw [eq]; rfl⟩
    have := pos k hk
    obtain ⟨x, outside, n, w⟩ := exit (u k) (by omega) (by omega)
    rw [left, right]
    exact C.leave_segment edges jm si sj (by omega) (by omega) outside w
  have trans : ∀ {a b c}, R a b → R b c → R a c := by
    rintro a b c ⟨l, w⟩ ⟨k, p⟩
    exact ⟨l+k, append w p⟩
  have reach := chain_reaches R trans u (j-i) ⟨0, rfl⟩ link into out
  rw [left, right] at reach
  have pi := C.at_rep i (ij.trans jm)
  have pj := C.at_rep j jm
  have one : C.Single (C.pos (C.rep i)) := pi.symm ▸ si
  have le : C.pos (C.rep i) ≤ C.pos (C.rep j) := by omega
  rcases reach with ⟨n, w⟩ | ⟨n, w⟩
  · have path := C.compress_walk (D := C.segment D i j)
      (fun _ _ h => h.2.2.2.2.2) (fun _ _ h => h.2.2.2.2.1.trans_eq pj.symm) one le w
    rw [pi, pj] at path
    exact .inl path
  have path := C.compress_walk (D := fun a b => C.segment D i j b a)
    (fun _ _ h => h.2.2.2.2.2.symm) (fun _ _ h => h.2.2.1.trans_eq pj.symm) one le (turn_walk w)
  rw [pi, pj] at path
  exact .inr (turn_walk path)

end GPInterval.Copies.Cycle

/-!
# Exterior routes between two split positions

Rotate the cycle to start at the second split position. The first
and last interior positions on the return arc are singletons. A
directed crossing of the segment between them has exactly one
step for each change of position, so its arcs all point the same way.
-/

namespace GPInterval.Copies.Cycle
open Two
variable {V : Type*} {m i j k n : ℕ} {D : Arcs V} {x y : V}

private theorem shift_next (hk : k < m) (hi : i < m) (hj : j < m) :
    Next m (cw m k i) (cw m k j) ↔ Next m i j := by
  unfold Next cw
  split_ifs <;> omega

variable (C : Cycle V m)

/-- Label each position by its clockwise distance from `k`. -/
private theorem shift_origin (hk : k < m) :
    ∃ B : Cycle V m, (∀ v, B.pos v = cw m k (C.pos v)) ∧ B.cyclic = C.cyclic := by
  let back := fun t => if k + t < m then k + t else k + t - m
  have lt (t : ℕ) (ht : t < m) : back t < m := by unfold back; split <;> omega
  have label (v : V) (t : ℕ) (ht : t < m) :
      cw m k (C.pos v) = t ↔ C.pos v = back t := by
    have := C.lt v
    unfold cw back
    split_ifs <;> omega
  have undo (t : ℕ) (ht : t < m) : cw m k (back t) = t := by
    have eq := (label (C.rep (back t)) t ht).mpr (C.at_rep _ (lt _ ht))
    rwa [C.at_rep _ (lt _ ht)] at eq
  let B : Cycle V m := {
    hm := C.hm
    pos := fun v => cw m k (C.pos v)
    lt := fun v => by have := C.lt v; unfold cw; split <;> omega
    rep := fun t => C.rep (back t)
    at_rep := fun t ht => (label _ t ht).mpr (C.at_rep _ (lt _ ht))
    sparse := by
      intro a ha b hb edge
      have adj := (shift_next hk (lt a ha) (lt b hb)).mp (by rwa [undo a ha, undo b hb])
      exact (C.sparse _ (lt a ha) _ (lt b hb) adj).imp
        (fun h v eq => h v ((label v a ha).mp eq))
        (fun h v eq => h v ((label v b hb).mp eq)) }
  refine ⟨B, fun v => rfl, ?_⟩
  funext u v
  exact propext (shift_next hk (C.lt u) (C.lt v))

/-- Equality in the upper bound on position gain forces every step
to increase the position by one. -/
private theorem full_gain {E : Arcs V}
    (step : ∀ u v, E u v → D u v ∧ C.pos v ≤ C.pos u + 1) (w : Walk E n x y) :
    C.pos y ≤ C.pos x + n ∧ (C.pos x + n = C.pos y → Walk (C.fwd D) n x y) := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = y := w
    exact ⟨le_rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨z, xz, tail⟩ := w
    obtain ⟨edge, gain⟩ := step _ _ xz
    obtain ⟨bound, mono⟩ := ih tail
    refine ⟨by omega, fun eq => ?_⟩
    exact ⟨z, ⟨edge, .inl (by omega)⟩, mono (by omega)⟩

private theorem segment_pass (o : Orients C.graph D)
    (ij : i < j) (jm : j < m) (si : C.Single i) (sj : C.Single j)
    (enter : ∀ u, i < C.pos u → C.pos u < j →
      ∃ x, (C.pos x ≤ i ∨ j ≤ C.pos x) ∧ ∃ n, Walk D n x u)
    (exit : ∀ u, i < C.pos u → C.pos u < j →
      ∃ x, (C.pos x ≤ i ∨ j ≤ C.pos x) ∧ ∃ n, Walk D n u x) :
    Walk (C.fwd D) (j-i) (C.rep i) (C.rep j) ∨
    Walk (C.fwd (rev D)) (j-i) (C.rep i) (C.rep j) := by
  have eq : C.pos (C.rep i) + (j-i) = C.pos (C.rep j) := by
    rw [C.at_rep _ (ij.trans jm), C.at_rep _ jm, Nat.add_sub_of_le ij.le]
  rcases C.segment_direction o ij jm si sj enter exit with w | w
  · refine .inl ((C.full_gain (D := D) ?_ w).2 eq)
    rintro u v ⟨arc, _, _, _, _, step⟩
    exact ⟨arc, by omega⟩
  refine .inr ((C.full_gain (D := rev D) ?_ (rev_walk w)).2 eq)
  rintro u v ⟨arc, _, _, _, _, step⟩
  exact ⟨arc, by omega⟩

/-- If every vertex away from the closed neighbourhoods can reach
a split position and be reached from a split position, a directed
route crosses the exterior in one of the two directions. -/
theorem exterior_lane (force : C.Forced D i j) (_both : C.DualLane D i j)
    (three : 3 ≤ cw m j i)
    (enter : ∀ u, Apart m i (C.pos u) → Apart m j (C.pos u) →
       ∃ x, (C.pos x = i ∨ C.pos x = j) ∧ ∃ n, Walk D n x u)
    (exit : ∀ u, Apart m i (C.pos u) → Apart m j (C.pos u) →
       ∃ x, (C.pos x = i ∨ C.pos x = j) ∧ ∃ n, Walk D n u x) :
    C.Lane D j i ∨ C.Lane (rev D) j i := by
  have hi := force.hi
  have hj := force.hj
  let r := cw m j i
  have rm : r < m := by unfold r cw; split <;> omega
  have r3 : 3 ≤ r := three
  have zero : cw m j j = 0 := by simp [cw]
  obtain ⟨B, label, cyclic_eq⟩ := C.shift_origin hj
  have graph_eq : B.graph = C.graph := by
    funext u v
    change (B.cyclic u v ∨ B.cyclic v u) = (C.cyclic u v ∨ C.cyclic v u)
    rw [cyclic_eq]
  have bo : Orients B.graph D := by rw [graph_eq]; exact force.o
  have big (t : ℕ) (ht : t < m) (s : C.Split D t) : ¬ B.Single (cw m j t) := by
    intro one
    apply C.split_big force.o s
    intro v hv
    exact (one v (by rw [label, hv])).trans
      (one (C.rep t) (by rw [label, C.at_rep t ht])).symm
  have sj : B.Single 1 := by
    have h := big j hj force.sj
    rw [zero] at h
    exact (B.sparse 0 (by omega) 1 (by omega) (.inl rfl)).resolve_left h
  have si : B.Single (r-1) :=
    (B.sparse (r-1) (by omega) r rm (.inl (by omega))).resolve_right (big i hi force.si)
  have first : B.rep 1 = C.rep (post m j) := by
    apply Eq.symm
    apply sj
    rw [label, C.at_rep _ (by unfold post; split <;> omega)]
    unfold cw post
    split_ifs <;> omega
  have last : B.rep (r-1) = C.rep (prev m i) := by
    apply Eq.symm
    apply si
    rw [label, C.at_rep _ (by unfold prev; split <;> omega)]
    have ij := force.apart.1
    unfold r cw prev
    split_ifs <;> omega
  have inner (u : V) (lo : 1 < B.pos u) (up : B.pos u < r-1) :
      Apart m i (C.pos u) ∧ Apart m j (C.pos u) := by
    have hu := C.lt u
    rw [label] at lo up
    constructor
    · unfold Apart
      rw [← shift_next hj hi hu, ← shift_next hj hu hi]
      refine ⟨fun e => ?_, ?_⟩
      · rw [← e] at up
        omega
      unfold Next
      omega
    unfold Apart
    rw [← shift_next hj hj hu, ← shift_next hj hu hj, zero]
    refine ⟨fun e => ?_, ?_⟩
    · rw [← e, zero] at lo
      omega
    unfold Next
    omega
  have outer (v : V) (h : C.pos v = i ∨ C.pos v = j) :
      B.pos v ≤ 1 ∨ r-1 ≤ B.pos v := by
    rw [label]
    rcases h with e | e <;> rw [e] <;> omega
  have pass := B.segment_pass bo (by omega : 1 < r-1) (by omega) sj si
    (fun u lo up => by
      obtain ⟨a, b⟩ := inner u lo up
      obtain ⟨x, hx, w⟩ := enter u a b
      exact ⟨x, outer x hx, w⟩)
    (fun u lo up => by
      obtain ⟨a, b⟩ := inner u lo up
      obtain ⟨x, hx, w⟩ := exit u a b
      exact ⟨x, outer x hx, w⟩)
  have same (F : Arcs V) : B.fwd F = C.fwd F := by unfold fwd; rw [cyclic_eq]
  rw [first, last, same, same, show r-1-1 = r-2 by omega] at pass
  exact pass

end GPInterval.Copies.Cycle
