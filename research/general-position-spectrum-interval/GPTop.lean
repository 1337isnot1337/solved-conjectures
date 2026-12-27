import GPWeightedOrder

/-!
# Characterizing the penultimate general position score

On a nonempty graph, the score just below the maximum is attained exactly
when some vertex has two distinct neighbours. The induced three-vertex path
case is covered by Rank.penultimate. Otherwise the graph is a union of
cliques, and we put a directed triangle first in one of the cliques.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V}

/-- In the absence of an induced three-vertex path, distinct endpoints of
a walk are adjacent. A nondecreasing rank also propagates along the walk. -/
private theorem cluster_walk
    (cl : ∀ u v w, U u v → U v w → u ≠ w → U u w)
    (o : Orients U D) (q : V → ℕ) (mono : ∀ u v, D u v → q u ≤ q v)
    {n : ℕ} {x y : V} (p : Walk D n x y) : q x ≤ q y ∧ (x ≠ y → U x y) := by
  induction n generalizing x with
  | zero =>
    have e : x = y := p
    exact ⟨le_of_eq (congrArg q e), fun h => (h e).elim⟩
  | succ n ih =>
    obtain ⟨z, xz, zy⟩ := p
    obtain ⟨le, adj⟩ := ih zy
    refine ⟨(mono x z xz).trans le, ?_⟩
    have edge := (o x z).1 xz
    by_cases h : z = y
    · exact fun _ => h ▸ edge
    exact cl x z y edge (adj h)

/-- Three distinct vertices on a directed geodesic must all have the
same rank. An arc between different ranks would give a shortcut. -/
private theorem cluster_ties
    (cl : ∀ u v w, U u v → U v w → u ≠ w → U u w)
    (o : Orients U D) (q : V → ℕ) (mono : ∀ u v, D u v → q u ≤ q v)
    {x y z : V} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) (bet : Between D x y z) :
    q x = q y ∧ q y = q z := by
  obtain ⟨i, j, p, t, short⟩ := bet
  have left := (cluster_walk cl o q mono p).1
  have right := (cluster_walk cl o q mono t).1
  have adj := (cluster_walk cl o q mono (Two.append p t)).2 xz
  rcases (o x z).2.2 adj with d | d
  · have ni : i ≠ 0 := by rintro rfl; exact xy p
    have nj : j ≠ 0 := by rintro rfl; exact yz t
    exact (short 1 (by omega) ⟨z, d, rfl⟩).elim
  have := mono z x d
  omega

variable [Fintype V]

private theorem triangle_ranks (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ r : V → ℕ, Function.Injective r ∧ r a = 0 ∧ r b = 1 ∧ r c = 2 := by
  classical
  let e := Fintype.equivFin V
  let r (u : V) := if u = a then 0 else if u = b then 1 else if u = c then 2 else 3 + (e u).val
  refine ⟨r, ?_, by simp [r], by simp [r, ab.symm], by simp [r, ac.symm, bc.symm]⟩
  intro u v eq
  unfold r at eq
  split_ifs at eq <;> first | omega | exact e.injective (Fin.ext (by omega)) | grind

/-- A cyclic triangle prevents the whole vertex set from being in
general position. -/
private theorem cycle_bound (o : Orients U D) {a b c : V}
    (ab : D a b) (bc : D b c) (ca : D c a) : score D < Fintype.card V := by
  have ne {u v : V} (uv : D u v) : u ≠ v := by
    rintro rfl
    exact (o u u).2.1 uv uv
  have bet : Between D a b c := by
    refine ⟨1, 1, ⟨b, ab, rfl⟩, ⟨c, bc, rfl⟩, ?_⟩
    intro k hk p
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact (ne ca).symm p
    obtain ⟨v, av, vc⟩ := p
    exact (o c a).2.1 ca ((show v = c from vc) ▸ av)
  obtain ⟨S, g, size⟩ := score_max D
  have sub : S ⊂ univ := by
    refine ⟨subset_univ _, ?_⟩
    intro h
    exact g a (h (mem_univ _)) b (h (mem_univ _)) c (h (mem_univ _))
      (ne ab) (ne bc) (ne ca).symm bet
  simpa [size] using card_lt_card sub

/-- When every two-step path lies in a clique, ordering all vertices
transitively is possible. Orient the first three vertices cyclically to
lose exactly one from the maximum. -/
private theorem cluster_penultimate (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (cl : ∀ u v w, U u v → U v w → u ≠ w → U u w)
    {a b c : V} (ab : U a b) (bc : U b c) (ac : a ≠ c) :
    ∃ E, Orients U E ∧ score E = cap U univ - 1 := by
  classical
  have nab : a ≠ b := fun h => loopless a (h.symm ▸ ab)
  have nbc : b ≠ c := fun h => loopless b (h.symm ▸ bc)
  obtain ⟨r, inj, ra, rb, rc⟩ := triangle_ranks a b c nab ac nbc
  let F : Arcs V := fun u v => U u v ∧ r u < r v
  have orient : Orients U F := by
    intro u v
    refine ⟨And.left, fun h k => h.2.not_ge k.2.le, ?_⟩
    intro e
    rcases lt_trichotomy (r u) (r v) with lt | eq | gt
    · exact .inl ⟨e, lt⟩
    · exact (loopless u ((inj eq).symm ▸ e)).elim
    exact .inr ⟨(sym _ _).mp e, gt⟩
  have full : cap U univ = Fintype.card V := by
    obtain ⟨T, _, _, _, _, size⟩ := cap_attained U F orient univ
    refine le_antisymm (size ▸ card_le_univ T) ?_
    rw [← card_univ]
    apply cap_upper U F orient univ univ Subset.rfl
    intro x _ y _ z _ xy yz xz bet
    exact xy (inj (cluster_ties cl orient r (fun _ _ h => h.2.le) xy yz xz bet).1)
  let E := Flip.reverse F a c
  have o : Orients U E := Flip.orients orient sym ⟨cl a b c ab bc ac, by omega⟩
  have upper : score E < Fintype.card V :=
    cycle_bound o (a := a) (b := b) (c := c)
      (.inl ⟨⟨ab, by omega⟩, .inr nbc⟩) (.inl ⟨⟨bc, by omega⟩, .inl nab.symm⟩) (.inr ⟨rfl, rfl⟩)
  -- Collapse the triangle to one rank. All other ranks are singletons.
  let q (x : V) := r x - 2
  have mono (u v : V) (e : E u v) : q u ≤ q v := by
    rcases e with ⟨h, _⟩ | ⟨rfl, rfl⟩
    · exact Nat.sub_le_sub_right h.2.le 2
    unfold q
    omega
  have gen : General E (univ.erase b) := by
    intro x hx y hy z hz xy yz xz bet
    obtain ⟨e, f⟩ := cluster_ties cl o q mono xy yz xz bet
    have := inj.ne (mem_erase.mp hx).1
    have := inj.ne (mem_erase.mp hy).1
    have := inj.ne (mem_erase.mp hz).1
    have := inj.ne xy
    have := inj.ne yz
    have := inj.ne xz
    unfold q at e f
    omega
  have lower := score_bound E _ gen
  rw [card_erase_of_mem (mem_univ b), card_univ] at lower
  exact ⟨E, o, by omega⟩

/-- A matching together with any isolated vertices has only the full
score, since a two-step directed walk would need two distinct neighbours
at its middle vertex. -/
theorem matching_score (sym : ∀ u v, U u v ↔ U v u)
    (small : ¬ ∃ x y z : V, y ≠ z ∧ U x y ∧ U x z)
    (o : Orients U D) : score D = Fintype.card V := by
  have g : General D univ := by
    rintro x _ y _ z _ xy yz _ ⟨m, n, p, t, _⟩
    cases m with
    | zero => exact xy p
    | succ m =>
      obtain ⟨u, _, uy⟩ := Two.last_arc p
      cases n with
      | zero => exact yz t
      | succ n =>
        obtain ⟨v, yv, _⟩ := t
        have uv : u ≠ v := fun eq => (o u y).2.1 uy (eq.symm ▸ yv)
        exact small ⟨y, u, v, uv, (sym u y).mp ((o u y).1 uy), (o y v).1 yv⟩
  obtain ⟨S, _, size⟩ := score_max D
  exact le_antisymm (size ▸ card_le_univ S) (by simpa using score_bound D univ g)

/-- In a finite nonempty graph the penultimate score occurs if and only
if a vertex has two distinct neighbours. Nonemptiness avoids truncated
subtraction at zero. -/
theorem penultimate_iff [Nonempty V] (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) :
    (∃ D, Orients U D ∧ score D = cap U univ - 1) ↔
      ∃ x y z : V, y ≠ z ∧ U x y ∧ U x z := by
  constructor
  · rintro ⟨D, o, eq⟩
    by_contra small
    obtain ⟨S, _, _, _, _, size⟩ := cap_attained U D o univ
    have := card_le_univ S
    have := matching_score sym small o
    have := Fintype.card_pos (α := V)
    omega
  rintro ⟨x, y, z, yz, xy, xz⟩
  by_cases cl : ∀ u v w, U u v → U v w → u ≠ w → U u w
  · exact cluster_penultimate sym loopless cl ((sym x y).mp xy) xz yz
  push Not at cl
  obtain ⟨a, b, c, ab, bc, ac, no⟩ := cl
  exact penultimate U sym loopless ab bc ac no

end GPInterval.Rank
