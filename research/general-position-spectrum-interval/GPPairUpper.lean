import GPPairDefs

/-!
# Restricting a general position set across a separating pair

All walks ending in W start in W or on A. A walk from A must pass
through p, so prefixing a shortest walk from p with the forward path
to p preserves shortestness. A walk from W to q can be cut at its
first visit to q. Neither argument depends on the orientation on B ∪ {q}.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U F D : Arcs V} {A B W S : Finset V}
    {p q : V} {r : V → ℕ}

theorem lift_walk {E : Arcs V} {x y : V} {n : ℕ}
    (incl : ∀ a b, E a b → D a b) (w : Walk E n x y) : Walk D n x y := by
  induction n generalizing x with
  | zero => exact w
  | succ n ih =>
    obtain ⟨z, e, t⟩ := w
    exact ⟨z, incl _ _ e, ih t⟩

section
variable (cut : Cut U A B W p q r) (st : State U F A B W p q r D)
include cut st

/-- The forward path realizes every nonnegative difference of ranks. -/
theorem walk_A {a b : V} (ha : a ∈ A) (hb : b ∈ A) (le : r a ≤ r b) :
    Walk D (r b - r a) a b := by
  induction h : r b - r a generalizing a with
  | zero => exact cut.path.inj a ha b hb (by omega)
  | succ n ih =>
    have := cut.path.lt b hb
    obtain ⟨v, hv, e⟩ := cut.path.onto (r a + 1) (by omega)
    exact ⟨v, st.rank.next a ha v hv e.symm, ih hv (by omega) (by omega)⟩

/-- A directed walk within W, allowing the extra source p, lifts to D. -/
theorem walk_source {x y : V} {n : ℕ} (w : Walk (sideWithSource U F W p) n x y) :
    Walk D n x y := by
  refine lift_walk ?_ w
  rintro a b (⟨h, ha, hb⟩ | ⟨rfl, hb, h⟩)
  · exact (st.fixed a ha b hb).mpr h
  exact st.out _ cut.hp b (disjoint_left.mp cut.aw.symm hb) h

/-- A directed walk within W, allowing the extra sink q, lifts to D. -/
theorem walk_sink {x y : V} {n : ℕ} (w : Walk (sideWithSink U F W q) n x y) :
    Walk D n x y := by
  refine lift_walk ?_ w
  rintro a b (⟨h, ha, hb⟩ | ⟨ha, rfl, h⟩)
  · exact (st.fixed a ha b hb).mpr h
  exact st.sink a ha h

private theorem ends_in_W {x y : V} {n : ℕ} (hy : y ∈ W) (w : Walk D n x y) :
    x ∈ A ∨ x ∈ W ∧ Walk (restricted F W) n x y := by
  induction n generalizing x with
  | zero => exact .inr ⟨(show x = y from w).symm ▸ hy, w⟩
  | succ n ih =>
    obtain ⟨z, e, tail⟩ := w
    rcases ih tail with hz | ⟨hz, rest⟩
    · exact .inl (st.rank.step x z hz e).1
    have h := (st.o x z).1 e
    rcases cut.cover x with ha | hb | hw | rfl
    · exact .inl ha
    · exact (cut.sep x hb z hz h).elim
    · exact .inr ⟨hw, z, ⟨(st.fixed x hw z hz).mp e, hw, hz⟩, rest⟩
    exact ((st.o _ z).2.1 e (st.sink z hz ((cut.sym _ z).mp h))).elim

/-- Both endpoints in W force the entire walk to stay there. -/
theorem walk_W {x y : V} {n : ℕ} (hx : x ∈ W) (hy : y ∈ W) :
    Walk D n x y ↔ Walk (restricted F W) n x y := by
  constructor
  · intro w
    exact ((ends_in_W cut st hy w).resolve_left (disjoint_left.mp cut.aw.symm hx)).2
  exact lift_walk fun a b h => (st.fixed a h.2.1 b h.2.2).mpr h.1

/-- Stop at the first visit to q, before any possible excursion into B. -/
theorem walk_q {x : V} {n : ℕ} (hx : x ∈ W) (w : Walk D n x q) :
    ∃ m ≤ n, Walk (sideWithSink U F W q) m x q := by
  induction n generalizing x with
  | zero => exact ⟨0, le_rfl, w⟩
  | succ n ih =>
    obtain ⟨z, e, tail⟩ := w
    have h := (st.o x z).1 e
    rcases cut.cover z with ha | hb | hw | rfl
    · exact (disjoint_left.mp cut.aw (st.rank.step x z ha e).1 hx).elim
    · exact (cut.sep z hb x hx ((cut.sym x z).mp h)).elim
    · obtain ⟨m, hm, rest⟩ := ih hw tail
      exact ⟨m+1, by omega, z, .inl ⟨(st.fixed x hx z hw).mp e, hx, hw⟩, rest⟩
    exact ⟨1, by omega, _, .inr ⟨hx, rfl, h⟩, rfl⟩

/-- A walk from A to W pays for at least the distance along A to p
before taking its first step into W. -/
theorem walk_into_W {a x : V} {n : ℕ} (ha : a ∈ A) (hx : x ∈ W) (w : Walk D n a x) :
    ∃ m, r p - r a + m ≤ n ∧ Walk (sideWithSource U F W p) m p x := by
  induction n generalizing a with
  | zero => exact (disjoint_left.mp cut.aw ha ((show a = x from w).symm ▸ hx)).elim
  | succ n ih =>
    obtain ⟨z, e, tail⟩ := w
    rcases ends_in_W cut st hx tail with hz | ⟨hz, rest⟩
    · obtain ⟨m, hm, walk⟩ := ih hz tail
      have := (st.rank.step a z hz e).2
      exact ⟨m, by omega, walk⟩
    have edge := (st.o a z).1 e
    obtain rfl := cut.gate a ha z hz edge
    refine ⟨n+1, by omega, z, .inr ⟨rfl, hz, edge⟩, ?_⟩
    exact lift_walk (fun _ _ h => .inl h) rest

/-- Prefix a walk from p by the forward path along A. -/
theorem walk_from_A {a x : V} {m : ℕ} (ha : a ∈ A) (w : Walk (sideWithSource U F W p) m p x) :
    Walk D (r p - r a + m) a x := by
  have := cut.path.lt a ha
  have := cut.last
  exact Two.append (walk_A cut st ha cut.hp (by omega)) (walk_source cut st w)

variable [DecidableEq V] (g : General D S)
include g

private theorem count_A : (S ∩ A).card ≤ 2 := by
  have gen : General D (S ∩ A) := fun x hx y hy z hz =>
    g x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z (mem_inter.mp hz).1
  refine rank_count D (S ∩ A) r 1 gen ?_ ?_
  · intro x hx y hy z hz
    exact ranked_between D A r A.card st.rank (mem_inter.mp hx).2 (mem_inter.mp hy).2
      (mem_inter.mp hz).2
  intro j
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨hx, ex⟩ := mem_filter.mp hx
  obtain ⟨hy, ey⟩ := mem_filter.mp hy
  exact cut.path.inj x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 (ex.trans ey.symm)

private theorem general_W : General (restricted F W) (S ∩ W) := by
  rintro x hx y hy z hz xy yz xz ⟨m, n, l, t, short⟩
  obtain ⟨sx, wx⟩ := mem_inter.mp hx
  obtain ⟨sy, wy⟩ := mem_inter.mp hy
  obtain ⟨sz, wz⟩ := mem_inter.mp hz
  apply g x sx y sy z sz xy yz xz
  exact ⟨m, n, (walk_W cut st wx wy).mpr l, (walk_W cut st wy wz).mpr t,
    fun k hk w => short k hk ((walk_W cut st wx wz).mp w)⟩

private theorem general_sink (hq : q ∈ S) :
    General (sideWithSink U F W q) (insert q (S ∩ W)) := by
  have sub : insert q (S ∩ W) ⊆ S := insert_subset hq inter_subset_left
  rintro x hx y hy z hz xy yz xz ⟨m, n, l, t, short⟩
  have wx : x ∈ W := by
    cases m with
    | zero => exact (xy l).elim
    | succ m =>
      obtain ⟨_, e, _⟩ := l
      exact e.elim (fun h => h.2.1) (fun h => h.1)
  apply g x (sub hx) y (sub hy) z (sub hz) xy yz xz
  refine ⟨m, n, walk_sink cut st l, walk_sink cut st t, ?_⟩
  intro k hk w
  rcases mem_insert.mp hz with rfl | hz
  · obtain ⟨j, hj, v⟩ := walk_q cut st wx w
    exact short j (hj.trans_lt hk) v
  exact short k hk (lift_walk (fun _ _ h => .inl h)
    ((walk_W cut st wx (mem_inter.mp hz).2).mp w))

/-- Any selected vertex on A can stand in for the extra source p. -/
private theorem general_source (pos : 0 < (S ∩ A).card) :
    General (sideWithSource U F W p) (insert p (S ∩ W)) := by
  have target {x y : V} {n : ℕ} (hy : y ∈ insert p (S ∩ W)) (ne : x ≠ y)
      (w : Walk (sideWithSource U F W p) n x y) : y ∈ S ∧ y ∈ W := by
    cases n with
    | zero => exact (ne w).elim
    | succ n =>
      obtain ⟨_, _, e⟩ := Two.last_arc w
      have wy : y ∈ W := e.elim (fun h => h.2.2) (fun h => h.2.1)
      exact mem_inter.mp ((mem_insert.mp hy).resolve_left
        (fun h => disjoint_left.mp cut.aw cut.hp (h ▸ wy)))
  rintro x hx y hy z hz xy yz xz ⟨m, n, l, t, short⟩
  obtain ⟨sy, wy⟩ := target hy xy l
  obtain ⟨sz, wz⟩ := target hz yz t
  rcases mem_insert.mp hx with rfl | hx
  · obtain ⟨a, ha⟩ := card_pos.mp pos
    obtain ⟨sa, aa⟩ := mem_inter.mp ha
    have outside := disjoint_left.mp cut.aw aa
    apply g a sa y sy z sz (fun e => outside (e.symm ▸ wy)) yz (fun e => outside (e.symm ▸ wz))
    refine ⟨_, n, walk_from_A cut st aa l, walk_source cut st t, ?_⟩
    intro k hk w
    obtain ⟨j, hj, v⟩ := walk_into_W cut st aa wz w
    exact short j (by omega) v
  obtain ⟨sx, wx⟩ := mem_inter.mp hx
  apply g x sx y sy z sz xy yz xz
  refine ⟨m, n, walk_source cut st l, walk_source cut st t, ?_⟩
  intro k hk w
  exact short k hk (lift_walk (fun _ _ h => .inl h) ((walk_W cut st wx wz).mp w))

/-- Two selected vertices of A lie together on a shortest route to
every vertex of W reachable from p. Such a vertex cannot be selected. -/
private theorem avoid_reachable (two : 2 ≤ (S ∩ A).card) :
    ∀ x ∈ S ∩ W, ∀ n, ¬ Walk (sideWithSource U F W p) n p x := by
  classical
  intro x hx n w
  obtain ⟨sx, wx⟩ := mem_inter.mp hx
  have reach : ∃ m, Walk (sideWithSource U F W p) m p x := ⟨n, w⟩
  have bad (a : V) (ha : a ∈ S ∩ A) (b : V) (hb : b ∈ S ∩ A)
      (ne : a ≠ b) (le : r a ≤ r b) : False := by
    obtain ⟨sa, aa⟩ := mem_inter.mp ha
    obtain ⟨sb, ab⟩ := mem_inter.mp hb
    have ax : a ≠ x := fun e => disjoint_left.mp cut.aw aa (e.symm ▸ wx)
    have bx : b ≠ x := fun e => disjoint_left.mp cut.aw ab (e.symm ▸ wx)
    apply g a sa b sb x sx ne bx ax
    refine ⟨_, _, walk_A cut st aa ab le, walk_from_A cut st ab (Nat.find_spec reach), ?_⟩
    intro k hk v
    obtain ⟨j, hj, t⟩ := walk_into_W cut st aa wx v
    have := cut.last
    have := cut.path.lt b ab
    exact Nat.find_min reach (by omega) t
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp two
  exact (le_total (r a) (r b)).elim (bad a ha b hb ne) (bad b hb a ha ne.symm)

/-- The bounds and extension conditions used to count a maximum set
are valid for every orientation of the final block. -/
theorem parts :
    (S ∩ A).card ≤ 2 ∧ General (restricted F W) (S ∩ W) ∧
    (q ∈ S → General (sideWithSink U F W q) (insert q (S ∩ W))) ∧
    (0 < (S ∩ A).card → General (sideWithSource U F W p) (insert p (S ∩ W))) ∧
    (2 ≤ (S ∩ A).card → ∀ x ∈ S ∩ W, ∀ n, ¬ Walk (sideWithSource U F W p) n p x) :=
  ⟨count_A cut st g, general_W cut st g, general_sink cut st g,
    general_source cut st g, avoid_reachable cut st g⟩

end
end GPInterval.Rank.Pair
