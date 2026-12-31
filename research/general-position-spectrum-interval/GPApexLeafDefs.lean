import GPHamilton
import GPMiddleReposition

/-! # A terminal clique on a spanning path after omitting one vertex -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cut argument only needs to exclude the target in orientations
where z is a selected sink. The initial clique condition is imposed
separately for every order on the remaining vertices. -/
structure ApexGap (U : Arcs V) (t : ℕ) (z : V) : Prop where
  ends : ∀ r, PathOrder U (univ \ {z}) r →
    Clique U (before (univ \ {z}) r (t-2)) ∧ ∀ x ∈ before (univ \ {z}) r (t-2), ¬ U z x
  avoid : ∀ D, Orients U D → (∀ v, ¬ D z v) →
    ∀ S, General D S → z ∈ S → S.card = t → score D ≠ t

/-- The vertices other than z split into an initial path P from p to e
and a clique X. The path extends one step to x in the clique. -/
structure LeafCtx (U : Arcs V) (t : ℕ) (z : V) (X P : Finset V)
    (r : V → ℕ) (e x p : V) : Prop where
  sym : ∀ u v, U u v ↔ U v u
  loopless : ∀ u, ¬ U u u
  miss : ApexGap U t z
  high : t ≤ Fintype.card V
  low : 3 ≤ t
  cover : P = univ \ insert z X
  out : z ∉ X
  cl : Clique U X
  anti : ∀ u ∈ X, ¬ U z u
  size : X.card + 2 = t
  ord : PathOrder U P r
  ext : PathOrder U (insert x P) r
  hp : p ∈ P
  he : e ∈ P
  hx : x ∈ X
  first : r p = 0
  last : r e + 1 = P.card
  next : r x = P.card
  edge : U e x
  hit : ∃ v ∈ P, U z v
  start : ¬ U z p

/-- If the cut bound is attained, all vertices off the path are
selected. In particular z, isolated on that side, is a selected sink. -/
theorem LeafCtx.cut_gap {U D : Arcs V} {X P H : Finset V}
    {z e x p : V} {t : ℕ} {r : V → ℕ}
    (ctx : LeafCtx U t z X P r e x p) (st : Bip.State U H D)
    (hz : z ∈ H) (sub : H ⊆ insert z X) (size : H.card + 2 = t) :
    score D ≠ t := by
  intro eq
  obtain ⟨S,gen,n⟩ := score_max D
  have parts := card_inter_add_card_sdiff S H
  have few := st.path_count gen
  have all : H ⊆ S := inter_eq_right.mp
    (eq_of_subset_of_card_le inter_subset_right (by omega))
  refine ctx.miss.avoid D st.o ?_ S gen (all hz) (n.trans eq) eq
  intro v zv
  have edge := (st.o _ _).1 zv
  rcases mem_insert.mp (sub (st.closed hz zv)) with rfl | vx
  · exact ctx.loopless _ edge
  exact ctx.anti v vx edge

end GPInterval.Rank.Pair.Top

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {D : Arcs V} {C : Finset V} {r : V → ℕ} {n : ℕ}

/-- Walking backwards from the end of a path with no incoming arcs
keeps every vertex on it and costs at least the net rise in rank. -/
theorem walk_bound (rank : Ranked D C r n)
    {a b : V} {k : ℕ} (hb : b ∈ C) (h : Walk D k a b) : a ∈ C ∧ r b ≤ r a + k := by
  induction k generalizing b with
  | zero =>
    rw [show a = b from h]
    exact ⟨hb, le_rfl⟩
  | succ k ih =>
    obtain ⟨v, av, vb⟩ := Two.last_arc h
    obtain ⟨hv, step⟩ := rank.step v b hb vb
    obtain ⟨ha, le⟩ := ih hv av
    exact ⟨ha, by omega⟩

/-- Positive rank differences are attained by following the path. -/
theorem walk_up (rank : Ranked D C r n)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) (ab : r a < r b) :
    Walk D (r b - r a) a b := by
  induction h : r b - r a generalizing b with
  | zero => omega
  | succ k ih =>
    by_cases eq : r a + 1 = r b
    · have : k = 0 := by omega
      subst k
      exact ⟨b, rank.next a ha b hb eq, rfl⟩
    have := rank.lt b hb
    obtain ⟨u, hu, pre⟩ := rank.onto (r b - 1) (by omega)
    exact Two.append (ih hu (by omega) (by omega))
      (show Walk D 1 u b from ⟨b, rank.next u hu b hb (by omega), rfl⟩)

end GPInterval.Rank.Pair.Top
