import GPDegreePath

/-!
# Hamilton orders with a distinguished internal vertex of degree two

An admissible edge connects opposite sides and has sufficiently small
total capacity strictly outside its endpoints. The minimum in NoEarlier
ranges over all such orders, including their reversals.
-/

namespace GPInterval.Rank.Pair
open Finset
variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ} {p x q a b y : V} {t : ℕ}

structure MissingDegree (U : Arcs V) (t : ℕ) : Prop where
  sym : ∀ u v, U u v ↔ U v u
  loopless : ∀ u, ¬ U u u
  low : 5 ≤ t
  high : t < cap U univ
  miss : ¬ ∃ D, Orients U D ∧ score D = t

structure DegreePath (U : Arcs V) (r : V → ℕ) (p x q : V) : Prop where
  ord : PathOrder U univ r
  px : r p + 1 = r x
  xq : r x + 1 = r q
  adj : ∀ y, U x y ↔ y = p ∨ y = q

structure Admissible (U : Arcs V) (t : ℕ) (r : V → ℕ) (x a b : V) : Prop where
  ax : r a < r x
  xb : r x < r b
  edge : U a b
  close : cap U (front r (r a)) + cap U (front (reverseRank r) (reverseRank r b)) + 2 ≤ t

def NoEarlier (U : Arcs V) (t m : ℕ) : Prop :=
  ∀ ⦃r : V → ℕ⦄ ⦃p x q a b : V⦄, DegreePath U r p x q → Admissible U t r x a b →
    m ≤ r a + reverseRank r b

theorem DegreePath.lt (path : DegreePath U r p x q) (y : V) : r y < Fintype.card V := by
  simpa using path.ord.lt y (mem_univ _)

theorem DegreePath.rev (path : DegreePath U r p x q) (sym : ∀ u v, U u v ↔ U v u) :
    DegreePath U (reverseRank r) q x p := by
  have := path.lt q
  have := path.px
  have := path.xq
  exact ⟨reverse_order sym path.ord, by unfold reverseRank; omega,
    by unfold reverseRank; omega, fun y => (path.adj y).trans or_comm⟩

theorem DegreePath.back (path : DegreePath U r p x q) : reverseRank (reverseRank r) = r := by
  funext y
  have := path.lt y
  unfold reverseRank
  omega

theorem Admissible.rev (e : Admissible U t r x a b) (path : DegreePath U r p x q)
    (sym : ∀ u v, U u v ↔ U v u) : Admissible U t (reverseRank r) x b a := by
  have := path.lt b
  have := e.ax
  have := e.xb
  refine ⟨by unfold reverseRank; omega, by unfold reverseRank; omega, (sym a b).mp e.edge, ?_⟩
  rw [path.back, Nat.add_comm (cap _ _) (cap _ _)]
  exact e.close

theorem MissingDegree.size (m : MissingDegree U t) : t < Fintype.card V := by
  have := capacity_le_card U univ
  rw [card_univ] at this
  exact m.high.trans_le this

theorem DegreePath.short (path : DegreePath U r p x q) (sym : ∀ u v, U u v ↔ U v u)
    (ax : r a < r x) (xb : r x < r b) (edge : U a b)
    (le : r a + reverseRank r b + 2 ≤ t) : Admissible U t r x a b := by
  have left := (capacity_le_card U _).trans_eq (card_front path.ord (r a) (path.lt a).le)
  have rev := path.rev sym
  have right := (capacity_le_card U _).trans_eq
    (card_front rev.ord (reverseRank r b) (rev.lt b).le)
  exact ⟨ax, xb, edge, by omega⟩

variable [DecidableEq V]

theorem DegreePath.step (path : DegreePath U r p x q) (a : V) :
    front r (r a + 1) = insert a (front r (r a)) := by
  ext u
  have same : u = a ↔ r u = r a := ⟨congrArg r, path.ord.inj _ (mem_univ _) _ (mem_univ _)⟩
  rw [mem_insert, mem_front, mem_front, same]
  omega


theorem MissingDegree.left (m : MissingDegree U t) (path : DegreePath U r p x q)
    {i : ℕ} (cl : Clique U (front r i)) : i + 3 ≤ t := by
  by_contra small
  have := m.low
  have := m.size
  apply m.miss
  refine terminal_low m.sym m.loopless (reverse_order m.sym path.ord) (k := t-2)
    (by omega) ?_ t (by omega) (by omega)
  rw [path.back]
  exact fun a ha b hb => cl a (mem_front.mpr (by have := mem_front.mp ha; omega))
    b (mem_front.mpr (by have := mem_front.mp hb; omega))

theorem MissingDegree.right (m : MissingDegree U t) (path : DegreePath U r p x q)
    {i : ℕ} (cl : Clique U (front (reverseRank r) i)) : i + 3 ≤ t :=
  m.left (path.rev m.sym) cl

end GPInterval.Rank.Pair
