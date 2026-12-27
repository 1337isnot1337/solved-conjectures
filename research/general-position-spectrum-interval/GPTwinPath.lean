import GPTwinDefs

/-!
# Hamilton orders with a separated block between two attachment vertices

The ranks of p and q delimit the block. Admissible edges join the
two outside parts, including their attachment vertices. We minimize the
sum of the strict exterior lengths over all such paths and crossings.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {X : Finset V} {p q a b : V} {t : ℕ}

/-- Between p and q the block may have arbitrary internal edges.
Its only possible external neighbours are p and q. -/
structure Boundary (U : Arcs V) (X : Finset V) (p q : V) : Prop where
  adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q
  px : p ∉ X
  qx : q ∉ X
  pq : p ≠ q

omit [Fintype V] [DecidableEq V] in
theorem Boundary.rev (h : Boundary U X p q) : Boundary U X q p :=
  ⟨fun x hx y edge => (h.adj x hx y edge).imp_right Or.symm, h.qx, h.px, h.pq.symm⟩

omit [Fintype V] [DecidableEq V] in
theorem Boundary.of_ear (h : Ear U X p q) : Boundary U X p q :=
  ⟨fun x hx y edge => ((h.adj x hx y).mp edge).imp_left And.left, h.px, h.qx, h.pq⟩

theorem Boundary.cut (sym : ∀ u v, U u v ↔ U v u) (ear : Boundary U X p q)
    (ne : X.Nonempty) (out : 3 ≤ (univ \ X).card) :
    DisconnectedOn U ((univ.erase p).erase q) := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨z, hz, zp, zq⟩ : ∃ z, z ∉ X ∧ z ≠ p ∧ z ≠ q := by
    by_contra! h
    have sub : univ \ X ⊆ ({p,q} : Finset V) := by
      intro z hz
      by_cases zp : z = p
      · simp [zp]
      exact mem_insert_of_mem (mem_singleton.mpr (h z (mem_sdiff.mp hz).2 zp))
    have := (card_le_card sub).trans_eq (card_pair ear.pq)
    omega
  have xp : x ≠ p := fun eq => ear.px (eq ▸ hx)
  have xq : x ≠ q := fun eq => ear.qx (eq ▸ hx)
  refine ⟨↑X, x, by simp [xp, xq], z, by simp [zp, zq], hx, hz, ?_⟩
  have stay (a b : V) (ha : a ∈ X) (hb : b ∈ (univ.erase p).erase q) (e : U a b) :
      b ∈ X := by
    simp only [mem_erase] at hb
    exact (ear.adj _ ha _ e).elim id (fun h => (h.elim hb.2.1 hb.1).elim)
  exact fun a ha b hb e => ⟨fun h => stay _ _ h hb e, fun h => stay _ _ h ha ((sym a b).mp e)⟩

theorem Boundary.not_first (m : MissingDegree U t) (ear : Boundary U X p q) (ne : X.Nonempty)
    (high : t ≤ cap U (univ \ X)) (ord : PathOrder U univ r) : r p ≠ 0 := by
  have := high.trans (capacity_le_card U _)
  have := m.low
  intro zero
  exact m.miss ((endpoint_cut_spectrum U m.sym m.loopless ord q p zero
    (Boundary.cut m.sym ear ne (by omega)) t).mpr ⟨by omega, m.high.le⟩)

structure GapPath (U : Arcs V) (t : ℕ) (r : V → ℕ) (X : Finset V) (p q : V) : Prop where
  ord : PathOrder U univ r
  ear : Boundary U X p q
  pq : r p + 1 < r q
  inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q
  sides : 2 ≤ X.card → 1 ≤ r p ∧ 1 ≤ reverseRank r q
  high : t ≤ cap U (univ \ X)

structure Admissible (U : Arcs V) (t : ℕ) (r : V → ℕ) (p q a b : V) : Prop where
  ax : r a ≤ r p
  xb : r q ≤ r b
  edge : U a b
  close : cap U (front r (r a)) + cap U (front (reverseRank r) (reverseRank r b)) + 2 ≤ t

def NoEarlier (U : Arcs V) (t m : ℕ) : Prop :=
  ∀ ⦃r : V → ℕ⦄ ⦃X : Finset V⦄ ⦃p q a b : V⦄, GapPath U t r X p q →
    Admissible U t r p q a b → m ≤ r a + reverseRank r b

theorem GapPath.lt (path : GapPath U t r X p q) (y : V) : r y < Fintype.card V := by
  simpa using path.ord.lt y (mem_univ _)

theorem GapPath.back (path : GapPath U t r X p q) : reverseRank (reverseRank r) = r := by
  funext y
  have := path.lt y
  unfold reverseRank
  omega

theorem GapPath.rev (path : GapPath U t r X p q) (sym : ∀ u v, U u v ↔ U v u) :
    GapPath U t (reverseRank r) X q p := by
  have := path.lt q
  have := path.pq
  refine ⟨reverse_order sym path.ord, path.ear.rev, by unfold reverseRank; omega, ?_, ?_, path.high⟩
  · intro z
    have := path.lt z
    rw [path.inside]
    unfold reverseRank
    omega
  intro size
  rw [path.back]
  exact (path.sides size).symm

theorem Admissible.rev (e : Admissible U t r p q a b) (path : GapPath U t r X p q)
    (sym : ∀ u v, U u v ↔ U v u) : Admissible U t (reverseRank r) q p b a := by
  have := path.lt b
  have := e.ax
  have := e.xb
  refine ⟨by unfold reverseRank; omega, by unfold reverseRank; omega, (sym a b).mp e.edge, ?_⟩
  rw [path.back, Nat.add_comm (cap _ _) (cap _ _)]
  exact e.close

theorem GapPath.short (path : GapPath U t r X p q) (sym : ∀ u v, U u v ↔ U v u)
    (ax : r a ≤ r p) (xb : r q ≤ r b) (edge : U a b)
    (le : r a + reverseRank r b + 2 ≤ t) : Admissible U t r p q a b := by
  have left := (capacity_le_card U _).trans_eq (card_front path.ord (r a) (path.lt a).le)
  have rev := path.rev sym
  have right := (capacity_le_card U _).trans_eq
    (card_front rev.ord (reverseRank r b) (rev.lt b).le)
  exact ⟨ax, xb, edge, by omega⟩

theorem GapPath.step (path : GapPath U t r X p q) (a : V) :
    front r (r a + 1) = insert a (front r (r a)) := by
  ext u
  have same : u = a ↔ r u = r a := ⟨congrArg r, path.ord.inj _ (mem_univ _) _ (mem_univ _)⟩
  rw [mem_insert, mem_front, mem_front, same]
  omega

theorem GapPath.left (path : GapPath U t r X p q) (m : MissingDegree U t)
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

theorem GapPath.right (path : GapPath U t r X p q) (m : MissingDegree U t)
    {i : ℕ} (cl : Clique U (front (reverseRank r) i)) : i + 3 ≤ t :=
  (path.rev m.sym).left m cl

omit [Fintype V] in
private theorem cap_union (U : Arcs V) (L W : Finset V) :
    cap U (L ∪ W) ≤ cap U L + cap U W := by
  classical
  refine Finset.sup_le fun S hs => ?_
  obtain ⟨sub, D, o, tr⟩ := mem_filter.mp hs
  exact (trans_bound o (mem_powerset.mp sub) tr).trans (capacity_sum o _ _)

/-- The two outside parts jointly have enough capacity for the target. -/
theorem GapPath.cap (path : GapPath U t r X p q) :
    t ≤ cap U (front r (r p+1)) + cap U (front (reverseRank r) (reverseRank r q+1)) := by
  have split : univ \ X = front r (r p+1) ∪ front (reverseRank r) (reverseRank r q+1) := by
    ext z
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_front, path.inside, reverseRank]
    have := path.lt q
    have := path.lt z
    omega
  refine path.high.trans ?_
  rw [split]
  exact cap_union U _ _

/-- The open interval between the attachments has exactly the block size. -/
theorem GapPath.card (path : GapPath U t r X p q) : X.card + r p + 1 = r q := by
  have := path.pq
  have eq : X = front r (r q) \ front r (r p+1) := by
    ext z
    rw [mem_sdiff, mem_front, mem_front, path.inside]
    omega
  have incl : front r (r p+1) ⊆ front r (r q) :=
    fun _ hz => mem_front.mpr ((mem_front.mp hz).trans path.pq)
  rw [eq, card_sdiff_of_subset incl, card_front path.ord _ (path.lt q).le,
    card_front path.ord _ (path.lt p)]
  omega

theorem GapPath.size (path : GapPath U t r X p q) :
    t + r q ≤ Fintype.card V + r p + 1 := by
  have bound := path.high.trans (capacity_le_card U _)
  rw [card_sdiff_of_subset (subset_univ X), card_univ] at bound
  have := path.card
  have := card_le_univ X
  omega

end GPInterval.Rank.Pair.Gap
