import GPCrossBase
import GPConnectedTerminal
import GPTransitiveJoins

/-!
# Terminal sets at the first admissible crossing

Use two opposite segments joined by the crossing edge. When their
combined length falls one short, include the next vertex of one
segment. Two disjoint missing edges rule out a clique after deleting
any single vertex.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U : Arcs V} {A B C D H : Finset V}
    {a b c d y : V}

/-- A crossing edge connects the two spanning paths. -/
private theorem joined_paths (sym : ∀ u v, U u v ↔ U v u)
    (l : HasPath U A) (r : HasPath U B) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b) :
    ∀ S ⊆ A ∪ B, S.Nonempty → S ≠ A ∪ B →
      ∃ u ∈ S, ∃ v ∈ A ∪ B, v ∉ S ∧ U u v := by
  rintro S sub ⟨u, hu⟩ ne
  by_contra none
  obtain ⟨v, hv, out⟩ := not_subset.mp (show ¬ A ∪ B ⊆ S from
    fun h => ne (Subset.antisymm sub h))
  have cut : DisconnectedOn U (A ∪ B) := by
    refine ⟨↑S, u, sub hu, v, hv, hu, out, ?_⟩
    intro x hx y hy edge
    exact ⟨fun h => by_contra fun e => none ⟨x, h, y, hy, e, edge⟩,
      fun h => by_contra fun e => none ⟨y, h, x, hx, e, (sym _ _).mp edge⟩⟩
  exact (split_paths l r cut).2.2 _ ha _ hb ab

private def Gaps (U : Arcs V) (H : Finset V) : Prop :=
  (∀ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ¬ U x y) ∧ (∀ x ∈ H, ¬ Clique U (H.erase x))

private theorem force_end {u : V} (cl : Clique U (H.erase u))
    (ha : a ∈ H) (hb : b ∈ H) (ne : a ≠ b) (gap : ¬ U a b) : u = a ∨ u = b := by
  apply or_iff_not_imp_left.mpr
  intro ua
  by_contra ub
  exact gap (cl a (mem_erase.mpr ⟨Ne.symm ua, ha⟩) b (mem_erase.mpr ⟨Ne.symm ub, hb⟩) ne)

/-- When both strict prefixes are nonempty, choose c,d in them.
The missing edges a,d and c,b are disjoint. -/
private theorem bridge_gaps (sym : ∀ u v, U u v ↔ U v u)
    (ha : a ∉ C) (hb : b ∉ D) (dis : Disjoint (insert a C) (insert b D))
    (left : ∀ c ∈ C, ∀ d ∈ insert b D, ¬ U c d) (right : ∀ d ∈ D, ¬ U a d)
    (hc : C.Nonempty) (hd : D.Nonempty) : Gaps U (insert a C ∪ insert b D) := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  have sep {u v : V} (hu : u ∈ insert a C) (hv : v ∈ insert b D) : u ≠ v :=
    fun h => disjoint_left.mp dis hu (h.symm ▸ hv)
  have ha' := mem_insert_self a C
  have hb' := mem_insert_self b D
  have hc' : c ∈ insert a C := mem_insert_of_mem hc
  have hd' : d ∈ insert b D := mem_insert_of_mem hd
  constructor
  · intro u hu
    rcases mem_union.mp hu with l | r
    · refine ⟨d, mem_union_right _ hd', sep l hd', ?_⟩
      rcases mem_insert.mp l with rfl | h
      · exact right d hd
      exact left _ h _ hd'
    exact ⟨c, mem_union_left _ hc', (sep hc' r).symm,
      fun h => left c hc _ r ((sym _ _).mp h)⟩
  intro u _ cl
  have ad := force_end cl (mem_union_left _ ha') (mem_union_right _ hd')
    (sep ha' hd') (right d hd)
  have cb := force_end cl (mem_union_left _ hc') (mem_union_right _ hb')
    (sep hc' hb') (left c hc _ hb')
  rcases ad with rfl | rfl
  · exact cb.elim (fun h => ha (h.symm ▸ hc)) (sep ha' hb')
  exact cb.elim (sep hc' hd').symm (fun h => hb (h ▸ hd))

/-- Appending a vertex with a non-neighbour preserves both conditions. -/
private theorem Gaps.extend (g : Gaps U H) (hy : y ∉ H) (hc : c ∈ H) (gap : ¬ U y c) :
    Gaps U (insert y H) := by
  constructor
  · intro u hu
    rcases mem_insert.mp hu with rfl | h
    · exact ⟨c, mem_insert_of_mem hc, fun e => hy (e.symm ▸ hc), gap⟩
    obtain ⟨v, hv, ne, miss⟩ := g.1 u h
    exact ⟨v, mem_insert_of_mem hv, ne, miss⟩
  intro u hu cl
  rcases mem_insert.mp hu with rfl | h
  · rw [erase_insert hy] at cl
    exact (g.1 c hc).elim fun v hv => hv.2.2 (cl c hc v hv.1 hv.2.1)
  apply g.2 u h
  have sub : H.erase u ⊆ (insert y H).erase u := erase_subset_erase _ (subset_insert _ _)
  exact fun x hx z hz => cl _ (sub hx) _ (sub hz)

/-- When a misses c in C, the two missing edges a,c and y,b suffice
even when the opposite strict prefix D is empty. -/
private theorem partial_gaps (sym : ∀ u v, U u v ↔ U v u)
    (cl : Clique U C) (inc : ¬ Clique U (insert a C)) (ha : a ∉ C)
    (dis : Disjoint (insert a C) (insert b D))
    (left : ∀ c ∈ C, ∀ d ∈ insert b D, ¬ U c d)
    (hy : y ∉ insert a C ∪ insert b D) (yb : ¬ U y b) :
    Gaps U (insert y (insert a C) ∪ insert b D) := by
  obtain ⟨c, hc, ac⟩ : ∃ c ∈ C, ¬ U a c := by
    by_contra! all
    apply inc
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl | l <;> rcases mem_insert.mp hv with rfl | r
    · exact (ne rfl).elim
    · exact all _ r
    · exact (sym _ _).mpr (all _ l)
    exact cl u l v r ne
  rw [insert_union]
  let R := insert b D
  let F := insert a C ∪ R
  have hb : b ∈ R := mem_insert_self _ _
  have sep {u v : V} (hu : u ∈ insert a C) (hv : v ∈ R) : u ≠ v :=
    fun h => disjoint_left.mp dis hu (h.symm ▸ hv)
  have diff {u : V} (hu : u ∈ F) : y ≠ u := fun h => hy (h.symm ▸ hu)
  have aF : a ∈ F := mem_union_left _ (mem_insert_self _ _)
  have bF : b ∈ F := mem_union_right _ hb
  have cF : c ∈ F := mem_union_left _ (mem_insert_of_mem hc)
  have ca : a ≠ c := fun h => ha (h.symm ▸ hc)
  constructor
  · intro u hu
    rcases mem_insert.mp hu with rfl | h
    · exact ⟨b, mem_insert_of_mem bF, diff bF, yb⟩
    rcases mem_union.mp h with h | h
    · rcases mem_insert.mp h with rfl | h
      · exact ⟨c, mem_insert_of_mem cF, ca, ac⟩
      exact ⟨b, mem_insert_of_mem bF, sep (mem_insert_of_mem h) hb, left _ h _ hb⟩
    exact ⟨c, mem_insert_of_mem cF, (sep (mem_insert_of_mem hc) h).symm,
      fun edge => left _ hc _ h ((sym _ _).mp edge)⟩
  intro u _ complete
  have h := force_end complete (mem_insert_of_mem aF) (mem_insert_of_mem cF) ca ac
  have k := force_end complete (mem_insert_self _ _) (mem_insert_of_mem bF) (diff bF) yb
  rcases k with rfl | rfl
  · exact h.elim (diff aF) (diff cF)
  exact h.elim (sep (mem_insert_self _ _) hb).symm (sep (mem_insert_of_mem hc) hb).symm

variable [Fintype V] {r : V → ℕ} {p x q : V} {t i j : ℕ}

/-- The complement of the two end segments is the intervening path. -/
private theorem crossing_terminal (m : MissingDegree U t) (path : DegreePath U r p x q)
    (count : i + j = t) (l : A = front r i) (h : B = front (reverseRank r) j)
    (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (tr : ∃ E, Orients U E ∧ TransitiveOn E (A ∪ B)) (gap : Gaps U (A ∪ B)) : False := by
  subst A B
  have span : i + j ≤ Fintype.card V := count.trans_le m.size.le
  have rev := path.rev m.sym
  have size : (front r i ∪ front (reverseRank r) j).card = t := by
    rw [card_union_of_disjoint (opposite span), card_front path.ord _ (by omega),
      card_front rev.ord _ (by omega), count]
  have conn := joined_paths m.sym ⟨_, front_order path.ord i (by omega)⟩
    ⟨_, front_order rev.ord j (by omega)⟩ ha hb ab
  apply m.miss
  rw [← size]
  exact connected_terminal m.sym m.loopless (intervening path.ord span)
    (m.low.trans_eq size.symm) conn tr gap.1 gap.2

private theorem next_vertex (path : DegreePath U r p x q) (e : Admissible U t r x a b) :
    ∃ y, r a + 1 = r y ∧ r y ≤ r x ∧
      y ∉ insert a (front r (r a)) ∪ insert b (front (reverseRank r) (reverseRank r b)) ∧
      insert y (insert a (front r (r a))) = front r (r a + 2) := by
  have := e.ax
  have := e.xb
  have := path.lt b
  obtain ⟨y, _, hy⟩ := path.ord.onto (r a + 1) (by rw [card_univ]; omega)
  refine ⟨y, hy.symm, by omega, ?_, ?_⟩
  · have ya : y ≠ a := fun h => by have := congrArg r h; omega
    have yb : y ≠ b := fun h => by have := congrArg r h; omega
    simp only [mem_union, mem_insert, mem_front, ya, yb, false_or, reverseRank]
    omega
  have step := path.step y
  rw [hy, path.step a] at step
  exact step.symm

/-- Work in the direction in which a noncomplete end, if any, is
on the left. In the shorter case append the vertex following a. -/
private theorem crossing_direction (m : MissingDegree U t) (path : DegreePath U r p x q)
    (e : Admissible U t r x a b) (first : NoEarlier U t (r a + reverseRank r b))
    (both : Clique U (insert a (front r (r a))) →
      Clique U (insert b (front (reverseRank r) (reverseRank r b)))) : False := by
  obtain ⟨cl, cr, low, high⟩ := profile m path e
  obtain ⟨left, right⟩ := cross_separate path e first
  let C := front r (r a)
  let D := front (reverseRank r) (reverseRank r b)
  have rev := path.rev m.sym
  have ha : a ∉ C := by simp [C, mem_front]
  have hb : b ∉ D := by simp [D, mem_front]
  have dis : Disjoint (insert a C) (insert b D) := by
    unfold C D
    rw [← path.step a, ← rev.step b]
    exact opposite (by have := m.size; omega)
  have lc : C.card = r a := card_front path.ord _ (path.lt _).le
  have rd : D.card = reverseRank r b := card_front rev.ord _ (rev.lt _).le
  by_cases exactSize : r a + reverseRank r b + 2 = t
  · have := m.left path cl
    have := m.right path cr
    have gap := bridge_gaps m.sym ha hb dis left right
      (card_pos.mp (by omega)) (card_pos.mp (by omega))
    exact crossing_terminal m path (by omega) (path.step a).symm (rev.step b).symm
      (mem_insert_self _ _) (mem_insert_self _ _) e.edge
      (cross_bridge m.sym m.loopless cl cr ha hb dis left right e.edge) gap
  have eq : r a + reverseRank r b + 3 = t := by omega
  obtain ⟨y, ay, yx, hy, step⟩ := next_vertex path e
  have done := crossing_terminal m path (by omega) step (rev.step b).symm
    (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _) e.edge
  by_cases whole : Clique U (insert a C)
  · have other := both whole
    have miss := cross_full m path e first eq whole ay yx
    apply done (cross_full_trans m.sym m.loopless whole other ha hb dis left right e.edge hy miss)
    have := m.left path (show Clique U (front r (r a + 1)) by rwa [path.step])
    have := m.right path (show Clique U (front (reverseRank r) (reverseRank r b + 1))
      by rwa [rev.step])
    have non : C.Nonempty := card_pos.mp (by omega)
    have gap := bridge_gaps m.sym ha hb dis left right non (card_pos.mp (by omega))
    obtain ⟨c, hc⟩ := non
    rw [insert_union]
    exact gap.extend hy (mem_union_left _ (mem_insert_of_mem hc))
      (fun edge => miss _ hc ((m.sym _ _).mp edge))
  have miss := cross_partial m path e eq whole ay yx
  exact done (cross_extra m.sym m.loopless cl cr ha hb dis left right e.edge hy miss)
    (partial_gaps m.sym cl whole ha dis left hy (miss b (mem_insert_self _ _)))

/-- A minimum-rank admissible crossing would give the missing score,
using one of the two directions of the Hamilton path. -/
theorem earliest_impossible (m : MissingDegree U t) (path : DegreePath U r p x q)
    (e : Admissible U t r x a b) (first : NoEarlier U t (r a + reverseRank r b)) : False := by
  by_cases complete : Clique U (insert b (front (reverseRank r) (reverseRank r b)))
  · exact crossing_direction m path e first (fun _ => complete)
  apply crossing_direction m (path.rev m.sym) (e.rev path m.sym)
  · rwa [path.back, Nat.add_comm (reverseRank r b)]
  exact fun h => (complete h).elim

end GPInterval.Rank.Pair
