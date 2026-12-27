import GPPairDefs

/-!
# Two uses of complete subgraphs at the ends of a Hamilton path

A clique with two extra vertices is transitively orientable. For
the fixed side of a separating pair, a clique also admits an order
in which adjoining q as a sink preserves general position.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {W : Finset V}

/-- In decreasing key order the six blocks are common neighbours,
y, neighbours of z alone, z, neighbours of neither, neighbours of y alone. -/
theorem clique_two_sink (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U W) (y z : V) (hy : y ∉ W) (hz : z ∉ W) (ne : y ≠ z) :
    ∃ D, Orients U D ∧ TransitiveOn D (insert y (insert z W)) ∧
      ∀ x ∈ insert y (insert z W), ¬ D z x := by
  classical
  let f (x : V) := if x = y then 4 else if x = z then 2 else
    if U x z then (if U x y then 5 else 3) else (if U x y then 0 else 1)
  have fy : f y = 4 := by simp [f]
  have fz : f z = 2 := by simp [f, ne.symm]
  have tag (x : V) (hx : x ∈ W) :
      (U x y ↔ f x = 0 ∨ f x = 5) ∧ (U x z ↔ 3 ≤ f x) ∧ f x ≤ 5 := by
    have xy : x ≠ y := fun h => hy (h ▸ hx)
    have xz : x ≠ z := fun h => hz (h ▸ hx)
    by_cases a : U x y <;> by_cases b : U x z <;> simp [f, xy, xz, a, b]
  let H := insert y (insert z W)
  have before (x : V) (hx : x ∈ H) (xz : U x z) : 3 ≤ f x := by
    rcases mem_insert.mp hx with rfl | h
    · omega
    rcases mem_insert.mp h with rfl | hw
    · exact (loopless _ xz).elim
    exact (tag x hw).2.1.mp xz
  obtain ⟨D, o, key, step⟩ := key_order sym loopless f
  have sink (x : V) (hx : x ∈ H) (zx : D z x) : False := by
    have := before x hx ((sym z x).mp ((o z x).1 zx))
    have := key z x zx
    omega
  refine ⟨D, o, ?_, sink⟩
  intro a ha b hb c hc ab bc
  obtain ⟨ac, forward⟩ := step a b c ab bc
  have lab := key a b ab
  have lbc := key b c bc
  have bz : b ≠ z := fun h => sink c hc (h ▸ bc)
  have az : a ≠ z := fun h => sink b hb (h ▸ ab)
  apply forward
  rcases mem_insert.mp ha with rfl | ha
  · -- Leaving y for a vertex other than z forces the last block.
    have bw : b ∈ W := (mem_insert.mp ((mem_insert.mp hb).resolve_left
      (fun e => loopless _ (e ▸ (o _ _).1 ab)))).resolve_left bz
    have := (tag b bw).1.mp ((sym _ _).mp ((o _ _).1 ab))
    have cw := mem_insert.mp ((mem_insert.mp hc).resolve_left (Ne.symm ac))
    rcases cw with rfl | cw
    · omega
    exact (sym _ _).mpr ((tag c cw).1.mpr (by omega))
  have aw := (mem_insert.mp ha).resolve_left az
  rcases mem_insert.mp hc with rfl | hc
  · -- Entering y requires the first block, also containing a.
    have bw : b ∈ W := (mem_insert.mp ((mem_insert.mp hb).resolve_left
      (fun e => loopless _ (e ▸ (o _ _).1 bc)))).resolve_left bz
    have := (tag b bw).1.mp ((o _ _).1 bc)
    have := (tag a aw).2.2
    exact (tag a aw).1.mpr (by omega)
  rcases mem_insert.mp hc with rfl | cw
  · have := before b hb ((o _ _).1 bc)
    exact (tag a aw).2.1.mpr (by omega)
  exact cl a aw c cw ac

theorem clique_two (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U W) (y z : V) (hy : y ∉ W) (hz : z ∉ W) (ne : y ≠ z) :
    ∃ D, Orients U D ∧ TransitiveOn D (insert y (insert z W)) := by
  obtain ⟨D, o, tr, _⟩ := clique_two_sink sym loopless cl y z hy hz ne
  exact ⟨D, o, tr⟩

omit [Fintype V] [DecidableEq V] in
private theorem transitive_general {D : Arcs V}
    (tr : ∀ x y z, D x y → D y z → D x z) (S : Finset V) : General D S := by
  have direct {x y : V} {n : ℕ} (w : Walk D n x y) : x = y ∨ D x y := by
    induction n generalizing x with
    | zero => exact .inl w
    | succ n ih =>
      obtain ⟨v, e, tail⟩ := w
      rcases ih tail with rfl | g
      · exact .inr e
      exact .inr (tr _ _ _ e g)
  rintro x _ y _ z _ xy yz _ ⟨m, n, a, b, short⟩
  have sm : m ≠ 0 := by rintro rfl; exact xy a
  have sn : n ≠ 0 := by rintro rfl; exact yz b
  have edge := tr _ _ _ ((direct a).resolve_left xy) ((direct b).resolve_left yz)
  exact short 1 (by omega) ⟨z, edge, rfl⟩

/-- Order the neighbours of q first so that any vertex reaching the
new sink is adjacent to it. If all but one vertex avoid the new source,
the only reachable vertex must be its direct neighbour. -/
theorem clique_side (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U W) (p q : V) (hp : p ∉ W) (hq : q ∉ W) (adj : ∃ x ∈ W, U p x) :
    ∃ F, Orients U F ∧ scoreOn F W = W.card ∧ General (restricted F W) W ∧
      General (sideWithSink U F W q) (insert q W) ∧
      ∀ S ⊆ W, (∀ x ∈ S, ∀ n, ¬ Walk (sideWithSource U F W p) n p x) →
        S.card + 1 ≤ W.card ∧
          (W.card ≤ S.card + 1 → General (sideWithSource U F W p) (insert p W)) := by
  classical
  let f (x : V) := if U x q then 1 else 0
  obtain ⟨F, o, key, step⟩ := key_order sym loopless f
  have tr (x y z : V) (a : restricted F W x y) (b : restricted F W y z) :
      restricted F W x z := by
    obtain ⟨ne, forward⟩ := step x y z a.1 b.1
    exact ⟨forward (cl x a.2.1 z b.2.2 ne), a.2.1, b.2.2⟩
  have gen := transitive_general tr W
  have eq : scoreOn F W = W.card := by
    obtain ⟨T, sub, _, size⟩ := scoreOn_max F W
    exact le_antisymm (size.symm.trans_le (card_le_card sub)) (scoreOn_bound F W W Subset.rfl gen)
  refine ⟨F, o, eq, gen, transitive_general ?_ _, ?_⟩
  · rintro x y z (a | ⟨_, rfl, _⟩) (b | ⟨hy, rfl, e⟩)
    · exact .inl (tr _ _ _ a b)
    · refine .inr ⟨a.2.1, rfl, ?_⟩
      by_contra miss
      have := key x y a.1
      simp [f, e, miss] at this
    · exact (hq b.2.1).elim
    exact (hq hy).elim
  intro S sub avoid
  obtain ⟨v, hv, edge⟩ := adj
  have out : v ∉ S := fun h => avoid v h 1 ⟨v, .inr ⟨rfl, hv, edge⟩, rfl⟩
  have incl : insert v S ⊆ W := insert_subset hv sub
  have size := card_insert_of_notMem out
  refine ⟨size.symm.trans_le (card_le_card incl), fun le => ?_⟩
  have cover : insert v S = W := eq_of_subset_of_card_le incl (by omega)
  apply transitive_general
  rintro x y z (a | ⟨rfl, hy, e⟩) (b | ⟨rfl, _, _⟩)
  · exact .inl (tr _ _ _ a b)
  · exact (hp a.2.2).elim
  · have zt : z ∈ insert v S := cover.symm ▸ b.2.2
    rcases mem_insert.mp zt with rfl | hs
    · exact .inr ⟨rfl, hv, edge⟩
    exact (avoid z hs 2 ⟨y, .inr ⟨rfl, hy, e⟩, z, .inl b, rfl⟩).elim
  exact (hp hy).elim

end GPInterval.Rank.Pair
