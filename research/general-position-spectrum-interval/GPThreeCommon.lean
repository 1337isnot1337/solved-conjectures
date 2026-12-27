import GPEndSegments

/-!
# A common neighbor surviving any single deletion

Grow the two end segments up to a specified interior vertex z,
keeping the remaining middle interval as a spanning path. At each
step the transitive capacity can rise by at most one. If two outer
induced paths had no common neighbor other than z, the theorem on separated
paths would realize every capacity encountered along this growth.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {t i j : ℕ} {A : Finset V} {a b c d e f z : V}

/-- A new vertex increases the capacity by at most one. -/
private theorem common_step (m : MissingDegree U t) (A : Finset V) (x : V) :
    cap U (insert x A) ≤ cap U A + 1 := by
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  have single : insert x A \ A ⊆ {x} := by
    intro y hy
    obtain ⟨inA, out⟩ := mem_sdiff.mp hy
    exact mem_singleton.mpr ((mem_insert.mp inA).resolve_right out)
  exact (cap_growth U D o A _ (subset_insert x A)).trans
    (Nat.add_le_add_left ((card_le_card single).trans_eq (card_singleton x)) _)

/-- Advance one end while keeping the opposite end fixed. -/
private theorem common_front (m : MissingDegree U t) (ord : PathOrder U univ r)
    (le : i ≤ j) (size : j ≤ Fintype.card V) (low : cap U (front r i ∪ A) < t)
    (avoid : ∀ k, i ≤ k → k ≤ j → cap U (front r k ∪ A) ≠ t) :
    cap U (front r j ∪ A) < t := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact low
  | succ j ih =>
    rcases le.eq_or_lt with rfl | before
    · exact low
    have first := ih (by omega) (by omega) (fun k start stop => avoid k start (by omega))
    obtain ⟨x, _, rank⟩ := ord.onto j (by rw [card_univ]; omega)
    refine lt_of_le_of_ne ?_ (avoid _ le le_rfl)
    rw [next_front ord rank, insert_union]
    exact (common_step m _ x).trans (by omega)

omit [Fintype V] [DecidableEq V] in
private theorem closed_to_open (sym : ∀ u v, U u v ↔ U v u) (ab : U a b) (bc : U b c)
    (near : z = a ∨ z = b ∨ z = c ∨ U z a ∨ U z b ∨ U z c) :
    U z a ∨ U z b ∨ U z c := by
  rcases near with rfl | rfl | rfl | edge
  · exact .inr (.inl ab)
  · exact .inr (.inr bc)
  · exact .inr (.inl ((sym _ _).mp bc))
  exact edge

/-- Grow both ends until z alone is left outside. If none of the
intermediate capacities equals t, the final capacity is still below t.
Adding z then contradicts the assumed capacity of the whole graph. -/
private theorem common_window (m : MissingDegree U t) (ord : PathOrder U univ r)
    (low : cap U (front r i ∪ front (reverseRank r) j) < t)
    (away : z ∉ front r i ∪ front (reverseRank r) j) :
    ∃ H : Finset V, front r i ⊆ H ∧ front (reverseRank r) j ⊆ H ∧ z ∉ H ∧
      HasPath U (univ \ H) ∧ cap U H = t := by
  by_contra none
  have rank (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have rZ := rank z
  have iz : i ≤ r z := le_of_not_gt fun h => away (mem_union_left _ (mem_front.mpr h))
  have jz : j ≤ reverseRank r z := le_of_not_gt fun h => away (mem_union_right _ (mem_front.mpr h))
  have avoid (k l : ℕ) (ik : i ≤ k) (kz : k ≤ r z) (jl : j ≤ l) (lz : l ≤ reverseRank r z) :
      cap U (front r k ∪ front (reverseRank r) l) ≠ t := by
    intro eq
    apply none
    refine ⟨_, ?_, ?_, ?_, ?_, eq⟩
    · exact fun _ hx => mem_union_left _ (mem_front.mpr ((mem_front.mp hx).trans_le ik))
    · exact fun _ hx => mem_union_right _ (mem_front.mpr ((mem_front.mp hx).trans_le jl))
    · simp only [mem_union, mem_front]
      omega
    unfold reverseRank at lz
    refine ⟨_, middle_order ord _ k (Fintype.card V - l) (by omega) (by omega) ?_⟩
    intro x
    have := rank x
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_front, reverseRank]
    omega
  have mid := common_front m ord iz rZ.le low (fun k ik kz => avoid k j ik kz le_rfl jz)
  rw [union_comm] at mid
  have endLow := common_front m (reverse_order m.sym ord) jz (by unfold reverseRank; omega) mid
    (fun l jl lz => by rw [union_comm]; exact avoid (r z) l iz le_rfl jl lz)
  have last := common_step m (front (reverseRank r) (reverseRank r z) ∪ front r (r z)) z
  have all : insert z (front (reverseRank r) (reverseRank r z) ∪ front r (r z)) = univ := by
    ext x
    have eq : x = z ↔ r x = r z := ⟨congrArg r, ord.inj x (mem_univ _) z (mem_univ _)⟩
    have := rank x
    simp only [mem_insert, mem_union, mem_front, reverseRank, mem_univ, iff_true, eq]
    omega
  rw [all] at last
  exact m.high.not_ge (last.trans endLow)

/-- In the presence of a missing score, every two induced three-vertex
paths in anticomplete end segments have two distinct common neighbors.
Each common neighbor sees some vertex of each path. -/
theorem common_neighbours (m : MissingDegree U t) (ord : PathOrder U univ r)
    (span : i + j ≤ Fintype.card V)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (ha : a ∈ front r i) (hb : b ∈ front r i) (hc : c ∈ front r i)
    (ab : U a b) (bc : U b c) (ac : a ≠ c) (no : ¬ U a c)
    (hd : d ∈ front (reverseRank r) j) (he : e ∈ front (reverseRank r) j)
    (hf : f ∈ front (reverseRank r) j)
    (de : U d e) (ef : U e f) (df : d ≠ f) (gap : ¬ U d f) :
    ∃ x y, x ≠ y ∧ (U x a ∨ U x b ∨ U x c) ∧ (U x d ∨ U x e ∨ U x f) ∧
      (U y a ∨ U y b ∨ U y c) ∧ (U y d ∨ U y e ∨ U y f) := by
  let L := front r i
  let R := front (reverseRank r) j
  have dis : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro x xl xr
    have := mem_front.mp xl
    have right := mem_front.mp xr
    unfold reverseRank at right
    omega
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  have low : cap U (L ∪ R) < t := by
    rw [anticomplete_cap m.sym o dis sep]
    exact lt_of_not_ge (end_segments m ord span
      (fun cl => no (cl _ ha _ hc ac)) (fun cl => gap (cl _ hd _ hf df)) sep)
  have other (z : V) (away : z ∉ L ∪ R) :
      ∃ x, z ≠ x ∧ (U x a ∨ U x b ∨ U x c) ∧ (U x d ∨ U x e ∨ U x f) := by
    obtain ⟨H, left, right, out, path, eq⟩ := common_window m ord low away
    by_contra none
    apply m.miss
    refine separated_score U m.sym m.loopless H path (left ha) (left hb) (left hc) ab bc ac no
      (right hd) (right he) (right hf) de ef df gap ?_ eq
    intro x hx first second
    exact none ⟨x, fun same => out (same ▸ hx), closed_to_open m.sym ab bc first,
      closed_to_open m.sym de ef second⟩
  have proper : ¬ univ ⊆ L ∪ R := by
    intro full
    have eq := Subset.antisymm full (subset_univ _)
    exact m.high.not_ge (eq ▸ low.le)
  obtain ⟨z, _, away⟩ := not_subset.mp proper
  obtain ⟨x, _, left, right⟩ := other z away
  have out : x ∉ L ∪ R := by
    intro hx
    rcases mem_union.mp hx with xl | xr
    · rcases right with edge | edge | edge
      · exact sep _ xl _ hd edge
      · exact sep _ xl _ he edge
      exact sep _ xl _ hf edge
    rcases left with edge | edge | edge
    · exact sep _ ha _ xr ((m.sym _ _).mp edge)
    · exact sep _ hb _ xr ((m.sym _ _).mp edge)
    exact sep _ hc _ xr ((m.sym _ _).mp edge)
  obtain ⟨y, ne, both⟩ := other x out
  exact ⟨x, y, ne, left, right, both⟩

end GPInterval.Rank.Pair
