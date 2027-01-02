import Conjectures.GyarfasNearlyBipartite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Subdividing only the horizontal grid edges is not enough

Subdivide once just the horizontal edges of the five-by-five grid and add the five edges joining
`(1, j)` to `(5, 6 - j)`. Under either reading of the coordinates the result is not nearly
bipartite. The two violating sets have `40` and `26` vertices and independence numbers `19` and
`12`.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph Finset

section Paths

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The entries of a list at positions `0, 2, 4, …`. -/
def everyOther {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: l => x :: everyOther l

/-- On a path with `2 a + 1` vertices an independent set has at most `a` vertices, or it has
`a + 1` and contains every other vertex from the first one on. -/
theorem count_odd {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∀ (a : ℕ) (l : List V), l.length = 2 * a + 1 → l.IsChain G.Adj →
      l.countP (· ∈ I) ≤ a ∨
        (l.countP (· ∈ I) ≤ a + 1 ∧ ∀ x ∈ everyOther l, x ∈ I) := by
  intro a
  induction a with
  | zero =>
    intro l hl _
    match l, hl with
    | [x], _ => by_cases hx : x ∈ I <;> simp [hx, everyOther]
  | succ a ih =>
    intro l hl hc
    match l, hl, hc with
    | x :: y :: z :: l, hl, hc =>
      rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
      have hnot : ∀ u v, G.Adj u v → u ∈ I → v ∉ I := fun u v h hu hv =>
        hI (by exact_mod_cast hu) (by exact_mod_cast hv) h.ne h
      have h1 := ih (z :: l) (by simp at hl ⊢; omega) hc.2.2
      have hz : z ∈ everyOther (z :: l) := by cases l <;> simp [everyOther]
      have h3 := hnot _ _ hc.1
      have h4 := hnot _ _ hc.2.1
      rw [List.countP_cons (a := x), List.countP_cons (a := y)]
      by_cases hx : x ∈ I
      · have hy := h3 hx
        rcases h1 with h1 | ⟨h1, h2⟩
        · left; simp only [hx, hy, decide_true, decide_false]; simp; omega
        · right
          refine ⟨by simp only [hx, hy, decide_true, decide_false]; simp; omega, ?_⟩
          simpa [everyOther, hx] using h2
      · left
        by_cases hy : y ∈ I
        · rcases h1 with h1 | ⟨h1, h2⟩
          · simp only [hx, hy, decide_true, decide_false]; simp; omega
          · exact absurd (h2 z hz) (h4 hy)
        · rcases h1 with h1 | ⟨h1, h2⟩ <;>
            (simp only [hx, hy, decide_false]; simp; omega)

/-- If a set is covered by paths of odd order and at most `m` of them can be full at the same time,
this bounds its independent subsets. -/
theorem card_le_of_paths {n : ℕ} (P : Fin n → List V) (conf : Fin n → Fin n → Bool) (m : ℕ)
    (hodd : ∀ i, (P i).length % 2 = 1) (hnd : ∀ i, (P i).Nodup)
    (hch : ∀ i, (P i).IsChain G.Adj)
    (hconf : ∀ i j, conf i j = true →
      ∃ x ∈ everyOther (P i), ∃ y ∈ everyOther (P j), G.Adj x y)
    (hm : ∀ F : Finset (Fin n), (∀ i ∈ F, ∀ j ∈ F, conf i j = false) → F.card ≤ m)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) (hcov : ∀ x ∈ I, ∃ i, x ∈ P i) :
    I.card ≤ ∑ i, (P i).length / 2 + m := by
  let F : Finset (Fin n) := univ.filter fun i => ∀ x ∈ everyOther (P i), x ∈ I
  have h1 : I.card ≤ ∑ i, (P i).countP (· ∈ I) := by
    calc I.card ≤ (univ.biUnion fun i => I ∩ (P i).toFinset).card := by
          refine card_le_card fun x hx => ?_
          obtain ⟨i, hi⟩ := hcov x hx
          exact mem_biUnion.2 ⟨i, mem_univ _, mem_inter.2 ⟨hx, List.mem_toFinset.2 hi⟩⟩
      _ ≤ ∑ i, (I ∩ (P i).toFinset).card := card_biUnion_le
      _ = _ := sum_congr rfl fun i _ => count_eq (hnd i)
  have h2 : ∀ i, (P i).countP (· ∈ I) ≤ (P i).length / 2 + if i ∈ F then 1 else 0 := by
    intro i
    have := hodd i
    rcases count_odd hI ((P i).length / 2) (P i) (by omega) (hch i) with h | ⟨h, h'⟩
    · omega
    · rw [ite_eq_left (mem_filter.2 ⟨mem_univ _, h'⟩)]; exact h
  have h3 : F.card ≤ m := by
    refine hm F fun i hi j hj => ?_
    by_contra hc
    rw [Bool.not_eq_false] at hc
    obtain ⟨x, hx, y, hy, hxy⟩ := hconf i j hc
    exact hI (by exact_mod_cast (mem_filter.1 hi).2 x hx)
      (by exact_mod_cast (mem_filter.1 hj).2 y hy) hxy.ne hxy
  calc I.card ≤ ∑ i, ((P i).length / 2 + if i ∈ F then 1 else 0) :=
        h1.trans (sum_le_sum fun i _ => h2 i)
    _ = ∑ i, (P i).length / 2 + F.card := by rw [sum_add_distrib]; simp
    _ ≤ _ := by omega

end Paths

/-- Adjacency along the five horizontal lines, each with nine positions (an even position is a grid
vertex and an odd one subdivides a horizontal edge), and between grid vertices of consecutive
lines. -/
def lineStep (p q : Fin 5 × Fin 9) : Prop :=
  (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨
  (p.2 = q.2 ∧ p.2.val % 2 = 0 ∧ p.1.val + 1 = q.1.val)

instance (p q : Fin 5 × Fin 9) : Decidable (lineStep p q) := by unfold lineStep; infer_instance

/-- The second coordinate varies along a horizontal line. The pair `(y, k)` is line `y`, position
`k`. The extra edges join the first line to the last one with the positions reversed. -/
def horizontalGraphA : SimpleGraph (Fin 5 × Fin 9) :=
  SimpleGraph.fromRel fun p q => lineStep p q ∨
    (p.1.val = 0 ∧ q.1.val = 4 ∧ p.2.val % 2 = 0 ∧ p.2.val + q.2.val = 8)

/-- The first coordinate varies along a horizontal line. The pair `(y, k)` is line `y`, position
`k`. The extra edges join the first positions to the last ones with the lines reversed. -/
def horizontalGraphB : SimpleGraph (Fin 5 × Fin 9) :=
  SimpleGraph.fromRel fun p q => lineStep p q ∨
    (p.2.val = 0 ∧ q.2.val = 8 ∧ p.1.val + q.1.val = 4)

instance : DecidableRel horizontalGraphA.Adj := by unfold horizontalGraphA; infer_instance
instance : DecidableRel horizontalGraphB.Adj := by unfold horizontalGraphB; infer_instance

/-- All vertices except the first subdividing vertex of each of the first four lines and the second
subdividing vertex of the last line. -/
def setA : Finset (Fin 5 × Fin 9) :=
  univ.filter fun p => ¬((p.1.val < 4 ∧ p.2.val = 1) ∨ (p.1.val = 4 ∧ p.2.val = 3))

/-- The three middle lines without the first subdividing vertex of the central one. -/
def setB : Finset (Fin 5 × Fin 9) :=
  univ.filter fun p => p.1.val ≠ 0 ∧ p.1.val ≠ 4 ∧ ¬(p.1.val = 2 ∧ p.2.val = 1)

/-- The ten paths of `setA`, two in each line. -/
def pathsA : Fin 10 → List (Fin 5 × Fin 9) :=
  ![[(0, 0)], [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8)],
    [(1, 0)], [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
    [(2, 0)], [(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
    [(3, 0)], [(3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
    [(4, 0), (4, 1), (4, 2)], [(4, 4), (4, 5), (4, 6), (4, 7), (4, 8)]]

/-- The four paths of `setB`. -/
def pathsB : Fin 4 → List (Fin 5 × Fin 9) :=
  ![[(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
    [(2, 0)], [(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
    [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)]]

/-- Pairs of paths of `setA` with an edge between grid vertices. -/
def confA (i j : Fin 10) : Bool :=
  ([(0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 8), (7, 9), (0, 9), (1, 8), (1, 9)] :
    List (Fin 10 × Fin 10)).contains (i, j)

/-- All pairs of different paths of `setB`. -/
def confB (i j : Fin 4) : Bool := decide (i < j)

theorem card_setA : setA.card = 40 := by decide +kernel
theorem card_setB : setB.card = 26 := by decide +kernel

theorem setA_upper (I : Finset (Fin 5 × Fin 9)) (hI : I ⊆ setA)
    (hind : horizontalGraphA.IsIndepSet (I : Set (Fin 5 × Fin 9))) : I.card ≤ 19 := by
  have hcov : ∀ x ∈ setA, ∃ i, x ∈ pathsA i := by decide +kernel
  have hs : ∑ i, (pathsA i).length / 2 = 15 := by decide +kernel
  have := card_le_of_paths pathsA confA 4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) I hind
    fun x hx => hcov x (hI hx)
  omega

theorem setB_upper (I : Finset (Fin 5 × Fin 9)) (hI : I ⊆ setB)
    (hind : horizontalGraphB.IsIndepSet (I : Set (Fin 5 × Fin 9))) : I.card ≤ 12 := by
  have hcov : ∀ x ∈ setB, ∃ i, x ∈ pathsB i := by decide +kernel
  have hs : ∑ i, (pathsB i).length / 2 = 11 := by decide +kernel
  have := card_le_of_paths pathsB confB 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) I hind
    fun x hx => hcov x (hI hx)
  omega

/-- The bound `19` on `setA` is attained. -/
theorem setA_attained : ∃ I ⊆ setA, I.card = 19 ∧
    horizontalGraphA.IsIndepSet (I : Set (Fin 5 × Fin 9)) := by
  refine ⟨setA.filter fun p => if p.1.val = 0 ∨ p.1.val = 2 then p.2.val % 2 = 0
    else p.2.val % 2 = 1, filter_subset _ _, by decide +kernel, ?_⟩
  have : ∀ x ∈ setA.filter (fun p => if p.1.val = 0 ∨ p.1.val = 2 then p.2.val % 2 = 0
      else p.2.val % 2 = 1), ∀ y ∈ setA.filter (fun p => if p.1.val = 0 ∨ p.1.val = 2 then
      p.2.val % 2 = 0 else p.2.val % 2 = 1), ¬horizontalGraphA.Adj x y := by decide +kernel
  exact fun x hx y hy _ => this x (by exact_mod_cast hx) y (by exact_mod_cast hy)

/-- The bound `12` on `setB` is attained. -/
theorem setB_attained : ∃ I ⊆ setB, I.card = 12 ∧
    horizontalGraphB.IsIndepSet (I : Set (Fin 5 × Fin 9)) := by
  refine ⟨setB.filter fun p => if p.1.val = 1 then p.2.val % 2 = 0
    else p.2.val % 2 = 1, filter_subset _ _, by decide +kernel, ?_⟩
  have : ∀ x ∈ setB.filter (fun p => if p.1.val = 1 then p.2.val % 2 = 0
      else p.2.val % 2 = 1), ∀ y ∈ setB.filter (fun p => if p.1.val = 1 then
      p.2.val % 2 = 0 else p.2.val % 2 = 1), ¬horizontalGraphB.Adj x y := by decide +kernel
  exact fun x hx y hy _ => this x (by exact_mod_cast hx) y (by exact_mod_cast hy)

theorem horizontalGraphA_not_nearlyBipartite : ¬NearlyBipartite horizontalGraphA := by
  intro h
  obtain ⟨I, h1, h2, h3⟩ := h 20 setA card_setA
  have := setA_upper I h1 h3
  omega

theorem horizontalGraphB_not_nearlyBipartite : ¬NearlyBipartite horizontalGraphB := by
  intro h
  obtain ⟨I, h1, h2, h3⟩ := h 13 setB card_setB
  have := setB_upper I h1 h3
  omega

end GyarfasNearlyBipartite
