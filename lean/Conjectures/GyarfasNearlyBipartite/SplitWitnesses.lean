import Conjectures.GyarfasNearlyBipartite.Eleven
import Conjectures.GyarfasNearlyBipartite.Splits

/-!
# The last seven configurations

Six of the seven split configurations contain the required subdivision, provided that the listed
disk connections exist. The circuit now has one vertex for each copy of a port. Its edges are the
eleven exterior edges, of label one, and the edges between consecutive copies of a port, of label
zero before the bits are added. In the seventh configuration the circuit has just two edges with
label one among the exterior ones, at the crossings `0` and `2`.
-/

namespace GyarfasNearlyBipartite

/-- The sites of a row of codes. -/
def rowSites (S : List ℕ) : List (ℕ × ℕ) :=
  allSites.filter fun s => rowCut S s.1 ((s.2 - 3) / 2)

/-- The bits of all copies in their order around the disk. Port `i` has a copy for gate `10` and one
more after each of its sites `(i, k)`, which serves gate `k - 1`. -/
def rowWord (S : List ℕ) : List Bool :=
  (List.range 11).flatMap fun i => rowBit S i :: (([9, 7, 5, 3].filter fun k =>
    rowCut S i ((k - 3) / 2)).map fun k => gateBit (rowCut S) (rowBit S) i (k - 1))

/-- The circuit through all copies. The exterior edge from port `i` to port `i + 5` joins the first
copy of `i` to the last copy of `i + 5`. Consecutive copies of one port are joined by an edge. -/
def rimEdges (cuts : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) :=
  ((List.range 11).map fun i =>
    (firstCopy cuts i, firstCopy cuts ((i + 5) % 11 + 1) - 1, true)) ++
  (List.range 11).flatMap fun i =>
    (List.range (firstCopy cuts (i + 1) - 1 - firstCopy cuts i)).map fun m =>
      (firstCopy cuts i + m, firstCopy cuts i + m + 1, false)

/-- The circuit of a row with extra disk edges, labelled by the bits of the copies. The bit at the
center `20` is `b`. -/
def RowHasOddK4 (S : List ℕ) (D : List (ℕ × ℕ)) (b : Bool) : Prop :=
  HasOddK4 (edgeGraph (rimEdges (rowSites S) ++ diskEdges D))
    (switched (rimEdges (rowSites S) ++ diskEdges D) fun v =>
      bitZ (if v = 20 then b else (rowWord S).getD v false))

/-- Pairs of copies, or pairs of copies and a tripod, that satisfy the interval inequalities and
give the subdivision. For a tripod the inequalities are stated for the pairs with either of the two
diagonals of four copies `x₁ < x₂ < x₃ < x₄`, its leaves are these copies except for `a`, and the
subdivision exists for either bit at its center. -/
def RowExcluded (S : List ℕ) : Prop :=
  (∃ D, Linked (rowSites S) D ∧ RowHasOddK4 S D false) ∨
  ∃ D x₁ x₂ x₃ x₄ a, x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ a ∈ [x₁, x₂, x₃, x₄] ∧
    Linked (rowSites S) (D ++ [(x₁, x₃)]) ∧ Linked (rowSites S) (D ++ [(x₂, x₄)]) ∧
    ∀ b, RowHasOddK4 S (D ++ (([x₁, x₂, x₃, x₄].filter (· != a)).map fun x => (x, 20))) b

/-- The words of the seven rows, as listed in the written proof. -/
theorem splitSolutions_words :
    splitSolutions.map (fun S => (rowSites S, (rowWord S).map Bool.toNat)) =
  [([(0, 3)], [0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
   ([(0, 3), (8, 9)], [0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0]),
   ([(0, 3), (9, 7)], [0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0]),
   ([(0, 5)], [0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0]),
   ([(0, 5), (10, 7)], [0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0]),
   ([(0, 5)], [0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0]),
   ([(0, 5), (9, 9)], [0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0])] := by
  decide +kernel

theorem witness_1 : WitnessOK (rimEdges (rowSites [2, 0, 1, 1, 1, 1, 1, 0, 17, 0, 0]) ++
      diskEdges [(0, 4), (1, 2), (5, 7), (9, 12)])
    [0, 1, 4, 9] [false, true, true, true]
    [[0, 1], [0, 4], [0, 6, 12, 9], [1, 7, 5, 11, 4], [1, 2, 8, 3, 9], [4, 10, 9]] := by
  decide +kernel

theorem witness_2_0 : WitnessOK (rimEdges (rowSites [2, 1, 0, 0, 1, 1, 0, 1, 1, 9, 0]) ++
      diskEdges [(1, 3), (5, 7), (9, 11), (0, 20), (4, 20), (8, 20)])
    [7, 8, 11, 20] [false, true, false, false]
    [[7, 2, 8], [7, 5, 11], [7, 1, 0, 20], [8, 3, 9, 11], [8, 20], [11, 10, 4, 20]] := by
  decide +kernel

theorem witness_2_1 : WitnessOK (rimEdges (rowSites [2, 1, 0, 0, 1, 1, 0, 1, 1, 9, 0]) ++
      diskEdges [(1, 3), (5, 7), (9, 11), (0, 20), (4, 20), (8, 20)])
    [0, 1, 4, 20] [false, true, false, true]
    [[0, 1], [0, 6, 12, 5, 11, 10, 4], [0, 20], [1, 3, 9, 4], [1, 7, 2, 8, 20], [4, 20]] := by
  decide +kernel

theorem witness_3_0 : WitnessOK (rimEdges (rowSites [4, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0]) ++
      diskEdges [(1, 4), (6, 7), (10, 11), (0, 20), (5, 20), (9, 20)])
    [7, 9, 11, 20] [false, true, false, false]
    [[7, 2, 8, 3, 9], [7, 6, 11], [7, 1, 0, 20], [9, 4, 10, 11], [9, 20], [11, 5, 20]] := by
  decide +kernel

theorem witness_3_1 : WitnessOK (rimEdges (rowSites [4, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0]) ++
      diskEdges [(1, 4), (6, 7), (10, 11), (0, 20), (5, 20), (9, 20)])
    [0, 1, 5, 20] [false, true, false, true]
    [[0, 1], [0, 6, 11, 5], [0, 20], [1, 4, 10, 5], [1, 7, 2, 8, 3, 9, 20], [5, 20]] := by
  decide +kernel

theorem witness_4_0 : WitnessOK (rimEdges (rowSites [4, 1, 1, 0, 0, 1, 0, 0, 1, 1, 9]) ++
      diskEdges [(0, 10), (2, 4), (6, 7), (1, 20), (5, 20), (9, 20)])
    [0, 1, 9, 20] [false, true, true, false]
    [[0, 1], [0, 10, 4, 9], [0, 6, 12, 11, 5, 20], [1, 7, 2, 8, 3, 9], [1, 20], [9, 20]] := by
  decide +kernel

theorem witness_4_1 : WitnessOK (rimEdges (rowSites [4, 1, 1, 0, 0, 1, 0, 0, 1, 1, 9]) ++
      diskEdges [(0, 10), (2, 4), (6, 7), (1, 20), (5, 20), (9, 20)])
    [2, 5, 6, 20] [true, false, true, true]
    [[2, 4, 10, 5], [2, 7, 6], [2, 8, 3, 9, 20], [5, 11, 12, 6], [5, 20], [6, 0, 1, 20]] := by
  decide +kernel

theorem witness_5_0 : WitnessOK (rimEdges (rowSites [4, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0]) ++
      diskEdges [(0, 2), (4, 5), (8, 9), (3, 20), (7, 20), (10, 20)])
    [0, 3, 10, 20] [false, true, true, false]
    [[0, 2, 8, 3], [0, 6, 11, 5, 10], [0, 1, 7, 20], [3, 9, 4, 10], [3, 20], [10, 20]] := by
  decide +kernel

theorem witness_5_1 : WitnessOK (rimEdges (rowSites [4, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0]) ++
      diskEdges [(0, 2), (4, 5), (8, 9), (3, 20), (7, 20), (10, 20)])
    [5, 7, 9, 20] [true, false, true, true]
    [[5, 11, 6, 0, 1, 7], [5, 4, 9], [5, 10, 20], [7, 2, 8, 9], [7, 20], [9, 3, 20]] := by
  decide +kernel

theorem witness_6_0 : WitnessOK (rimEdges (rowSites [4, 1, 1, 0, 1, 1, 0, 0, 1, 17, 0]) ++
      diskEdges [(8, 10), (4, 6), (0, 2), (3, 20), (7, 20), (11, 20)])
    [4, 3, 0, 20] [false, true, false, false]
    [[4, 9, 3], [4, 6, 0], [4, 10, 11, 20], [3, 8, 2, 0], [3, 20], [0, 1, 7, 20]] := by
  decide +kernel

theorem witness_6_1 : WitnessOK (rimEdges (rowSites [4, 1, 1, 0, 1, 1, 0, 0, 1, 17, 0]) ++
      diskEdges [(8, 10), (4, 6), (0, 2), (3, 20), (7, 20), (11, 20)])
    [11, 10, 7, 20] [false, true, false, true]
    [[11, 10], [11, 5, 12, 6, 0, 1, 7], [11, 20], [10, 8, 2, 7], [10, 4, 9, 3, 20], [7, 20]] := by
  decide +kernel

/-- All rows except the first one are excluded. -/
theorem rows_excluded : ∀ S ∈ splitSolutions, S = [2, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0] ∨
    RowExcluded S := by
  simp only [splitSolutions, List.forall_mem_cons]
  refine ⟨Or.inl trivial, Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_, by simp⟩
  · refine Or.inl ⟨[(0, 4), (1, 2), (5, 7), (9, 12)], linked_of_fastTest (by decide +kernel), ?_⟩
    exact witness_1.hasOddK4 _ false (by decide)
  · refine Or.inr ⟨[(1, 3), (5, 7), (9, 11)], 0, 4, 8, 12, 12, by decide, by decide, by decide,
      by decide, linked_of_fastTest (by decide +kernel),
      linked_of_fastTest (by decide +kernel), fun b => ?_⟩
    cases b
    · exact witness_2_0.hasOddK4 _ false (by decide)
    · exact witness_2_1.hasOddK4 _ false (by decide)
  · refine Or.inr ⟨[(1, 4), (6, 7), (10, 11)], 0, 5, 8, 9, 8, by decide, by decide, by decide,
      by decide, linked_of_fastTest (by decide +kernel),
      linked_of_fastTest (by decide +kernel), fun b => ?_⟩
    cases b
    · exact witness_3_0.hasOddK4 _ false (by decide)
    · exact witness_3_1.hasOddK4 _ false (by decide)
  · refine Or.inr ⟨[(0, 10), (2, 4), (6, 7)], 1, 5, 8, 9, 8, by decide, by decide, by decide,
      by decide, linked_of_fastTest (by decide +kernel),
      linked_of_fastTest (by decide +kernel), fun b => ?_⟩
    cases b
    · exact witness_4_0.hasOddK4 _ false (by decide)
    · exact witness_4_1.hasOddK4 _ false (by decide)
  · refine Or.inr ⟨[(0, 2), (4, 5), (8, 9)], 3, 7, 10, 11, 11, by decide, by decide, by decide,
      by decide, linked_of_fastTest (by decide +kernel),
      linked_of_fastTest (by decide +kernel), fun b => ?_⟩
    cases b
    · exact witness_5_0.hasOddK4 _ false (by decide)
    · exact witness_5_1.hasOddK4 _ false (by decide)
  · refine Or.inr ⟨[(8, 10), (4, 6), (0, 2)], 3, 7, 11, 12, 12, by decide, by decide, by decide,
      by decide, linked_of_fastTest (by decide +kernel),
      linked_of_fastTest (by decide +kernel), fun b => ?_⟩
    cases b
    · exact witness_6_0.hasOddK4 _ false (by decide)
    · exact witness_6_1.hasOddK4 _ false (by decide)

/-- In the first row exactly two exterior edges have label one. They cross the pseudoline at the
crossings with numbers `0` and `2`. -/
theorem firstRow_labels :
    ((List.range 11).filter fun i => gateBit (rowCut [2, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0])
        (rowBit [2, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0]) i 10 ==
      gateBit (rowCut [2, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0])
        (rowBit [2, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0]) ((i + 5) % 11) 1).map
      (fun i => (2 * i + 10) % 11) = [0, 2] := by decide +kernel

/-- The outcome of the disk calculation: a normalized configuration is the first row, with a single
split at the site `(0, 3)`, or one of the six excluded rows. -/
theorem SplitConfiguration.outcome {cut : ℕ → ℕ → Bool} {c : ℕ → Bool}
    (h : SplitConfiguration cut c) :
    (List.range 11).map (portCode cut c) = [2, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0] ∨
      RowExcluded ((List.range 11).map (portCode cut c)) :=
  rows_excluded _ h.mem_splitSolutions

end GyarfasNearlyBipartite
