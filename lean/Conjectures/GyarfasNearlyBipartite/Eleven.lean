import Conjectures.GyarfasNearlyBipartite.Pattern
import Conjectures.GyarfasNearlyBipartite.Linkage
import Conjectures.GyarfasNearlyBipartite.SplitClauses

/-!
# The eleven-vertex circuit

The eleven ports are `0, …, 10` and the eleven exterior edges join `i` and `i + 5`. Disk connections
are edges of label zero between ports, and the center of a tripod is the vertex `20`. For bits at
the ports the label of an exterior edge is one plus the difference of the bits, and the label of a
disk connection is the difference of the bits.

The main result of this file is the dichotomy for the words of length eleven: either exactly one
exterior edge has label one, or one of the two listed disk patterns gives a subdivision of the
complete graph on four vertices whose six paths all have label one.
-/

namespace GyarfasNearlyBipartite

/-- A bit as an element of `ZMod 2`. -/
def bitZ (b : Bool) : ZMod 2 := bif b then 1 else 0

/-- Edges with label zero. -/
def diskEdges (D : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) := D.map fun e => (e.1, e.2, false)

/-- The exterior edges, with label one. -/
def exteriorEdges : List (ℕ × ℕ × Bool) := (List.range 11).map fun i => (i, (i + 5) % 11, true)

/-- A rotation or reflection of the ports, with the center fixed. -/
def moved (d : Bool) (r v : ℕ) : ℕ := bif Nat.blt v 11 then movedPort d r v else v

/-- The disk connections after a rotation or reflection. -/
def movedPairs (d : Bool) (r : ℕ) (D : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  D.map fun e => (moved d r e.1, moved d r e.2)

/-- The circuit with the given disk connections. -/
def circuitPattern (D : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) := exteriorEdges ++ diskEdges D

/-- Six listed paths between four vertices form a subdivision in the pattern, and their labels are
one when the branch vertices have the given bits. -/
def WitnessOK (E : List (ℕ × ℕ × Bool)) (t : List ℕ) (bits : List Bool) (L : List (List ℕ)) :
    Prop :=
  PatternValid E (fun i => t.getD i 0) L ∧ ∀ i j : Fin 4, i < j →
    bitZ (bits.getD i false) + bitZ (bits.getD j false) +
      Routing.weight (edgeLabel E) (L.getD (pathPlace i j) []) = 1

instance (E t bits L) : Decidable (WitnessOK E t bits L) := by unfold WitnessOK; infer_instance

theorem bitZ_xor : ∀ a b s : Bool, bitZ (a ^^ s) + bitZ (b ^^ s) = bitZ a + bitZ b := by decide

/-- A witness gives a subdivision for a word that has the prescribed bits, or the complementary
ones, at the four branch vertices. -/
theorem WitnessOK.hasOddK4 {E : List (ℕ × ℕ × Bool)} {t : List ℕ} {bits : List Bool}
    {L : List (List ℕ)} (h : WitnessOK E t bits L) (w : ℕ → Bool) (s : Bool)
    (hw : ∀ i : Fin 4, w (t.getD i 0) = (bits.getD i false ^^ s)) :
    HasOddK4 (edgeGraph E) (switched E fun v => bitZ (w v)) := by
  refine h.1.hasOddK4 _ fun i j hij => ?_
  rw [hw i, hw j, bitZ_xor]
  exact h.2 i j hij

/-! ### The two patterns for a word of length eleven -/

/-- The pairs `aj be cd fi gh`. -/
def fivePairs : List (ℕ × ℕ) := [(0, 9), (1, 4), (2, 3), (5, 8), (6, 7)]

/-- The pairs `ab ef hj` and the three arms of a tripod to `d g k`. -/
def tripodPairs : List (ℕ × ℕ) := [(0, 1), (4, 5), (7, 9), (3, 20), (6, 20), (10, 20)]

/-- The paths between `c e g j` in the first pattern. -/
def pathsCEGJ : List (List ℕ) :=
  [[2, 8, 5, 10, 4], [2, 7, 6], [2, 3, 9], [4, 1, 6], [4, 9], [6, 0, 9]]

/-- The paths between `d e h j` in the first pattern. -/
def pathsDEHJ : List (List ℕ) :=
  [[3, 8, 5, 10, 4], [3, 2, 7], [3, 9], [4, 1, 7], [4, 9], [7, 6, 0, 9]]

/-- The paths between `b f j z` in the second pattern. -/
def pathsBFJZ : List (List ℕ) :=
  [[1, 0, 5], [1, 7, 9], [1, 6, 20], [5, 4, 9], [5, 10, 20], [9, 3, 20]]

/-- The paths between `a e h z` in the second pattern. -/
def pathsAEHZ : List (List ℕ) :=
  [[0, 5, 4], [0, 1, 7], [0, 6, 20], [4, 9, 7], [4, 10, 20], [7, 2, 8, 3, 20]]

theorem fivePairs_witness : ∀ (d : Bool), ∀ r < 11,
    WitnessOK (circuitPattern (movedPairs d r fivePairs))
      ([2, 4, 6, 9].map (moved d r)) [false, false, false, false] (pathsCEGJ.map (List.map (moved d r))) ∧
    WitnessOK (circuitPattern (movedPairs d r fivePairs))
      ([3, 4, 7, 9].map (moved d r)) [false, false, false, false] (pathsDEHJ.map (List.map (moved d r))) := by
  decide +kernel

theorem tripodPairs_witness : ∀ (d : Bool), ∀ r < 11,
    WitnessOK (circuitPattern (movedPairs d r tripodPairs))
      ([1, 5, 9, 20].map (moved d r)) [false, false, false, false]
      (pathsBFJZ.map (List.map (moved d r))) ∧
    WitnessOK (circuitPattern (movedPairs d r tripodPairs))
      ([0, 4, 7, 20].map (moved d r)) [false, false, false, false]
      (pathsAEHZ.map (List.map (moved d r))) := by
  decide +kernel

/-- The five pairs, and the pairs of the second pattern with either diagonal `cg` or `dk` of the
four ports `c d g k`, satisfy the interval inequalities in the disk without splits. -/
theorem eleven_linked : ∀ (d : Bool), ∀ r < 11, Linked [] (movedPairs d r fivePairs) ∧
    Linked [] (movedPairs d r [(0, 1), (4, 5), (7, 9), (2, 6)]) ∧
    Linked [] (movedPairs d r [(0, 1), (4, 5), (7, 9), (3, 10)]) := by
  have h : ∀ (d : Bool), ∀ r < 11, (linkedTest [] (movedPairs d r fivePairs) &&
      linkedTest [] (movedPairs d r [(0, 1), (4, 5), (7, 9), (2, 6)]) &&
      linkedTest [] (movedPairs d r [(0, 1), (4, 5), (7, 9), (3, 10)])) = true := by decide +kernel
  intro d r hr
  have := h d r hr
  rw [Bool.and_eq_true, Bool.and_eq_true] at this
  exact ⟨linked_of_linkedTest this.1.1, linked_of_linkedTest this.1.2, linked_of_linkedTest this.2⟩

/-- Are the bits of `n` at the ports `l` equal, after a rotation or reflection? -/
def constantOn (n : ℕ) (d : Bool) (r : ℕ) (l : List ℕ) (b : Bool) : Bool :=
  l.all fun v => n.testBit (movedPort d r v) == b

/-- The finite case analysis for the words, which are the numbers below `2 ^ 11`. -/
def wordCheck (n : ℕ) : Bool :=
  Nat.beq ((List.range 11).countP fun i => n.testBit i == n.testBit ((i + 5) % 11)) 1 ||
    [false, true].any fun d => (List.range 11).any fun r => [false, true].any fun b =>
      constantOn n d r [2, 4, 6, 9] b || constantOn n d r [3, 4, 7, 9] b ||
        (constantOn n d r [1, 5, 9] b && constantOn n d r [0, 4, 7] (!b))

theorem wordCheck_all : (List.range 2048).all wordCheck = true := by decide +kernel

/-- The number whose bits are the first `m` bits of `w`. -/
def wordCode (w : ℕ → Bool) (m : ℕ) : ℕ := maskOf w m

theorem wordCode_lt (w : ℕ → Bool) (m : ℕ) : wordCode w m < 2 ^ m :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [wordCode, testBit_maskOf, decide_eq_false (by omega), Bool.false_and]

/-- The dichotomy for eleven bits. Either exactly one exterior edge has label one, or after a
rotation or reflection the five pairs or the three pairs with the tripod, together with the exterior
edges, contain a subdivision of the complete graph on four vertices with six paths of label one. In
the second pattern this holds for either bit at the center of the tripod. -/
theorem eleven_dichotomy (w : ℕ → Bool) :
    ((List.range 11).countP fun i => w i == w ((i + 5) % 11)) = 1 ∨
      ∃ d : Bool, ∃ r < 11,
        HasOddK4 (edgeGraph (circuitPattern (movedPairs d r fivePairs)))
          (switched (circuitPattern (movedPairs d r fivePairs)) fun v => bitZ (w v)) ∨
        ∀ b : Bool, HasOddK4 (edgeGraph (circuitPattern (movedPairs d r tripodPairs)))
          (switched (circuitPattern (movedPairs d r tripodPairs)) fun v =>
            bitZ (if v = 20 then b else w v)) := by
  have hbit : ∀ i < 11, (wordCode w 11).testBit i = w i := fun i hi => by
    rw [wordCode, testBit_maskOf, decide_eq_true hi, Bool.true_and]
  have h := List.all_eq_true.1 wordCheck_all (wordCode w 11)
    (List.mem_range.2 (wordCode_lt w 11))
  have hmove : ∀ d r v, movedPort d r v < 11 := fun d r v => by
    unfold movedPort; split <;> exact Nat.mod_lt _ (by omega)
  have hconst : ∀ d r l b, constantOn (wordCode w 11) d r l b = true →
      ∀ v ∈ l, w (movedPort d r v) = b := fun d r l b hc v hv => by
    have := List.all_eq_true.1 hc v hv
    rwa [hbit _ (hmove d r v), beq_iff_eq] at this
  rw [wordCheck, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h
  · left
    rw [← h]
    refine List.countP_congr fun i hi => ?_
    rw [hbit i (List.mem_range.1 hi), hbit _ (Nat.mod_lt _ (by omega))]
  right
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨d, -, r, hr, b, -, h⟩ := h
  have hr := List.mem_range.1 hr
  refine ⟨d, r, hr, ?_⟩
  rcases h with (h | h) | h
  · refine Or.inl ((fivePairs_witness d r hr).1.hasOddK4 w b fun i => ?_)
    have := hconst d r _ b h
    simp only [List.forall_mem_cons] at this
    obtain ⟨h1, h2, h3, h4, -⟩ := this
    fin_cases i <;> simpa [moved]
  · refine Or.inl ((fivePairs_witness d r hr).2.hasOddK4 w b fun i => ?_)
    have := hconst d r _ b h
    simp only [List.forall_mem_cons] at this
    obtain ⟨h1, h2, h3, h4, -⟩ := this
    fin_cases i <;> simpa [moved]
  · refine Or.inr fun a => ?_
    have hne : ∀ v, movedPort d r v ≠ 20 := fun v => by have := hmove d r v; omega
    have g1 := hconst d r _ b h.1
    have g2 := hconst d r _ (!b) h.2
    simp only [List.forall_mem_cons] at g1 g2
    obtain ⟨h1, h2, h3, -⟩ := g1
    obtain ⟨h4, h5, h6, -⟩ := g2
    by_cases ha : a = b
    · refine (tripodPairs_witness d r hr).1.hasOddK4 _ b fun i => ?_
      fin_cases i <;> simp [moved, hne, h1, h2, h3, ha]
    · have ha : a = !b := by revert ha; cases a <;> cases b <;> decide
      refine (tripodPairs_witness d r hr).2.hasOddK4 _ (!b) fun i => ?_
      fin_cases i <;> simp [moved, hne, h4, h5, h6, ha]

end GyarfasNearlyBipartite
