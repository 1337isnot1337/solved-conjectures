import Conjectures.GyarfasNearlyBipartite.Eleven

/-!
# The path lists of the six tests at specified gates

A circuit word with one of the patterns in `gateTests` gives a subdivision of the complete graph on
four vertices with six paths of label one, as soon as the disk pairs of the test are available.
-/

namespace GyarfasNearlyBipartite

/-- The disk pairs of the six tests, in the order of `gateTests`. -/
def gatePairs : List (List (ℕ × ℕ)) :=
  [[(0, 8), (1, 3), (5, 7)],
   [(0, 8), (1, 3), (5, 7)],
   [(0, 9), (1, 4), (2, 3), (5, 8), (6, 7)],
   [(0, 8), (1, 4), (2, 3), (5, 7)],
   [(0, 8), (1, 3), (5, 7)],
   [(0, 9), (1, 4), (2, 3), (5, 8), (6, 7)]]

/-- The paths of the six tests. -/
def gatePaths : List (List (List ℕ)) :=
  [[[1, 3], [1, 7], [1, 6, 0, 8], [3, 9, 4, 10, 5, 7], [3, 8], [7, 2, 8]],
   [[0, 6, 1, 3], [0, 5], [0, 8], [3, 9, 4, 10, 5], [3, 8], [5, 7, 2, 8]],
   [[2, 8, 5, 10, 4], [2, 7, 6], [2, 3, 9], [4, 1, 6], [4, 9], [6, 0, 9]],
   [[0, 8, 2], [0, 6, 1, 4], [0, 5], [2, 3, 9, 4], [2, 7, 5], [4, 10, 5]],
   [[0, 6, 1, 3], [0, 5], [0, 8], [3, 9, 4, 10, 5], [3, 8], [5, 7, 2, 8]],
   [[3, 8, 5, 10, 4], [3, 2, 7], [3, 9], [4, 1, 7], [4, 9], [7, 6, 0, 9]]]

/-- The path lists of test `q` are valid, for all rotations and one choice of reflection. -/
def GateCheck (q : ℕ) (d : Bool) : Prop := ∀ r < 11,
    WitnessOK (circuitPattern (movedPairs d r (gatePairs.getD q [])))
      ((gateTests.getD q []).map fun e => moved d r e.1) ((gateTests.getD q []).map fun e => e.2.2)
      ((gatePaths.getD q []).map (List.map (moved d r)))

instance (q d) : Decidable (GateCheck q d) := by unfold GateCheck; infer_instance

theorem gateCheck_0_false : GateCheck 0 false := by decide +kernel

theorem gateCheck_0_true : GateCheck 0 true := by decide +kernel

theorem gateCheck_1_false : GateCheck 1 false := by decide +kernel

theorem gateCheck_1_true : GateCheck 1 true := by decide +kernel

theorem gateCheck_2_false : GateCheck 2 false := by decide +kernel

theorem gateCheck_2_true : GateCheck 2 true := by decide +kernel

theorem gateCheck_3_false : GateCheck 3 false := by decide +kernel

theorem gateCheck_3_true : GateCheck 3 true := by decide +kernel

theorem gateCheck_4_false : GateCheck 4 false := by decide +kernel

theorem gateCheck_4_true : GateCheck 4 true := by decide +kernel

theorem gateCheck_5_false : GateCheck 5 false := by decide +kernel

theorem gateCheck_5_true : GateCheck 5 true := by decide +kernel

theorem gatePaths_witness : ∀ q < 6, ∀ d : Bool, GateCheck q d := by
  intro q hq d
  match q, d with
  | 0, false => exact gateCheck_0_false
  | 0, true => exact gateCheck_0_true
  | 1, false => exact gateCheck_1_false
  | 1, true => exact gateCheck_1_true
  | 2, false => exact gateCheck_2_false
  | 2, true => exact gateCheck_2_true
  | 3, false => exact gateCheck_3_false
  | 3, true => exact gateCheck_3_true
  | 4, false => exact gateCheck_4_false
  | 4, true => exact gateCheck_4_true
  | 5, false => exact gateCheck_5_false
  | 5, true => exact gateCheck_5_true
  | n + 6, _ => omega

/-- A word of eleven bits that has the bits of one of the tests at its four branch ports, up to
rotation, reflection and complement, gives a subdivision in the circuit with the disk pairs of the
test. This is the reason for the condition `SplitConfiguration.test`. -/
theorem gateTest_hasOddK4 {q : ℕ} (hq : q < 6) (d : Bool) {r : ℕ} (hr : r < 11) (s : Bool)
    (w : ℕ → Bool) (hw : ∀ e ∈ gateTests.getD q [], w (movedPort d r e.1) = (e.2.2 ^^ s)) :
    HasOddK4 (edgeGraph (circuitPattern (movedPairs d r (gatePairs.getD q []))))
      (switched (circuitPattern (movedPairs d r (gatePairs.getD q []))) fun v => bitZ (w v)) := by
  refine (gatePaths_witness q hq d r hr).hasOddK4 w s fun i => ?_
  have hlen : ∀ q < 6, (gateTests.getD q []).length = 4 ∧ ∀ e ∈ gateTests.getD q [], e.1 < 11 := by
    decide
  have hi : (i : ℕ) < (gateTests.getD q []).length := by rw [(hlen q hq).1]; exact i.2
  have hmem := List.getElem_mem hi
  have h1 := (hlen q hq).2 _ hmem
  have h2 := hw _ hmem
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h1 h2 hi ⊢
  rw [List.getElem?_eq_getElem hi]
  simpa [moved, h1] using h2

end GyarfasNearlyBipartite
