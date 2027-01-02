import Conjectures.GyarfasNearlyBipartite.SplitWalkA
import Conjectures.GyarfasNearlyBipartite.SplitWalkB
import Conjectures.GyarfasNearlyBipartite.SplitWalkC
import Conjectures.GyarfasNearlyBipartite.SplitWalkD
import Conjectures.GyarfasNearlyBipartite.SplitWalkE

/-!
# The seven split configurations

The configurations of sites and bits that satisfy the necessary conditions of the disk calculation,
with a split at `(0, 3)` or `(0, 5)` and bit zero at gate `10` of port `0`, are exactly seven.
-/

namespace GyarfasNearlyBipartite

/-- The codes at the ports `0` and `1` that are left by the constraints at these two ports. -/
def splitPrefixes : List (ℕ × ℕ) :=
  [(2, 0), (2, 1), (4, 0), (4, 1), (4, 2), (4, 3), (6, 0), (6, 1), (10, 0), (10, 1), (12, 0),
   (12, 1), (12, 2), (12, 3), (14, 0), (14, 1), (18, 0), (18, 1), (20, 0), (20, 1), (20, 2),
   (20, 3), (22, 0), (22, 1), (26, 0), (26, 1), (28, 0), (28, 1), (28, 2), (28, 3), (30, 0),
   (30, 1)]

set_option synthInstance.maxSize 1000 in
theorem splitPrefixes_complete : ∀ v < 32, ∀ w < 32,
    (allowed 0 (splitLevels.getD 0 [])).testBit v = true →
    (allowed (2 ^ v) (splitLevels.getD 1 [])).testBit w = true → (v, w) ∈ splitPrefixes := by
  decide +kernel

theorem splitWalk_prefixes : ∀ x ∈ splitPrefixes,
    splitWalk (splitLevels.drop 2) 2 (2 ^ x.1 ||| 2 ^ (32 + x.2)) = true := by
  simp only [splitPrefixes, List.forall_mem_cons]
  exact ⟨splitWalk_2_0, splitWalk_2_1, splitWalk_4_0, splitWalk_4_1, splitWalk_4_2, splitWalk_4_3,
    splitWalk_6_0, splitWalk_6_1, splitWalk_10_0, splitWalk_10_1, splitWalk_12_0,
    splitWalk_12_1, splitWalk_12_2, splitWalk_12_3, splitWalk_14_0, splitWalk_14_1,
    splitWalk_18_0, splitWalk_18_1, splitWalk_20_0, splitWalk_20_1, splitWalk_20_2,
    splitWalk_20_3, splitWalk_22_0, splitWalk_22_1, splitWalk_26_0, splitWalk_26_1,
    splitWalk_28_0, splitWalk_28_1, splitWalk_28_2, splitWalk_28_3, splitWalk_30_0,
    splitWalk_30_1, by simp⟩

/-- The codes of a configuration satisfy the evaluated constraints. -/
theorem SplitConfiguration.level {cut : ℕ → ℕ → Bool} {c : ℕ → Bool}
    (h : SplitConfiguration cut c) {n : ℕ} (hn : n < 11) :
    ∀ e ∈ splitLevels.getD n [], packed (fun p => portCode cut c (portAt p)) n &&& e.1 = 0 →
      e.2.testBit (portCode cut c (portAt n)) = false := by
  intro e he h0
  rw [levels_eq n hn] at he
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 he
  have hok := tags_ok
  rw [List.all_eq_true] at hok
  have hok := hok n (List.mem_range.2 hn)
  rw [List.all_eq_true] at hok
  have hok := hok T hT
  rw [clauseOK, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hT, hall, hlen⟩ := hok
  have hall : ∀ e ∈ clauseOf T, e.1 < 11 ∧ position e.1 ≤ n := by
    intro e he
    have := hall e he
    rwa [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this
  obtain ⟨e, he, hfalse⟩ := clause_holds h T hT
  have hport := portAt_position e.1 (hall e he).1
  rcases Nat.lt_or_eq_of_le (hall e he).2 with hlt | heq
  · have := earlierPart_testBit (fun p => portCode cut c (portAt p)) (fun _ => portCode_lt ..) n
      (clauseOf T) (fun e he => (hall e he).2) h0 e he hlt
    rw [hport, hfalse] at this
    exact absurd this (by simp)
  · rw [lastPart_eq n (clauseOf T) hlen e he heq, ← heq, hport]
    exact hfalse

/-- The codes of a configuration at the ports `0, …, 10` form one of the seven listed rows. -/
theorem SplitConfiguration.mem_splitSolutions {cut : ℕ → ℕ → Bool} {c : ℕ → Bool}
    (h : SplitConfiguration cut c) :
    (List.range 11).map (portCode cut c) ∈ splitSolutions := by
  have hlt : ∀ n, portCode cut c (portAt n) < 32 := fun _ => portCode_lt ..
  have h0 := allowed_sound _ _ (hlt 0) _ (h.level (n := 0) (by omega))
  have h1 := allowed_sound _ _ (hlt 1) _ (h.level (n := 1) (by omega))
  have hpre := splitPrefixes_complete _ (hlt 0) _ (hlt 1) h0 (by simpa [packed] using h1)
  have hwalk := splitWalk_prefixes _ hpre
  have hlen : (splitLevels.drop 2).length = 9 := by rw [List.length_drop, splitLevels_length]
  have hmem := splitWalk_sound (fun p => portCode cut c (portAt p)) hlt (splitLevels.drop 2) 2
    (fun i hi e he => by
      rw [hlen] at hi
      refine h.level (n := 2 + i) (by omega) e ?_
      rwa [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD] at he)
    (by simpa [packed] using hwalk)
  rw [hlen, packedSolutions_eq, List.mem_map] at hmem
  obtain ⟨S, hS, hEq⟩ := hmem
  have hrange : ∀ S ∈ splitSolutions, S.length = 11 ∧ ∀ n, S.getD n 0 < 32 := by
    intro S hS
    have hb : ∀ S ∈ splitSolutions, S.length = 11 ∧ ∀ x ∈ S, x < 32 := by decide
    refine ⟨(hb S hS).1, fun n => ?_⟩
    rw [List.getD_eq_getElem?_getD]
    cases hx : S[n]? with
    | none => simp
    | some x => exact (hb S hS).2 x (List.mem_of_getElem? hx)
  have hinj := packed_injective (fun n => (hrange S hS).2 (portAt n)) hlt hEq
  have : S = (List.range 11).map (portCode cut c) := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < 11
    · have hp : position i < 11 := by revert i; decide
      have h1 := hinj (position i) hp
      simp only [portAt_position i hi] at h1
      have hiS : i < S.length := by rw [(hrange S hS).1]; exact hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS, Option.getD_some] at h1
      rw [List.getElem?_eq_getElem hiS, h1]
      simp [hi]
    · rw [List.getElem?_eq_none (by rw [(hrange S hS).1]; omega),
        List.getElem?_eq_none (by simp; omega)]
  exact this ▸ hS

/-! ### All seven rows occur -/

/-- The sites given by a row of codes. -/
def rowCut (S : List ℕ) (i t : ℕ) : Bool := (S.getD i 0).testBit (t + 1)

/-- The bits at gate `10` given by a row of codes. -/
def rowBit (S : List ℕ) (i : ℕ) : Bool := (S.getD i 0).testBit 0

set_option synthInstance.maxSize 1000 in
theorem splitSolutions_pair : ∀ S ∈ splitSolutions, ∀ i < 11, ∀ t < 4, ∀ i' < 11, ∀ t' < 4,
    (!(rowCut S i t && rowCut S i' t') || (Nat.beq i i' && Nat.beq t t') ||
      pairOK (i, 2 * t + 3) (i', 2 * t' + 3)) = true := by decide +kernel

theorem splitSolutions_partner : ∀ S ∈ splitSolutions, ∀ i < 11, ∀ t < 4, rowCut S i t = true →
    gateBit (rowCut S) (rowBit S) ((i + 55 - 5 * (2 * t + 3)) % 11) 10 =
      gateBit (rowCut S) (rowBit S) (((i + 55 - 5 * (2 * t + 3)) % 11 + 5) % 11) 1 := by
  decide +kernel

theorem splitSolutions_test : ∀ S ∈ splitSolutions, ∀ T ∈ gateTests, ∀ d : Bool, ∀ r < 11,
    ∀ s : Bool, ¬∀ e ∈ T, gateBit (rowCut S) (rowBit S) (movedPort d r e.1)
      (movedGate d e.2.1) = (e.2.2 ^^ s) := by decide +kernel

/-- Each of the seven rows satisfies all the conditions. -/
theorem splitConfiguration_of_mem {S : List ℕ} (hS : S ∈ splitSolutions) :
    SplitConfiguration (rowCut S) (rowBit S) where
  pair i hi t ht i' hi' t' ht' hne h1 h2 := by
    have := splitSolutions_pair S hS i hi t ht i' hi' t' ht'
    rw [h1, h2, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      Nat.beq_eq, Nat.beq_eq] at this
    exact this.resolve_left fun h => hne (Prod.ext h.1 h.2)
  partner := splitSolutions_partner S hS
  test := splitSolutions_test S hS
  site := by revert S; decide
  bit := by revert S; decide

end GyarfasNearlyBipartite
