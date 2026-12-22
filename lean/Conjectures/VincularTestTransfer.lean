-- NSXSHINOBI with Codex, solved-conjectures #1268 (MIT).
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality/TestTransfer.lean
-- Lean 4.35 port. Finite tests use only kernel reduction.

import Conjectures.VincularConstruction
import Conjectures.VincularTest
import Mathlib.Data.List.Sort

open Finset BigOperators

namespace VincularIntegrality

private theorem getD_at {xs : List Nat} {i d : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
def tester (world : Fin 64) (i : Fin 29) : Nat := testerValue world i

/-- All possible values at a position determine that position even before
the six bits are known. Checking the inverse avoids all ordered pairs. -/
private def recover (v : Nat) : Nat :=
  [0,28,27,26,25,24,21,19,18,17,16,13,11,10,9,8,5,3,2,1,0,6,
    7,0,0,4,6,7,0,14,15,0,0,12,14,15,0,22,23,0,0,20,22,23].getD v 29

private theorem recover_tester : ∀ (w : Fin 64) (i : Fin 29), recover (tester w i) = i.val := by
  decide +kernel

theorem tester_injective (w : Fin 64) : Function.Injective (tester w) := by
  intro i j h
  apply Fin.ext
  rw [← recover_tester w i, h, recover_tester]

def testerCore : Core 29 where
  starts i := ⟨8 * i.val, by omega⟩
  space0 := by decide
  space1 := by decide
  space2 := by decide
  last := by decide

private theorem fixed_core : ∀ (w : Fin 64) (i : Fin 23),
    tester w (coreAt testerCore i) = tester 0 (coreAt testerCore i) := by decide +kernel

theorem tester_core_order (w : Fin 64) : coreOrder (tester w) testerCore := by
  have base : coreOrder (tester 0) testerCore := by decide +kernel
  intro i j
  rw [fixed_core w i, fixed_core w j]
  exact base i j

theorem tester_core_bits : ∀ w : Fin 64, coreWorld (tester w) testerCore = w := by decide +kernel

/-- The 29-letter test has three spare positions beyond the marker and fillers.
    Subtracting the minimum block starts leaves four offsets in [0, 3]. -/
def shiftedAt (shifts : Fin 4 → Fin 4) (i : Fin 23) : Nat :=
  7 * (i.val / 6) + (shifts ⟨i.val / 6, by omega⟩).val + i.val % 6

/-- Six comparisons suffice to fix the four offsets. The last group is
compared to the known first group. Each table handles just one offset. -/
private theorem first_offset : ∀ (w : Fin 64) (x : Fin 4),
    testerValue w (0 + x.val + 5) < testerValue w (0 + x.val + 1) →
    testerValue w (0 + x.val + 3) < testerValue w (0 + x.val + 2) → x = 0 := by
  decide +kernel

private theorem second_offset : ∀ (w : Fin 64) (x : Fin 4),
    testerValue w (7 + x.val + 5) < testerValue w (7 + x.val + 1) → x = 1 := by
  decide +kernel

private theorem third_offset : ∀ (w : Fin 64) (x : Fin 4),
    testerValue w (14 + x.val + 3) < testerValue w (14 + x.val + 4) → x = 2 := by
  decide +kernel

private theorem last_offset : ∀ (w : Fin 64) (x : Fin 4),
    testerValue w (21 + x.val + 1) < testerValue w 5 →
    testerValue w (21 + x.val + 0) < testerValue w 5 → x = 3 := by
  decide +kernel

private theorem unique_shift_table (w : Fin 64) (shifts : Fin 4 → Fin 4)
    (h : ∀ i j : Fin 23, (testerValue w (shiftedAt shifts i) < testerValue w (shiftedAt shifts j)) ↔
      coreReference i < coreReference j) : shifts = id := by
  have h0 := first_offset w (shifts 0) ((h 5 1).mpr (by decide)) ((h 3 2).mpr (by decide))
  have h5 : shiftedAt shifts 5 = 5 := by
    change 0 + (shifts 0).val + 5 = 5
    rw [h0]
    rfl
  funext g
  fin_cases g
  · exact h0
  · exact second_offset w (shifts 1) ((h 11 7).mpr (by decide))
  · exact third_offset w (shifts 2) ((h 15 16).mpr (by decide))
  · exact last_offset w (shifts 3) (h5 ▸ (h 19 5).mpr (by decide))
      (h5 ▸ (h 18 5).mpr (by decide))

theorem tester_core_unique (w : Fin 64) (c : Core 29) (h : coreOrder (tester w) c) :
    c = testerCore := by
  have h0 := c.space0
  have h1 := c.space1
  have h2 := c.space2
  have h3 := c.last
  have bounds (g : Fin 4) : 7 * g.val ≤ (c.starts g).val ∧ (c.starts g).val ≤ 7*g.val+3 := by
    fin_cases g
    · change 0 ≤ (c.starts 0).val ∧ (c.starts 0).val ≤ 3; omega
    · change 7 ≤ (c.starts 1).val ∧ (c.starts 1).val ≤ 10; omega
    · change 14 ≤ (c.starts 2).val ∧ (c.starts 2).val ≤ 17; omega
    · change 21 ≤ (c.starts 3).val ∧ (c.starts 3).val ≤ 24; omega
  let shifts (g : Fin 4) : Fin 4 := ⟨(c.starts g).val - 7 * g.val, by
    have := (bounds g).2
    omega⟩
  have hs (g : Fin 4) : 7 * g.val + (shifts g).val = (c.starts g).val := by
    have := (bounds g).1
    change 7 * g.val + ((c.starts g).val - 7 * g.val) = (c.starts g).val
    omega
  have hp (i : Fin 23) : shiftedAt shifts i = (coreAt c i).val := by
    exact congrArg (fun x => x + i.val % 6) (hs ⟨i.val / 6, by omega⟩)
  have heq := unique_shift_table w shifts (by
    intro i j
    rw [hp, hp]
    exact h i j)
  apply Core.eq_of_starts
  funext g
  apply Fin.ext
  have hsg := hs g
  rw [heq] at hsg
  change 7 * g.val + g.val = (c.starts g).val at hsg
  change (c.starts g).val = 8 * g.val
  omega

theorem statistic_on_tester (w : Fin 64) : statistic 29 (tester w) = target w := by
  classical
  unfold statistic
  rw [Finset.sum_eq_single testerCore]
  · simp [tester_core_order, tester_core_bits]
  · intro c _ hc
    have hno : ¬ coreOrder (tester w) c := fun h => hc (tester_core_unique w c h)
    simp [hno]
  · simp

def sideAt (s : Fin 8) (i : Fin 26) : Fin 29 :=
  ⟨(fillIndices s).getD i.val 0, by
    revert s i
    decide⟩

theorem side_ordered : ∀ s : Fin 8, StrictMono (sideAt s) := by decide +kernel

def sidePlacement (s : Fin 8) : Placement 29 26 := ⟨sideAt s, side_ordered s⟩

theorem sidePlacement_injective : Function.Injective sidePlacement := by
  have h : ∀ s t : Fin 8,
      (∀ i : Fin 26, sideAt s i = sideAt t i) → s = t := by decide +kernel
  intro s t e
  exact h s t (fun i => congrArg (fun p : Placement 29 26 => p.atPos i) e)

def lowCoreIndex (i : Fin 20) : Fin 23 :=
  ⟨i.val + min 3 (i.val / 5) + (if i.val / 5 < 3 ∧ i.val % 5 = 4 then 1 else 0), by
    split <;> omega⟩

def lowAt (i : Fin 20) : Fin 26 := coreAt Core.canonical (lowCoreIndex i)

theorem lowAt_mono : StrictMono lowAt := by decide +kernel

private theorem tester_bound : ∀ (w : Fin 64) (i : Fin 29), testerValue w i < 100 := by
  decide +kernel

private theorem low_core_dec : ∀ (i j : Fin 20), i < j →
    coreReference (lowCoreIndex j) < coreReference (lowCoreIndex i) := by decide +kernel

theorem mono_indices_sublist {m n : Nat} (f : Fin m → Fin n) (hf : StrictMono f) :
    (List.ofFn (fun i => (f i).val)).Sublist (List.range n) := by
  let ps : List Nat := List.ofFn (fun i => (f i).val)
  have hpair : ps.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa [ps] using hf (show (⟨i, by simpa [ps] using hi⟩ : Fin m) <
      ⟨j, by simpa [ps] using hj⟩ from hij)
  have hsubperm : ps.Subperm (List.range n) := by
    apply List.subperm_of_subset hpair.nodup
    intro a ha
    simp only [ps, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact List.mem_range.mpr (f i).isLt
  exact List.sublist_of_subperm_of_pairwise hsubperm hpair List.pairwise_lt_range

/-- The twenty decreasing letters of any marker must use the designated low positions. -/
theorem low_projection_eq (w : Fin 64) (p : Placement 29 26)
    (hp : coreOrder (tester w ∘ p.atPos) Core.canonical) :
    ∀ i : Fin 20, (p.atPos (lowAt i)).val = lowIndices.getD i.val 0 := by
  let picked (i : Fin 20) := p.atPos (lowAt i)
  let ls : List Nat := List.ofFn (fun i => (picked i).val)
  have hsub := mono_indices_sublist picked (p.ordered.comp lowAt_mono)
  have hlen : ls.length = 20 := by simp [ls]
  have hup : ∀ a ∈ ls, testerValue w a < 100 := by
    intro a ha
    simp only [ls, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact tester_bound w (picked i)
  have hdesc : ls.Pairwise (fun a b => testerValue w b < testerValue w a) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    let I : Fin 20 := ⟨i, by simpa [ls] using hi⟩
    let J : Fin 20 := ⟨j, by simpa [ls] using hj⟩
    have ht := (hp (lowCoreIndex J) (lowCoreIndex I)).mpr (low_core_dec I J hij)
    change testerValue w ((List.ofFn (fun i => (picked i).val))[j]) <
      testerValue w ((List.ofFn (fun i => (picked i).val))[i])
    simpa only [List.getElem_ofFn, Function.comp_apply, tester, picked, lowAt, I, J] using ht
  have hm := mem_decSubseq hsub hlen hup hdesc
  change ls ∈ decSubseq (testerValue w) 100 20 testerIndices at hm
  rw [tester_dec20] at hm
  have he : ls = lowIndices := List.mem_singleton.mp hm
  intro i
  rw [← he, getD_at (show i.val < ls.length by rw [hlen]; exact i.isLt)]
  simp only [ls, List.getElem_ofFn, picked]

private lemma side_low : ∀ (s : Fin 8) (i : Fin 20),
    (sideAt s (lowAt i)).val = lowIndices.getD i.val 0 := by decide +kernel

private lemma fillers : ∀ a b c : Fin 2, ∃ s : Fin 8,
    (sideAt s 6).val = 6 + a.val ∧ (sideAt s 13).val = 14 + b.val ∧
    (sideAt s 20).val = 22 + c.val := by decide +kernel

/-- The twenty decreasing entries pin down their neighbors. Only the
three gaps of width two leave a choice, so there are just eight sides. -/
theorem positive_selection (w : Fin 64) (p : Placement 29 26)
    (hp : 0 < statistic 26 (tester w ∘ p.atPos)) :
    ∃ s : Fin 8, p = sidePlacement s := by
  obtain ⟨c, hc⟩ := statistic_pos_core hp
  rw [Core.canonical_unique c] at hc
  have hl := low_projection_eq w p hc
  let f := fun i => (p.atPos i).val
  have lt (i j : Fin 26) (h : i < j) : f i < f j := p.ordered h
  have pos3 : f 3 = 3 := hl 3
  have pos5 : f 5 = 5 := hl 4
  have h4 : f 4 = 4 := by
    have := lt 3 4 (by decide)
    have := lt 4 5 (by decide)
    omega
  have pos7 : f 7 = 8 := hl 5
  have h6 : 6 ≤ f 6 ∧ f 6 < 8 := by
    have := lt 5 6 (by decide)
    have := lt 6 7 (by decide)
    omega
  have pos10 : f 10 = 11 := hl 8
  have pos12 : f 12 = 13 := hl 9
  have h11 : f 11 = 12 := by
    have := lt 10 11 (by decide)
    have := lt 11 12 (by decide)
    omega
  have pos14 : f 14 = 16 := hl 10
  have h13 : 14 ≤ f 13 ∧ f 13 < 16 := by
    have := lt 12 13 (by decide)
    have := lt 13 14 (by decide)
    omega
  have pos17 : f 17 = 19 := hl 13
  have pos19 : f 19 = 21 := hl 14
  have h18 : f 18 = 20 := by
    have := lt 17 18 (by decide)
    have := lt 18 19 (by decide)
    omega
  have pos21 : f 21 = 24 := hl 15
  have h20 : 22 ≤ f 20 ∧ f 20 < 24 := by
    have := lt 19 20 (by decide)
    have := lt 20 21 (by decide)
    omega
  obtain ⟨s, a, b, d⟩ := fillers ⟨f 6 - 6, by omega⟩ ⟨f 13 - 14, by omega⟩
    ⟨f 20 - 22, by omega⟩
  have equal : ∀ i, f i = (sideAt s i).val := by
    intro i
    have base (j : Fin 20) : f (lowAt j) = (sideAt s (lowAt j)).val :=
      (hl j).trans (side_low s j).symm
    have fixed : ∀ t : Fin 8, (sideAt t 4).val = 4 ∧ (sideAt t 11).val = 12 ∧
        (sideAt t 18).val = 20 := by decide +kernel
    obtain ⟨x, y, z⟩ := fixed s
    dsimp only at a b d
    fin_cases i
    · exact base 0
    · exact base 1
    · exact base 2
    · exact base 3
    · exact h4.trans x.symm
    · exact base 4
    · change f 6 = (sideAt s 6).val; omega
    · exact base 5
    · exact base 6
    · exact base 7
    · exact base 8
    · exact h11.trans y.symm
    · exact base 9
    · change f 13 = (sideAt s 13).val; omega
    · exact base 10
    · exact base 11
    · exact base 12
    · exact base 13
    · exact h18.trans z.symm
    · exact base 14
    · change f 20 = (sideAt s 20).val; omega
    · exact base 15
    · exact base 16
    · exact base 17
    · exact base 18
    · exact base 19
  have he : p.atPos = (sidePlacement s).atPos := funext fun i => Fin.ext (equal i)
  refine ⟨s, ?_⟩
  cases p
  unfold sidePlacement at *
  congr

private def chosenWorld (s : Fin 8) (w : Fin 64) : Fin 64 :=
  ⟨pickedWorld (columnOf s w) s, by
    revert s w
    decide⟩

private theorem values_chosen : ∀ (s : Fin 8) (w : Fin 64) (i : Fin 26),
    tester w ((sidePlacement s).atPos i) = tester (chosenWorld s w) ((sidePlacement s).atPos i) := by
  intro s
  fin_cases s <;> decide +kernel

private theorem order_chosen : ∀ (s : Fin 8) (w : Fin 64) (i j : Fin 26),
    orderType (tester w) (sidePlacement s) i j =
    orderType (tester (chosenWorld s w)) (sidePlacement s) i j := by
  intro s w i j
  unfold orderType
  simp only [values_chosen s w i, values_chosen s w j]

private theorem chosen_equal : ∀ (s : Fin 8) (w v : Fin 64),
    accepts (columnOf s v) w = true → chosenWorld s w = chosenWorld s v := by
  intro s
  fin_cases s <;> decide +kernel

private def bitOrder (s : Fin 8) (w : Fin 64) (g : Fin 3) : Bool :=
  orderType (tester w) (sidePlacement s) ⟨7*g.val+4, by omega⟩ ⟨7*g.val+6, by omega⟩

private theorem bit_order_implies_accepts : ∀ (s : Fin 8) (w v : Fin 64),
    (∀ g : Fin 3, bitOrder s w g = bitOrder s v g) →
    accepts (columnOf s v) w = true := by
  intro s
  fin_cases s <;> decide +kernel

theorem cylinder_order (s : Fin 8) (w v : Fin 64) :
    orderType (tester w) (sidePlacement s) = orderType (tester v) (sidePlacement s) ↔
      accepts (columnOf s v) w = true := by
  constructor
  · intro h
    exact bit_order_implies_accepts s w v (fun g => congrFun (congrFun h _) _)
  · intro h
    funext i j
    rw [order_chosen s w i j, order_chosen s v i j, chosen_equal s w v h]

theorem side_column_bound : ∀ (s : Fin 8) (v : Fin 64), columnOf s v < 64 := by decide

end VincularIntegrality
