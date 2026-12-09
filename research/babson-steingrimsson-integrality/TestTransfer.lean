import Construction
import Test
import Mathlib.Data.List.Sort

open Finset BigOperators

namespace VincularIntegrality

private theorem getD_at {xs : List Nat} {i d : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
def tester (world : Fin 64) (i : Fin 29) : Nat := testerValue world i

theorem tester_injective : ∀ w : Fin 64, Function.Injective (tester w) := by native_decide

def testerCore : Core 29 where
  starts i := ⟨8 * i.val, by omega⟩
  space0 := by decide
  space1 := by decide
  space2 := by decide
  last := by decide

theorem tester_core_order : ∀ w : Fin 64, coreOrder (tester w) testerCore := by native_decide

theorem tester_core_bits : ∀ w : Fin 64, coreWorld (tester w) testerCore = w := by native_decide

/-- The 29-letter test has three spare positions beyond the marker and fillers.
    Subtracting the minimum block starts leaves four offsets in [0, 3]. -/
def shiftedAt (shifts : Fin 4 → Fin 4) (i : Fin 23) : Nat :=
  7 * (i.val / 6) + (shifts ⟨i.val / 6, by omega⟩).val + i.val % 6

set_option maxHeartbeats 0 in
private theorem unique_shift_table : ∀ (w : Fin 64) (shifts : Fin 4 → Fin 4),
    (∀ i j : Fin 23, (testerValue w (shiftedAt shifts i) < testerValue w (shiftedAt shifts j)) ↔
      coreReference i < coreReference j) → shifts = id := by
  native_decide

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

theorem side_ordered : ∀ s : Fin 8, StrictMono (sideAt s) := by native_decide

def sidePlacement (s : Fin 8) : Placement 29 26 := ⟨sideAt s, side_ordered s⟩

theorem sidePlacement_injective : Function.Injective sidePlacement := by
  have h : ∀ s t : Fin 8,
      (∀ i : Fin 26, sideAt s i = sideAt t i) → s = t := by native_decide
  intro s t e
  exact h s t (fun i => congrArg (fun p : Placement 29 26 => p.atPos i) e)

theorem side_list (s : Fin 8) : List.ofFn (fun i => (sideAt s i).val) = fillIndices s := by
  revert s
  native_decide

def choosePositions (length : Nat) : List Nat → List (List Nat)
  | [] => if length = 0 then [[]] else []
  | a :: as =>
    if length = 0 then [[]]
    else if as.length + 1 < length then []
    else (choosePositions (length - 1) as).map (a :: ·) ++ choosePositions length as

theorem mem_choosePositions {xs ys : List Nat} {length : Nat}
    (hsub : ys.Sublist xs) (hlen : ys.length = length) :
    ys ∈ choosePositions length xs := by
  induction hsub generalizing length with
  | slnil => simp_all [choosePositions]
  | cons a hsub ih =>
    rename_i ys xs
    by_cases e : length = 0
    · simp_all [choosePositions]
    · have hsize := hsub.length_le
      have hbound : ¬ xs.length + 1 < length := by omega
      simp only [choosePositions, e, hbound, if_false]
      exact List.mem_append_right _ (ih hlen)
  | cons_cons a hsub ih =>
    rename_i ys xs
    have hsize := hsub.length_le
    have hlen' : ys.length + 1 = length := hlen
    have e : length ≠ 0 := by omega
    have hsize' : ¬ xs.length + 1 < length := by omega
    simp only [choosePositions, e, hsize', if_false]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨ys, ih (by omega), rfl⟩)

def lowCoreIndex (i : Fin 20) : Fin 23 :=
  ⟨i.val + min 3 (i.val / 5) + (if i.val / 5 < 3 ∧ i.val % 5 = 4 then 1 else 0), by
    split <;> omega⟩

def lowAt (i : Fin 20) : Fin 26 := coreAt Core.canonical (lowCoreIndex i)

theorem lowAt_mono : StrictMono lowAt := by native_decide

def lowProjection (ps : List Nat) : List Nat :=
  List.ofFn (fun i : Fin 20 => ps.getD (lowAt i).val 0)

private theorem tester_bound : ∀ (w : Fin 64) (i : Fin 29), testerValue w i < 100 := by
  native_decide

private theorem low_core_dec : ∀ (i j : Fin 20), i < j →
    coreReference (lowCoreIndex j) < coreReference (lowCoreIndex i) := by native_decide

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
    lowProjection (List.ofFn (fun i => (p.atPos i).val)) = lowIndices := by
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
  have he : lowProjection (List.ofFn (fun i => (p.atPos i).val)) = ls := by
    unfold lowProjection ls
    apply congrArg (fun f : Fin 20 → Nat => List.ofFn f)
    funext i
    have hi : (lowAt i).val < (List.ofFn (fun j => (p.atPos j).val)).length := by
      rw [List.length_ofFn]
      exact (lowAt i).isLt
    simp only [getD_at hi, List.getElem_ofFn, picked]
  rw [he]
  exact List.mem_singleton.mp hm

set_option maxHeartbeats 0 in
/-- A position-only check, independent of the six bits of the tester. -/
theorem support_table :
    (choosePositions 26 (List.range 29)).all (fun p => lowProjection p != lowIndices ||
      (List.finRange 8).any fun s => p == fillIndices s) = true := by native_decide

theorem positive_selection (w : Fin 64) (p : Placement 29 26)
    (hp : 0 < statistic 26 (tester w ∘ p.atPos)) :
    ∃ s : Fin 8, p = sidePlacement s := by
  obtain ⟨c, hc⟩ := statistic_pos_core hp
  rw [Core.canonical_unique c] at hc
  let ps : List Nat := List.ofFn (fun i => (p.atPos i).val)
  have hsub : ps.Sublist (List.range 29) := mono_indices_sublist p.atPos p.ordered
  have hm : ps ∈ choosePositions 26 (List.range 29) :=
    mem_choosePositions hsub (by simp [ps])
  have ht := List.all_eq_true.mp support_table ps hm
  have hl : lowProjection ps = lowIndices := low_projection_eq w p hc
  have hne : (lowIndices != lowIndices) = false := by decide
  rw [hl, hne, Bool.false_or] at ht
  obtain ⟨s, _, hsBool⟩ := List.any_eq_true.mp ht
  have hs := beq_iff_eq.mp hsBool
  refine ⟨s, ?_⟩
  cases p with
  | mk atPos ordered =>
    unfold sidePlacement
    congr
    funext i
    apply Fin.ext
    have hget := congrArg (fun xs : List Nat => xs.getD i.val 0) (hs.trans (side_list s).symm)
    have hi₁ : i.val < ps.length := by simp [ps]
    have hi₂ : i.val < (List.ofFn (fun j => (sideAt s j).val)).length := by simp
    change ps.getD i.val 0 = (List.ofFn (fun j => (sideAt s j).val)).getD i.val 0 at hget
    rw [getD_at hi₁, getD_at hi₂] at hget
    simpa only [ps, List.getElem_ofFn] using hget
private def chosenWorld (s : Fin 8) (w : Fin 64) : Fin 64 :=
  ⟨pickedWorld (columnOf s w) s, by
    revert s w
    decide⟩

private theorem order_chosen : ∀ (s : Fin 8) (w : Fin 64) (i j : Fin 26),
    orderType (tester w) (sidePlacement s) i j =
    orderType (tester (chosenWorld s w)) (sidePlacement s) i j := by native_decide

private theorem chosen_equal : ∀ (s : Fin 8) (w v : Fin 64),
    accepts (columnOf s v) w = true → chosenWorld s w = chosenWorld s v := by native_decide

private def bitOrder (s : Fin 8) (w : Fin 64) (g : Fin 3) : Bool :=
  orderType (tester w) (sidePlacement s) ⟨7*g.val+4, by omega⟩ ⟨7*g.val+6, by omega⟩

private theorem bit_order_implies_accepts : ∀ (s : Fin 8) (w v : Fin 64),
    (∀ g : Fin 3, bitOrder s w g = bitOrder s v g) →
    accepts (columnOf s v) w = true := by native_decide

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
