-- NSXSHINOBI with Codex, solved-conjectures #1268 (MIT).
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality/Layout.lean
-- Lean 4.35 port. Finite tests use only kernel reduction.

import Conjectures.VincularConstruction

open Finset BigOperators

namespace VincularIntegrality

def position {n : Nat} (p : Placement n 26) (i : Nat) : Nat :=
  (p.atPos (Fin.ofNat 26 i)).val

theorem position_step {n : Nat} (p : Placement n 26) (i : Nat) (hi : i < 25) :
    position p i + 1 ≤ position p (i+1) := by
  have h : Fin.ofNat 26 i < Fin.ofNat 26 (i+1) := by
    change i % 26 < (i+1) % 26
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact p.ordered h

theorem position_growth {n : Nat} (p : Placement n 26) (i k : Nat) (hik : i+k < 26) :
    position p i + k ≤ position p (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := position_step p (i+k) (by omega)
    have h' := ih (by omega)
    simpa only [Nat.add_succ] using (by omega : position p i + (k+1) ≤ position p ((i+k)+1))

def adjacentAt (s : Fin 8) (i : Nat) : Bool :=
  decide ((i ≠ if leftSide s 0 then 6 else 5) ∧
   (i ≠ if leftSide s 1 then 13 else 12) ∧
   (i ≠ if leftSide s 2 then 20 else 19))

def layoutMask (s : Fin 8) : Finset (Fin 25) :=
  univ.filter (fun i => adjacentAt s i.val)

def respectsLayout {n : Nat} (s : Fin 8) (p : Placement n 26) : Prop :=
  ∀ i ∈ layoutMask s, adjacencies p i

theorem layout_step {n : Nat} (s : Fin 8) (p : Placement n 26)
    (hm : respectsLayout s p) (i : Nat) (hi : i < 25) (ha : adjacentAt s i = true) :
    position p (i+1) = position p i + 1 := by
  have h := hm ⟨i, hi⟩ (by simp [layoutMask, ha])
  have hi0 : Fin.ofNat 26 i = ⟨i, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hi1 : Fin.ofNat 26 (i+1) = ⟨i+1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  unfold position
  rw [hi0, hi1]
  exact h

theorem positions_in_block {n : Nat} (s : Fin 8) (p : Placement n 26)
    (hm : respectsLayout s p) (start k : Nat) (hb : start+k < 26)
    (ha : ∀ i < k, adjacentAt s (start+i) = true) :
    position p (start+k) = position p start + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := layout_step s p hm (start+k) (by omega) (ha k (by omega))
    have h' := ih (by omega) (fun i hi => ha i (by omega))
    simpa only [Nat.add_succ] using (by omega : position p ((start+k)+1) = position p start + (k+1))

def eraseFillers {n : Nat} (p : Placement n 26) : Core n where
  starts i := ⟨position p (7*i.val), Nat.lt_succ_of_lt (p.atPos (Fin.ofNat 26 (7*i.val))).isLt⟩
  space0 := by simpa [position] using position_growth p 0 7 (by decide)
  space1 := by simpa [position] using position_growth p 7 7 (by decide)
  space2 := by simpa [position] using position_growth p 14 7 (by decide)
  last := by
    have h := position_growth p 21 4 (by decide)
    change position p 21 + 4 ≤ position p 25 at h
    have hh := (p.atPos (Fin.ofNat 26 25)).isLt
    change position p 21 + 5 ≤ n
    change position p 25 < n at hh
    omega

def extendValue {n : Nat} (c : Core n) (s : Fin 8) (i : Fin 26) : Nat :=
  if isFiller : i.val % 7 = 6 then
    let g : Fin 3 := ⟨i.val / 7, by omega⟩
    if leftSide s g then (leftFiller c g).val else (rightFiller c g).val
  else (c.starts ⟨i.val / 7, by omega⟩).val + i.val % 7

/-- Use the first or the last letter of each gap according to its cylinder. -/
def extendAt {n : Nat} (c : Core n) (s : Fin 8) (i : Fin 26) : Fin n :=
  ⟨extendValue c s i, by
    unfold extendValue
    split
    · dsimp only
      split <;> exact Fin.isLt _
    · have h := c.startBound ⟨i.val / 7, by omega⟩
      dsimp only at h
      split at h <;> omega⟩

private theorem does_not_break_core : ∀ (s : Fin 8) (g : Fin 4) (off : Fin 6),
    off.val < 5 → adjacentAt s (7 * g.val + off.val) = true := by decide

private theorem left_join : ∀ (s : Fin 8) (g : Fin 3),
    leftSide s g = true → adjacentAt s (7*g.val+5) = true := by decide

private theorem right_join : ∀ (s : Fin 8) (g : Fin 3),
    leftSide s g = false → adjacentAt s (7*g.val+6) = true := by decide

private theorem left_only : ∀ (s : Fin 8) (g : Fin 3),
    adjacentAt s (7*g.val+5) = true → leftSide s g = true := by decide

private theorem right_only : ∀ (s : Fin 8) (g : Fin 3),
    adjacentAt s (7*g.val+6) = true → leftSide s g = false := by decide

private theorem core_positions {n : Nat} (s : Fin 8) (p : Placement n 26)
    (h : respectsLayout s p) (g : Fin 4) (off : Nat) (hoff : off ≤ 5)
    (hbound : 7*g.val+off < 26) :
    position p (7*g.val+off) = position p (7*g.val) + off := by
  apply positions_in_block s p h (7*g.val) off hbound
  intro t ht
  have h₁ : t < 6 := by omega
  have h₂ : t < 5 := by omega
  exact does_not_break_core s g ⟨t, h₁⟩ h₂

private theorem extend_readback {n : Nat} (s : Fin 8) (p : Placement n 26)
    (h : respectsLayout s p) (i : Fin 26) :
    extendValue (eraseFillers p) s i = (p.atPos i).val := by
  have hpos : position p i.val = (p.atPos i).val := by
    unfold position
    rw [show Fin.ofNat 26 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  rw [← hpos]
  unfold extendValue
  split
  · rename_i hf
    let g : Fin 3 := ⟨i.val / 7, by omega⟩
    have hg := g.isLt
    have he : i.val = 7*g.val + 6 := by dsimp [g]; omega
    change (if leftSide s g then (leftFiller (eraseFillers p) g).val
      else (rightFiller (eraseFillers p) g).val) = position p i.val
    cases hs : leftSide s g with
    | true =>
      have hb : 7*g.val+5 < 26 := by omega
      have hprev := core_positions s p h ⟨g.val, by omega⟩ 5 (by decide) hb
      have hstep := layout_step s p h (7*g.val+5) (by omega) (left_join s g hs)
      change position p (7*g.val+5) = position p (7*g.val) + 5 at hprev
      have hstep' : position p (7*g.val+6) = position p (7*g.val+5) + 1 := hstep
      simp only [ite_true, leftFiller, eraseFillers]
      change position p (7*g.val)+6 = position p i.val
      rw [he]
      omega
    | false =>
      have hstep := layout_step s p h (7*g.val+6) (by omega) (right_join s g hs)
      simp only [ite_false, Bool.false_eq_true, rightFiller, eraseFillers]
      change position p (7*(g.val+1))-1 = position p i.val
      rw [he]
      have harr : 7 * (g.val+1) = 7*g.val+6+1 := by omega
      rw [harr, hstep]
      omega
  · rename_i hf
    let g : Fin 4 := ⟨i.val / 7, by omega⟩
    have he : i.val = 7*g.val + i.val % 7 := by dsimp [g]; omega
    change position p (7*g.val)+i.val%7 = position p i.val
    have ht := core_positions s p h g (i.val%7) (by omega) (by omega)
    rw [← he] at ht
    exact ht.symm

theorem extend_ordered {n : Nat} (c : Core n) (s : Fin 8) :
    StrictMono (extendAt c s) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h0 := c.space0
  have h1 := c.space1
  have h2 := c.space2
  have h3 := c.last
  change extendValue c s i.castSucc < extendValue c s i.succ
  have e2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have e3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  fin_cases i <;>
    norm_num [extendValue, Fin.castSucc, Fin.succ, leftFiller, rightFiller, e2, e3] <;>
    first | omega | (split <;> omega)

def extend {n : Nat} (c : Core n) (s : Fin 8) : Placement n 26 :=
  ⟨extendAt c s, extend_ordered c s⟩

theorem extend_respects {n : Nat} (c : Core n) (s : Fin 8) :
    respectsLayout s (extend c s) := by
  intro i hi
  have h : adjacentAt s i.val = true := by simpa [layoutMask] using hi
  change extendValue c s ⟨i.val+1, by omega⟩ = extendValue c s ⟨i.val, by omega⟩+1
  have e2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have e3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  have e2' : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  have h0 := c.space0
  have h1 := c.space1
  have h2 := c.space2
  fin_cases i <;> first
    | rfl
    | have hs := left_only s 0 h
      norm_num [extendValue, leftFiller, hs]
    | have hs := right_only s 0 h
      norm_num [extendValue, rightFiller, hs]
      omega
    | have hs := left_only s 1 h
      norm_num [extendValue, leftFiller, hs]
    | have hs := right_only s 1 h
      norm_num [extendValue, rightFiller, hs, e2]
      omega
    | have hs := left_only s 2 h
      norm_num [extendValue, leftFiller, hs, e2, e2']
    | have hs := right_only s 2 h
      norm_num [extendValue, rightFiller, hs, e2, e3, e2']
      omega

theorem extend_erased {n : Nat} (s : Fin 8) (p : Placement n 26)
    (h : respectsLayout s p) : extend (eraseFillers p) s = p := by
  cases p with
  | mk atPos ordered =>
    change Placement.mk _ _ = Placement.mk _ _
    congr
    funext i
    apply Fin.ext
    exact extend_readback s ⟨atPos, ordered⟩ h i

theorem erase_extended {n : Nat} (c : Core n) (s : Fin 8) :
    eraseFillers (extend c s) = c := by
  cases c with
  | mk starts h0 h1 h2 h3 =>
    change Core.mk _ _ _ _ _ = Core.mk _ _ _ _ _
    congr
    funext i
    apply Fin.ext
    change extendValue (Core.mk starts h0 h1 h2 h3) s (Fin.ofNat 26 (7*i.val)) = _
    fin_cases i <;> rfl

def markerIndex (i : Fin 23) : Fin 26 := ⟨7 * (i.val / 6) + i.val % 6, by omega⟩

theorem marker_unchanged {n : Nat} (c : Core n) (s : Fin 8) (i : Fin 23) :
    (extend c s).atPos (markerIndex i) = coreAt c i := by
  apply Fin.ext
  fin_cases i <;> rfl

def thresholdIndex (g : Fin 3) : Fin 26 := ⟨7*g.val + 4, by omega⟩

def fillerIndex (g : Fin 3) : Fin 26 := ⟨7*g.val + 6, by omega⟩

theorem threshold_unchanged {n : Nat} (c : Core n) (s : Fin 8) (g : Fin 3) :
    (extend c s).atPos (thresholdIndex g) = threshold c g := by
  apply Fin.ext
  fin_cases g <;> rfl

theorem filler_unchanged {n : Nat} (c : Core n) (s : Fin 8) (g : Fin 3) :
    (extend c s).atPos (fillerIndex g) =
      if leftSide s g then leftFiller c g else rightFiller c g := by
  apply Fin.ext
  fin_cases g <;> simp [extend, extendAt, extendValue, fillerIndex] <;> split <;> rfl

end VincularIntegrality
