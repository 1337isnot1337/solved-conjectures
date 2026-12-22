import Conjectures.ErdosFaudreeOrdmanMasks
import Conjectures.ErdosFaudreeOrdmanStationary

/-! The four labels are bits 1, 2, 4 and 8. The complementary pairs
of doubletons are (3,12), (5,10) and (6,9). -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift
noncomputable section

abbrev Face := Finset (Fin 4)

def readMask (i : ℕ) : Face := univ.filter fun c => (i &&& 2^c.val) ≠ 0

def code (i : Face) : ℕ := (if 0 ∈ i then 1 else 0) + (if 1 ∈ i then 2 else 0) +
  (if 2 ∈ i then 4 else 0) + (if 3 ∈ i then 8 else 0)

theorem small (i : Face) : code i < 16 := by unfold code; split_ifs <;> decide

theorem read_code (i : Face) : readMask (code i) = i := by
  ext c
  simp only [readMask,mem_filter,mem_univ,true_and]
  unfold code
  split_ifs <;> fin_cases c <;> simp_all

theorem code_read {i : ℕ} (hi : i < 16) : code (readMask i) = i := by
  have t : ∀ a ∈ range 16, code (readMask a) = a := by decide +kernel
  exact t i (mem_range.mpr hi)

theorem touch (i j : Face) : meet (masks 4) i j ↔ code i &&& code j ≠ 0 := by
  have t : ∀ a ∈ range 16, ∀ b ∈ range 16, (∃ c, c ∈ readMask a ∧ c ∈ readMask b) ↔
      a &&& b ≠ 0 := by decide +kernel
  have h := t _ (mem_range.mpr (small i)) _ (mem_range.mpr (small j))
  rw [read_code,read_code] at h
  simpa only [meet,masks,mem_filter,mem_univ,true_and] using h

def axis (t u : ℕ) : ℕ :=
  match t with
  | 0 => if u = 0 then 3 else 12
  | 1 => if u = 0 then 5 else 10
  | _ => if u = 0 then 6 else 9

def first (r : ℕ) := if r = 2 then 1 else 0
def second (r : ℕ) := if r = 0 then 1 else 2

def left (r a : ℕ) := axis (first r) (a/2)
def right (r a : ℕ) := axis (second r) (a%2)

def arm (k : ℕ) := 2^k

theorem read_arm (c : Fin 4) : readMask (arm c.val) = {c} := by fin_cases c <;> decide
theorem read_top : readMask 15 = univ := by decide

def hits (a b i j : ℕ) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
instance (a b i j : ℕ) : Decidable (hits a b i j) := by unfold hits; infer_instance

def weak (p q r i j : ℕ) : Prop :=
  hits (left 0 p) (right 0 p) i j ∨ hits (left 1 q) (right 1 q) i j ∨
  hits (left 2 r) (right 2 r) i j
instance (p q r i j : ℕ) : Decidable (weak p q r i j) := by unfold weak; infer_instance

def High (x : Face → ℝ) (Y : Face → Face → ℝ) (i j : ℕ) : Prop :=
  0 < x (readMask i) ∧ 0 < x (readMask j) ∧ 527/1000 ≤ Y (readMask i) (readMask j)

def Square (x : Face → ℝ) (Y : Face → Face → ℝ) : Prop :=
  ∃ r ∈ range 3, ∀ a ∈ range 4, High x Y (left r a) (right r a)

def Star (x : Face → ℝ) (Y : Face → Face → ℝ) : Prop :=
  0 < x univ ∧ ∀ c, 0 < x {c} ∧ 527/1000 ≤ Y univ {c}

end
end ErdosFaudreeOrdmanRectangle.Four
