import Conjectures.ErdosFaudreeOrdmanSixData
import Conjectures.ErdosFaudreeOrdmanMasks

/-! Six covers need only the six label coordinates. For the second
allocation each center assigns a different price to labels inside
and outside its own mask. All off-diagonal correction terms vanish. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
open Finset Lift Packing
noncomputable section

def weight : ℕ → ℕ
  | 1 => 8737
  | 2 => 5915
  | 3 => 5093
  | 4 => 4505
  | 5 => 4176
  | 6 => 3637
  | _ => 0

def inner : ℕ → ℕ
  | 1 => 10000
  | 2 => 125
  | 3 => 6
  | 4 => 297
  | 5 => 803
  | 6 => 1666
  | _ => 0

def outer : ℕ → ℕ
  | 2 => 2437
  | 3 => 3326
  | 4 => 4405
  | 5 => 5981
  | _ => 0

def price (a b d : ℕ) := d * inner a + (b-d) * outer a
def prod (a b d : ℕ) := d * weight a * weight b
def room (a : ℕ) := 100000000 - prod a a a

/-- Lower bound on the denominator and upper bound on demand divided by s.
The scales are 10^8 and 10^4, respectively. -/
def entry : ℕ → ℕ → ℕ → ℕ × ℕ
  | 1, 4, 1 => (5143438, 2907)
  | 1, 5, 1 => (6976157, 7969)
  | 1, 6, 1 => (12755263, 9617)
  | 2, 2, 1 => (10878902, 7058)
  | 2, 3, 1 => (14896182, 10175)
  | 2, 4, 1 => (19878341, 10687)
  | 2, 5, 1 => (22694457, 10861)
  | 3, 3, 1 => (20888135, 10764)
  | 3, 4, 1 => (27553961, 10062)
  | _, _, _ => (1, 0)

def den (a b d : ℕ) := (entry (min a b) (max a b) d).1
def slope (a b : ℕ) := (entry (min a b) (max a b) 1).2

def row (a : ℕ) : Prop :=
  a * inner a + (6-a) * outer a ≤ 10000 ∧ prod a a a < 100000000

def pair (a b d : ℕ) : Prop :=
  let g := prod a b d
  let y := den a b d
  let r := slope a b
  18000000 ≤ g ∧ g ≤ 100000000 ∧
  0 < y ∧ y^2 * 100000000 ≤ 2 * room a * room b * price a b d * price b a d ∧
  1000^4 * room a * room b ≤ 985^4 * (100000000 - g)^2 ∧
  r ≤ 11000 ∧ 27150000 * 50000 ≤ 35000*g + 2*r*y ∧
  57150000 * 10000 ≤ 14140*g + r*y ∧ 57150000 * 1000 ≤ 1414*g + 1000*y

def tripleOK (a b c : ℕ) : Prop :=
  let d := if b = c then b - 1 else min b c
  17 * slope a b * slope a c * room b * room c ≤
    8 * 100000000 * (100000000 - prod b c d)^2

instance (a : ℕ) : Decidable (row a) := by unfold row; infer_instance
instance (a b d : ℕ) : Decidable (pair a b d) := by unfold pair; infer_instance
instance (a b c : ℕ) : Decidable (tripleOK a b c) := by unfold tripleOK; infer_instance

theorem row_test (a : ℕ) (ha : a ≤ 6) : row a := by
  have checked : ∀ i ∈ range 7, row i := by decide +kernel
  exact checked a (mem_range.mpr (by omega))

set_option maxRecDepth 4096 in
theorem pair_test (a b d : ℕ) (ha : a ≤ 6) (hb : b ≤ 6) (hd : 0 < d)
    (hi : d ≤ a) (hj : d ≤ b) (hu : a + b ≤ 6 + d) (hn : d ≠ a ∨ d ≠ b) : pair a b d := by
  have checked : ∀ i ∈ range 7, ∀ j ∈ range 7, ∀ k ∈ range 7,
      0 < k → k ≤ i → k ≤ j → i+j ≤ 6+k → (k ≠ i ∨ k ≠ j) → pair i j k := by decide +kernel
  exact checked a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega))
    d (mem_range.mpr (by omega)) hd hi hj hu hn

set_option maxRecDepth 4096 in
theorem triple_test (a b c : ℕ) (ha : a ≤ 6) (hb : b ≤ 6) (hc : c ≤ 6) : tripleOK a b c := by
  have checked : ∀ i ∈ range 7, ∀ j ∈ range 7, ∀ k ∈ range 7, tripleOK i j k := by decide +kernel
  exact checked a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega))
    c (mem_range.mpr (by omega))

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
