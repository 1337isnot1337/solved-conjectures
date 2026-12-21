import Conjectures.CoverProductNineForm

namespace CoverProduct.Nine
open Finset
noncomputable section


/-- DIMACS indices become zero-based on entering Mathlib. -/
def decode (n : ℕ) : Block :=
  ([{0,1,2,3}, {0,1,2,4}, {0,1,2,5}, {0,1,2,6}, {0,1,2,7}, {0,1,2,8},
    {0,1,3,4}, {0,1,3,5}, {0,1,3,6}, {0,1,3,7}, {0,1,3,8}, {0,1,4,5},
    {0,1,4,6}, {0,1,4,7}, {0,1,4,8}, {0,1,5,6}, {0,1,5,7}, {0,1,5,8},
    {0,1,6,7}, {0,1,6,8}, {0,1,7,8}, {0,2,3,4}, {0,2,3,5}, {0,2,3,6},
    {0,2,3,7}, {0,2,3,8}, {0,2,4,5}, {0,2,4,6}, {0,2,4,7}, {0,2,4,8},
    {0,2,5,6}, {0,2,5,7}, {0,2,5,8}, {0,2,6,7}, {0,2,6,8}, {0,2,7,8},
    {0,3,4,5}, {0,3,4,6}, {0,3,4,7}, {0,3,4,8}, {0,3,5,6}, {0,3,5,7},
    {0,3,5,8}, {0,3,6,7}, {0,3,6,8}, {0,3,7,8}, {0,4,5,6}, {0,4,5,7},
    {0,4,5,8}, {0,4,6,7}, {0,4,6,8}, {0,4,7,8}, {0,5,6,7}, {0,5,6,8},
    {0,5,7,8}, {0,6,7,8}, {1,2,3,4}, {1,2,3,5}, {1,2,3,6}, {1,2,3,7},
    {1,2,3,8}, {1,2,4,5}, {1,2,4,6}, {1,2,4,7}, {1,2,4,8}, {1,2,5,6},
    {1,2,5,7}, {1,2,5,8}, {1,2,6,7}, {1,2,6,8}, {1,2,7,8}, {1,3,4,5},
    {1,3,4,6}, {1,3,4,7}, {1,3,4,8}, {1,3,5,6}, {1,3,5,7}, {1,3,5,8},
    {1,3,6,7}, {1,3,6,8}, {1,3,7,8}, {1,4,5,6}, {1,4,5,7}, {1,4,5,8},
    {1,4,6,7}, {1,4,6,8}, {1,4,7,8}, {1,5,6,7}, {1,5,6,8}, {1,5,7,8},
    {1,6,7,8}, {2,3,4,5}, {2,3,4,6}, {2,3,4,7}, {2,3,4,8}, {2,3,5,6},
    {2,3,5,7}, {2,3,5,8}, {2,3,6,7}, {2,3,6,8}, {2,3,7,8}, {2,4,5,6},
    {2,4,5,7}, {2,4,5,8}, {2,4,6,7}, {2,4,6,8}, {2,4,7,8}, {2,5,6,7},
    {2,5,6,8}, {2,5,7,8}, {2,6,7,8}, {3,4,5,6}, {3,4,5,7}, {3,4,5,8},
    {3,4,6,7}, {3,4,6,8}, {3,4,7,8}, {3,5,6,7}, {3,5,6,8}, {3,5,7,8},
    {3,6,7,8}, {4,5,6,7}, {4,5,6,8}, {4,5,7,8}, {4,6,7,8}, {5,6,7,8}] : List Block).getD n ∅

open Sat

def choices (c : List Literal) : Finset Block :=
  (c.filterMap fun l => match l with
    | .pos i => some (decode i)
    | .neg _ => none).toFinset

def val (N : Block → Prop) : Valuation := fun i => N (decode i)

theorem valid_pos {N : Block → Prop} {B : Block} (h : N B) {c : List Literal}
    (hm : B ∈ choices c) : (val N).satisfies c := by
  induction c with
  | nil => simp [choices] at hm
  | cons l c ih =>
    change (val N).neg l → (val N).satisfies c
    intro hn
    cases l with
    | pos i =>
      have ht : B = decode i ∨ B ∈ choices c := by simpa [choices] using hm
      rcases ht with he|he
      · subst B
        exact False.elim (hn h)
      exact ih he
    | neg i =>
      apply ih
      simpa [choices] using hm

end
end CoverProduct.Nine
