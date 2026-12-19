import Conjectures.CoverProductCore

namespace CoverProduct.Bits
open Finset
noncomputable section

variable {n k d x u v : ℕ} {A B : Finset ℕ}


/-- A natural number stores a family on [0,n), one bit for each
subset in binary order. Split at point n when reading n+1 points. -/
def lo (n u : ℕ) : ℕ := u &&& ((1 <<< (1 <<< n)) - 1)
def hi (n u : ℕ) : ℕ := u >>> (1 <<< n)

def has : ℕ → ℕ → Finset ℕ → Prop
  | 0, u, A => A = ∅ ∧ u.testBit 0 = true
  | n+1, u, A => if n ∈ A then has n (hi n u) (A.erase n) else has n (lo n u) A

theorem has_or : has n (u ||| v) A ↔ has n u A ∨ has n v A := by
  induction n generalizing u v A with
  | zero => simp [has,and_or_left]
  | succ n ih =>
    by_cases h : n ∈ A
    · simp only [has,h,ite_true,hi,Nat.shiftRight_or_distrib,ih]
    simp only [has,h,ite_false,lo,Nat.and_or_distrib_right,ih]

theorem has_ne (h : has n u A) : u ≠ 0 := by
  rintro rfl
  induction n generalizing A with
  | zero => simp [has] at h
  | succ n ih =>
    rw [has] at h
    split at h
    · exact ih (by simpa [hi] using h : has n 0 (A.erase n))
    exact ih (by simpa [lo] using h : has n 0 A)

theorem has_insert (hn : n ∉ A) :
    has (n+1) u (insert n A) ↔ has n (hi n u) A := by
  simp only [has,mem_insert_self,ite_true,erase_insert hn]

theorem absent (ha : A ⊆ range n) : n ∉ A :=
  fun h => (Nat.lt_irrefl _) (mem_range.mp (ha h))

theorem smaller (ha : A ⊆ range (n+1)) (hn : n ∉ A) : A ⊆ range n := by
  rw [range_add_one] at ha
  grind

theorem erased (ha : A ⊆ range (n+1)) : A.erase n ⊆ range n := by
  rw [range_add_one] at ha
  grind

theorem up (ha : A ⊆ range n) : A ⊆ range (n+1) :=
  ha.trans (range_mono (Nat.le_succ n))

end
end CoverProduct.Bits
