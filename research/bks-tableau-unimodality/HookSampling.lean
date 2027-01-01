import HookLevels

/-! # Summing the weighted kernel on an arithmetic progression -/

namespace HookAudit.Forms.Window
open Finset

def piece (i a b j : ℕ) : ℤ := if j ≤ a ∧ i-j ≤ b then parabola i j else 0

def sample (h : ℕ) (f : Seq) : Seq := fun j => if h ∣ j then f j else 0

theorem piece_bound {h : ℕ} (pos : 0 < h) (i a b : ℕ) :
    4*(∑ j ∈ range (i+1), piece i a b j) ≤
    4*h*(∑ j ∈ range (i+1), sample h (piece i a b) j) + (h:ℤ)*i^2 := by
  have v := sparse_window pos i a b
  dsimp only at v
  simp only [sum_filter,ite_and] at v
  simp only [piece,sample,ite_and]
  refine v.trans_eq ?_
  congr 2
  apply sum_congr rfl
  intro j _
  split_ifs <;> rfl

theorem four_pieces (p i j : ℕ) (le : j ≤ i) :
    term p i j = piece i i i j + piece i i p j + piece i p i j + piece i p p j := by
  simp only [piece,term,w,le,Nat.sub_le,and_self,true_and,and_true,ite_true]
  split_ifs <;> omega

theorem sparse_term {h : ℕ} (pos : 0 < h) (p i : ℕ) :
    total p i ≤ h*(∑ j ∈ range (i+1), sample h (term p i) j) + (h:ℤ)*i^2 := by
  have full : total p i =
      (∑ j ∈ range (i+1), piece i i i j) + (∑ j ∈ range (i+1), piece i i p j) +
      (∑ j ∈ range (i+1), piece i p i j) + ∑ j ∈ range (i+1), piece i p p j := by
    simp only [total,← sum_add_distrib]
    exact sum_congr rfl fun j hj => four_pieces p i j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have part :
      (∑ j ∈ range (i+1), sample h (term p i) j) =
      (∑ j ∈ range (i+1), sample h (piece i i i) j) +
      (∑ j ∈ range (i+1), sample h (piece i i p) j) +
      (∑ j ∈ range (i+1), sample h (piece i p i) j) +
      ∑ j ∈ range (i+1), sample h (piece i p p) j := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    simp only [sample,four_pieces p i j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    split <;> simp
  rw [full,part]
  linarith only [piece_bound pos i i i,piece_bound pos i i p,
    piece_bound pos i p i,piece_bound pos i p p]

end HookAudit.Forms.Window
