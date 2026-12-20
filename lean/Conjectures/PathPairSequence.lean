import Conjectures.PathPairSpace

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

variable {q : Fin d → ℕ}

def linePlan (d j : ℕ) := if j = 0 then d else j-1

def foldPlan (d j : ℕ) := if j = 0 ∨ j = 2*d then d else min (j-1) (2*d-1-j)

theorem line_link (z : Word q) (j : ℕ) :
    Injective (fun x => (cut z (linePlan d j) x,cut z (linePlan d (j+1)) x)) := by
  apply cut_link
  unfold linePlan
  split_ifs <;> omega

theorem fold_link (z : Word q) {j : ℕ} (hj : j < 2*d) :
    Injective (fun x => (cut z (foldPlan d j) x,cut z (foldPlan d (j+1)) x)) := by
  apply cut_link
  unfold foldPlan
  split_ifs <;> omega

theorem line_size (z : Word q) (b : ℕ) (hm : 0 < m) (h : ∀ i, m ≤ q i) :
    Fintype.card (Rack (d+2) (fun j => cut z (linePlan d j)) b) ≤
      (3*Fintype.card (Word q) + d*(Fintype.card (Word q) / m))*b := by
  let N (j : ℕ) := cut z (linePlan d j)
  have a : (∑ j ∈ range (d+1), (row N j).card) ≤
      d*(Fintype.card (Word q) / m) + Fintype.card (Word q) := by
    refine sum_rows (row_card N) fun i hi => cut_row (P := linePlan d) _ ?_ hm h
    simp [linePlan,hi]
  refine (rack_card (d+2) N b).trans (Nat.mul_le_mul_right b ?_)
  rw [sum_range_succ, sum_range_succ]
  have b1 := row_card N (d+1)
  have b2 := row_card N (d+2)
  omega

theorem fold_size (hd : 0 < d) (z : Word q) (hm : 0 < m) (h : ∀ i, m ≤ q i) :
    Fintype.card (Rack (2*d) (fun j => cut z (foldPlan d j)) 1) ≤
      2*Fintype.card (Word q) + 2*d*(Fintype.card (Word q) / m) := by
  let N (j : ℕ) := cut z (foldPlan d j)
  have a : (∑ j ∈ range (2*d), (row N j).card) ≤
      (2*d-1)*(Fintype.card (Word q) / m) + Fintype.card (Word q) := by
    have e : ∀ i < 2*d-1, (row N (i+1)).card ≤ Fintype.card (Word q) / m := by
      intro i hi
      refine cut_row (P := foldPlan d) _ ?_ hm h
      unfold foldPlan
      split <;> omega
    simpa only [Nat.sub_add_cancel (show 1 ≤ 2*d by omega)] using sum_rows (row_card N) e
  refine (rack_card (2*d) N 1).trans ?_
  rw [Nat.mul_one,sum_range_succ]
  have r := row_card N (2*d)
  have u := Nat.mul_le_mul_right (Fintype.card (Word q) / m) (Nat.sub_le (2*d) 1)
  omega
end
end PathPair
