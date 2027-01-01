import HookWindowTransfer
import HookTwoCopies
import HookEarly

/-!
# A quadratic interval for nonrectangular partitions with over 500 cells off a longest line

Take p to be the smaller of the number of such cells and floor(n/7).
The two-copy hook bound and weighted convolution give the first
p²/20 comparisons.
-/

namespace HookAudit
open Gaps Forms Cells Sporadic Formula Rows Finset

variable {a : Shape}

def quadraticCut (a : Shape) := min (offLine a) (a.sum/7)

private theorem area_bound (shape : a.Pairwise (· ≥ ·)) :
    a.sum ≤ a.length * width a 0 := by
  rw [← cells_total]
  calc
    _ ≤ ∑ _i : Fin a.length, width a 0 :=
      sum_le_sum fun i _ => decreasing shape (Nat.zero_le i.val)
    _ = _ := by simp

private theorem cutoff_bounds (shape : a.Pairwise (· ≥ ·)) (large : 500 < offLine a) :
    71 ≤ quadraticCut a ∧ (debt a = 0 ∨ 142 ≤ quadraticCut a) ∧
    offLine a + 12 ≤ a.sum := by
  have area := area_bound shape
  have off : offLine a = a.sum - max a.length (width a 0) := rfl
  have gap : 12 ≤ max a.length (width a 0) := by
    by_contra! no
    have := Nat.mul_le_mul (show a.length ≤ 11 by omega) (show width a 0 ≤ 11 by omega)
    omega
  unfold quadraticCut
  refine ⟨by omega,?_,by omega⟩
  by_cases l : a.length = 2
  · rw [l] at area
    right
    omega
  by_cases r : width a 0 = 2
  · rw [r] at area
    right
    omega
  left
  simp [debt,lineDebt,across,l,r]

theorem quadratic_prefix (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (unequal : Unequal a) (large : 500 < offLine a) :
    ∀ j, 1 ≤ j → j ≤ quadraticCut a * quadraticCut a / 20 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  intro j lo hi
  let p := quadraticCut a
  have off : p ≤ offLine a := min_le_left _ _
  have scale : 7*p ≤ a.sum := by unfold p quadraticCut; omega
  obtain ⟨big,side,gap⟩ := cutoff_bounds shape large
  have square : 20*j ≤ p*p := by unfold p; omega
  obtain ⟨A,product,sign⟩ := Window.rich_positive a.sum (debt a) big side square
  exact pair_transfer shape (p := p) (by omega) (by omega) (debt_not_one shape pos unequal)
    (fun _ => two_copies shape pos unequal (by omega) off scale) product sign j lo le_rfl

private theorem fraction_scale {n m : ℕ} (gap : m+12 ≤ n) (bal : n ≤ 40*m) :
    m*n ≤ 50*(min m (n/7) * min m (n/7)) := by
  rcases le_total m (n/7) with h|h
  · rw [min_eq_left h]
    nlinarith [Nat.mul_le_mul_left m bal]
  rw [min_eq_right h]
  have l : m + 6 ≤ 7*(n/7) := by omega
  have r : n ≤ 7*(n/7)+6 := by omega
  nlinarith only [Nat.mul_le_mul_left m r,
    Nat.mul_le_mul_right (7*(n/7)+6) l,Nat.zero_le (n/7*(n/7))]

theorem short_fraction (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (unequal : Unequal a) (seven : 7 ≤ a.sum) (balanced : a.sum ≤ 40*offLine a) :
    ∀ j, 1 ≤ j → j ≤ offLine a * a.sum / 1000 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  intro j lo hi
  by_cases small : offLine a ≤ 500
  · have := Nat.mul_le_mul_right a.sum small
    exact (early shape pos unequal seven).2.2 j lo (by omega)
  obtain ⟨_,_,gap⟩ := cutoff_bounds shape (by omega)
  have := fraction_scale gap balanced
  exact quadratic_prefix shape pos unequal (by omega) j lo (by unfold quadraticCut; omega)

end HookAudit
