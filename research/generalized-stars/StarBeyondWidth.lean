import StarBeyondDefs
import StarHostRankWidth

/-!
# A width condition up to the cost of one extra clique

Put c = k − r, m = r − 1 and t = k − 1. After cancelling the increment
at m in the cost, we compare c increments ending at t with c increments
ending at m − 1. They are shifted by c + 1. The increment at m − c − 1
covers the total loss under the stated width condition.
-/

namespace Stars

variable {k r j D : ℕ}

/-- The same width condition implies both size inequalities used to bound
a component of the clique family. -/
theorem extra_clique_geometry {c : ℕ} (width : r+c = k) (fit : r < k)
    (lo : 2 ≤ j) (hi : j+1 ≤ r) (large : (c*c+3*c+1)*(j-1) ≤ k-2) :
    3*(k+1-r) < k+1 ∧ (k+1-r+2)^2 < 4*r := by
  have enough := Nat.mul_le_mul_left (c*c+3*c+1) (show 1 ≤ j-1 by omega)
  rw [Nat.mul_one] at enough
  rw [show k+1-r = c+1 by omega, show c+1+2 = c+3 by omega, pow_two, Nat.add_mul,
    Nat.mul_add c c 3]
  omega

/-- Every cap strictly below the cost of one extra clique forces the support
cap at the next block size. For j = 2 the binomial comparison is exact. -/
theorem extra_clique_room {c : ℕ} (width : r+c = k) (fit : r < k)
    (lo : 2 ≤ j) (hi : j+1 ≤ r) (large : (c*c+3*c+1)*(j-1) ≤ k-2)
    (cost : D < extraCliqueCost k r j) :
    HostRankRoom (r-1) j k D := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.add_comm 2 u] at *
  rw [show u+2-1 = u+1 by omega] at large
  let d := k-3
  let a := 2*(r-1)-(k+1)
  have enough := Nat.mul_le_mul_left (c*c+3*c+1) (show 1 ≤ u+1 by omega)
  rw [Nat.mul_one] at enough
  have grow := choose_growth (a := a) (l := 2*c+1) (b := d) (by unfold a d; omega) u
  have shift := choose_shift (a := a+1) (b := r-1) (h := c+1) (l := c) (d := d)
    (by unfold a; omega) (by unfold d; omega) u
  have ratio : (c*c+3*c+1)*d.choose u ≤ (d+1).choose (u+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < u+1 by omega)
    rw [Nat.mul_right_comm, ← Nat.add_one_mul_choose_eq]
    exact Nat.mul_le_mul_right _ (by unfold d; omega)
  rw [show c*c+3*c+1 = c*(c+1)+(2*c+1) by rw [Nat.mul_add, Nat.mul_one]; omega,
    Nat.add_mul] at ratio
  rw [show a+(2*c+1) = d+1 by unfold a d; omega] at grow
  rw [show r-1+c = k-1 by omega, show a+1+c = r-2 by unfold a; omega,
    Nat.choose_succ_succ' a (u+1)] at shift
  have last := Nat.choose_succ_succ' (r-2) (u+1)
  rw [show r-2+1 = r-1 by omega] at last
  rw [show u+1+1 = u+2 from rfl] at shift last
  unfold extraCliqueCost at cost
  rw [show u+2-1 = u+1 by omega] at cost
  unfold HostRankRoom
  change D + a.choose (u+2) < 2*(r-1).choose (u+2)
  omega

end Stars
