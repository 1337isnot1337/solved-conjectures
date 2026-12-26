import GrekosDensityDefs

/-! Scalar estimates for selecting pairs and inserting one summand. -/
namespace GrekosDensity

private theorem split_power {m n : ℕ} (hn : 0 < n) :
    N m ^ (n-1) * N m = N m ^ n := by
  rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n from hn)]

/-- The retained density pays for all discarded pairs. -/
theorem pair_ready {m n p j u : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (hp : p ≤ P m)
    (hj : j < J m) (hu : N m ^ n ≤ (2 ^ G m * D m j) * u) :
    2 * Q m n p * discarded m n ≤ u ^ 2 := by
  have hb : 2 * p * 2 ^ G m * (1 + m * G m) ≤ 2^(4 * G m) := by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 hp))).trans (costs hm).1
  have hmargin : 2 * p * 2 ^ G m * (1 + m * G m) * (2 ^ G m * D m j) ^ 2 ≤ N m := by
    rw [Nat.mul_pow, ← Nat.mul_assoc]
    have he := (Nat.mul_le_mul_right ((2 ^ G m)^2)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans (cost_bump hm hb)
    exact (Nat.mul_le_mul_right _ (he.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans
      (density_margin hj)
  have hD : 0 < (2 ^ G m * D m j) := by unfold D B; positivity
  apply (Nat.mul_le_mul_left_iff (Nat.pow_pos hD : 0 < (2 ^ G m * D m j) ^ 2)).mp
  calc
    _ = (N m ^ (n-1) * (2*p*2^G m*(1+m*G m) * (2 ^ G m * D m j) ^ 2)) * N m ^ n := by
      unfold Q discarded
      ring
    _ ≤ N m ^ (n-1) * N m * N m ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmargin)
    _ = (N m ^ n) ^ 2 := by rw [split_power hn, sq]
    _ ≤ ((2 ^ G m * D m j) * u) ^ 2 := Nat.pow_le_pow_left hu _
    _ = _ := Nat.mul_pow _ _ _

/-- Inserting a summand and reflecting preserves the next density bound. -/
theorem pair_density {m n p j u v w : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (hp : p ≤ P m)
    (hu : N m ^ n ≤ (2 ^ G m * D m j) * u) (hv : u ^ 2 ≤ 2 * Q m n p * R m p * v)
    (hw : v ≤ 4 * w) :
    N m ^ n ≤ D m (j+1) * w := by
  have hb : 4 * p ^ 2 * 2 ^ G m ≤ 2^(4 * G m) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp 2))).trans
      (costs hm).2
  have hN : 0 < N m := Nat.pow_pos (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  apply (Nat.mul_le_mul_left_iff (Nat.pow_pos hN : 0 < N m ^ n)).mp
  calc
    _ = (N m ^ n) ^ 2 := (sq _).symm
    _ ≤ ((2 ^ G m * D m j) * u) ^ 2 := Nat.pow_le_pow_left hu _
    _ = (2 ^ G m * D m j) ^ 2 * u ^ 2 := Nat.mul_pow _ _ _
    _ ≤ (2 ^ G m * D m j) ^ 2 * (2 * Q m n p * R m p * (4 * w)) :=
      Nat.mul_le_mul_left _ (hv.trans (Nat.mul_le_mul_left _ hw))
    _ = (N m ^ (n-1) * N m) * (2 * (4 * p ^ 2 * 2 ^ G m) * (2^G m)^2 * D m j ^ 2 * w) := by
      unfold Q R
      ring
    _ ≤ N m ^ n * (B m * D m j ^ 2 * w) := by
      rw [split_power hn]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cost_bump hm hb)))
    _ = _ := by rw [density_step]

/-- The initial density allows two consecutive reflections. -/
theorem start_density {m n u v : ℕ} (hm : 2 ≤ m)
    (hu : N m ^ n ≤ 2 * u) (hv : u ≤ 2 * v) :
    N m ^ n ≤ D m 0 * v := by
  calc
    _ ≤ 2 * (2 * v) := hu.trans (Nat.mul_le_mul_left _ hv)
    _ = 4 * v := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (reflection_capacity hm).1

end GrekosDensity
