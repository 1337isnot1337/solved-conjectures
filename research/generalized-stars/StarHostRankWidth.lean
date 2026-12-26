import StarHostRank

/-!
# An explicit range near the block size

Write c = t − m. The sufficient condition below is linear in the residual
host uniformity u for each c, and is exact for u = 2. It compares first
differences of binomial coefficients on two adjacent intervals of length c.
-/

namespace Stars

variable {m t u : ℕ}

private theorem choose_growth {a b l : ℕ} (fit : a+l ≤ b+1) (k : ℕ) :
    (a+l).choose (k+1) ≤ a.choose (k+1) + l * b.choose k := by
  induction l with
  | zero => simp
  | succ l ih =>
    specialize ih (by omega)
    have bound := Nat.choose_le_choose k (show a+l ≤ b by omega)
    rw [Nat.add_succ, Nat.choose_succ_succ' (a+l) k, Nat.succ_mul]
    omega

/-- Shifting l consecutive first differences up by h changes their sum
by at most l h times an upper bound on the second difference. -/
private theorem choose_shift {a b h l d : ℕ} (shift : b = a+h) (fit : b+l ≤ d+2) (k : ℕ) :
    (b+l).choose (k+2) + a.choose (k+2) ≤
      (a+l).choose (k+2) + b.choose (k+2) + l*h*d.choose k := by
  induction l with
  | zero => simp [Nat.add_comm]
  | succ l ih =>
    specialize ih (by omega)
    have step := choose_growth (a := a+l) (b := d) (l := h) (by omega) k
    rw [show a+l+h = b+l by omega] at step
    rw [Nat.add_succ b, Nat.add_succ a, Nat.choose_succ_succ' (b+l) (k+1),
      Nat.choose_succ_succ' (a+l) (k+1), Nat.succ_mul, Nat.add_mul, show k+1+1 = k+2 from rfl]
    omega

private theorem choose_ratio {k d w : ℕ} (fit : k ≤ d) (small : w*(k+1) < d+1) :
    w*d.choose k < (d+1).choose (k+1) := by
  have prod := Nat.mul_lt_mul_of_pos_right small (Nat.choose_pos fit)
  rw [Nat.mul_right_comm, Nat.add_one_mul_choose_eq] at prod
  exact Nat.lt_of_mul_lt_mul_right prod

/-- With m = t − c and an extra allowance e above the binomial degree cap,
it suffices that t > 1 + (c² + 2c + e)(u − 1). -/
theorem hostRankRoom_of_width {c e : ℕ} (width : m+c = t) (lo : 2 ≤ u) (fit : u ≤ m)
    (room : 1 + (c*c+2*c+e)*(u-1) < t) : HostRankRoom m u t (t.choose u + e) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.add_comm 2 k] at *
  have many := Nat.mul_le_mul_left (c*c+2*c+e) (show 1 ≤ k+2-1 by omega)
  rw [Nat.mul_one] at many
  rw [show k+2-1 = k+1 by omega] at many room
  let a := t-1-2*c
  let d := t-2
  have eq : a+2*c = t-1 := by unfold a; omega
  have side : a+1+c = m := by omega
  have grow := choose_growth (a := a) (l := 2*c) (b := d) (by unfold d; omega) k
  have shift := choose_shift (a := a+1) (b := m) (h := c) (l := c) (d := d) side.symm
    (by unfold d; omega) k
  have ratio := choose_ratio (d := d) (w := c*c+2*c+e) (k := k) (by unfold d; omega)
    (by unfold d; omega)
  have lower := Nat.mul_le_mul_left e
    (show 1 ≤ d.choose k from Nat.choose_pos (by unfold d; omega))
  rw [Nat.mul_one] at lower
  rw [Nat.add_mul, Nat.add_mul] at ratio
  rw [show a+2*c = d+1 by unfold d; omega] at grow
  rw [width, side, Nat.choose_succ_succ' a (k+1), show k+1+1 = k+2 from rfl] at shift
  unfold HostRankRoom
  rw [show 2*m-(t+1) = a by omega]
  omega

theorem hostRankGap_of_width {c : ℕ} (width : m+c = t) (lo : 2 ≤ u) (fit : u ≤ m)
    (room : 1 + (c*c+2*c)*(u-1) < t) : HostRankGap m u t :=
  hostRankRoom_of_width (e := 0) width lo fit room

private theorem choose_shift_two {a b h : ℕ} (shift : b = a+h) (l : ℕ) :
    (b+l).choose 2 + a.choose 2 = (a+l).choose 2 + b.choose 2 + l*h := by
  induction l with
  | zero => simp [Nat.add_comm]
  | succ l ih =>
    rw [Nat.add_succ b, Nat.add_succ a, Nat.choose_succ_succ, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.choose_one_right, Nat.succ_mul, show Nat.succ 1 = 2 from rfl]
    omega

/-- For residual pairs the threshold is exactly t > (c+1)² + e. -/
theorem hostRankRoom_two_iff {c e : ℕ} (width : m+c = t) (fit : 2 ≤ m) :
    HostRankRoom m 2 t (t.choose 2 + e) ↔ (c+1)^2 + e < t := by
  rw [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  refine ⟨?_, fun room => hostRankRoom_of_width width le_rfl fit (by simpa using
    (show 1+(c*c+2*c+e) < t by omega))⟩
  intro gap
  unfold HostRankRoom at gap
  have tight : t < 2*m := by
    by_contra! bad
    have sum := choose_increment (r := 2) (Nat.zero_le m) m
    rw [Nat.zero_add, ← two_mul, ← two_mul, Nat.choose_zero_succ, Nat.add_zero] at sum
    have bound := Nat.choose_le_choose 2 bad
    omega
  let a := 2*m-(t+1)
  have side : a+1+c = m := by unfold a; omega
  have count := choose_shift_two side.symm c
  rw [width, side, Nat.choose_succ_succ' a 1, Nat.choose_one_right, show 1+1 = 2 from rfl] at count
  unfold a at count
  omega

theorem hostRankGap_two_iff {c : ℕ} (width : m+c = t) (fit : 2 ≤ m) :
    HostRankGap m 2 t ↔ (c+1)^2 < t :=
  hostRankRoom_two_iff (e := 0) width fit

end Stars
