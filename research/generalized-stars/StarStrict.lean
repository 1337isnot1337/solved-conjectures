import StarResidue

/-!
# Strictness in the rounded clique bound

We sharpen the discrete convexity step of Ting-Wei Chao and Zichao Dong,
*A simple proof of the Gan–Loh–Sudakov conjecture*, proof of Theorem 1
assuming Lemma 2 (https://arxiv.org/pdf/2201.05181v2#page=2).
Comparing the final Pascal increments gives strictness both when a
remainder is split and when taking a part cuts into a full block.
-/

namespace Stars

/-- The larger block gains strictly more p-sets in the last increment
as soon as it reaches size p. -/
private theorem choose_increment_lt {a b p t : ℕ} (ab : a < b) (pos : 0 < t)
    (hr : 2 ≤ p) (fit : p ≤ b+t) :
    (a+t).choose p + b.choose p < (b+t).choose p + a.choose p := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have weak := choose_increment (r := p.succ) ab.le t
  have strict : (a+t).choose p < (b+t).choose p := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (show b+t ≠ 0 by omega)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [hs, hj, Nat.choose_succ_succ]
    exact (Nat.choose_le_choose _ (show a+t ≤ s by omega)).trans_lt
      (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))
  rw [Nat.add_succ, Nat.add_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
  omega

/-- Taking x strictly between the remainder b and capacity k leaves
a partial block of size k+b-x. Replacing these two partial blocks
by one full block and the remainder strictly increases the count. -/
private theorem cross_block {n x k p b : ℕ} (hr : 2 ≤ p) (fit : p ≤ k)
    (bx : b < x) (small : x < k) (le : x ≤ n) (rem : n % k = b) :
    x.choose p + rounded (n-x) k p < rounded n k p := by
  have split := Nat.div_add_mod' n k
  rw [rem] at split
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (show n/k ≠ 0 by
    intro h
    rw [h, Nat.zero_mul] at split
    omega)
  rw [hq, Nat.succ_mul] at split
  let y := k+b-x
  have strict := choose_increment_lt (a := b) (b := y) (t := x-b)
    (by unfold y; omega) (by omega) hr (by unfold y; omega)
  rw [Nat.add_sub_of_le bx.le, show y+(x-b) = k by unfold y; omega] at strict
  rw [show n-x = q*k+y by unfold y; omega, rounded_eval (show y < k by unfold y; omega)]
  unfold rounded
  rw [rem, hq, Nat.succ_mul]
  omega

/-- A nonempty part in an exact rounded decomposition is full or has
the remainder size. For a remainder smaller than p, the assumption
that each nonsingleton contains a p-set forces a singleton instead. -/
theorem rounded_shape {n x k p : ℕ} (hr : 2 ≤ p) (fit : p ≤ k)
    (part : x = 1 ∨ p ≤ x) (le : x ≤ n) (upper : x ≤ k)
    (tight : x.choose p + rounded (n-x) k p = rounded n k p) :
    x = k ∨ x = shortWidth n k p := by
  rcases upper.eq_or_lt with whole | small
  · exact .inl whole
  right
  have pos : 0 < x := by omega
  have bound : x ≤ n % k := le_of_not_gt fun h =>
    tight.not_lt (cross_block hr fit h small le rfl)
  unfold shortWidth
  split
  · omega
  rename_i enough
  apply le_antisymm bound
  by_contra! split
  have strict := choose_increment_lt (a := 0) (b := n%k-x) (t := x)
    (by omega) pos hr (by omega)
  rw [Nat.zero_add, Nat.sub_add_cancel bound, Nat.choose_eq_zero_of_lt (by omega : 0 < p)] at strict
  have split_n := Nat.div_add_mod' n k
  have rem := Nat.mod_lt n (by omega : 0 < k)
  rw [show n-x = n/k*k+(n%k-x) by omega, rounded_eval (show n%k-x < k by omega)] at tight
  unfold rounded at tight
  omega

end Stars
