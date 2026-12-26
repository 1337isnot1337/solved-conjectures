import StarConvex

/-!
# Strictness on splitting a block

We sharpen the discrete convexity step of Ting-Wei Chao and Zichao Dong,
*A simple proof of the Gan–Loh–Sudakov conjecture*, proof of Theorem 1
assuming Lemma 2 (https://arxiv.org/pdf/2201.05181v2#page=2).
A nontrivial split of a block with at least p vertices loses a mixed p-set.
-/

namespace Stars

private theorem choose_add_le (x y p : ℕ) :
    x.choose (p+1) + y.choose (p+1) ≤ (y+x).choose (p+1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.add_succ y x, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.add_assoc]
    exact Nat.add_le_add (Nat.choose_le_choose p (Nat.le_add_left x y)) ih

/-- In the last Pascal increment at least one new p-set meets both parts. -/
private theorem choose_split_lt {x y p : ℕ} (hr : 2 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (fit : p ≤ y+x) :
    x.choose p + y.choose p < (y+x).choose p := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have strict : x.choose p < (y+x).choose p := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (show y+x ≠ 0 by omega)
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [hs, ht, Nat.choose_succ_succ]
    exact (Nat.choose_le_choose _ (show x ≤ s by omega)).trans_lt
      (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))
  rw [Nat.add_succ y x, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.add_assoc]
  exact Nat.add_lt_add_of_lt_of_le strict (choose_add_le x y p)

private theorem split_last {n x k p b : ℕ} (q : ℕ) (hr : 3 ≤ p) (fit : p ≤ b)
    (hb : b ≤ k) (hx : 0 < x) (small : x < b) (le : x ≤ n) (split : q*k+b = n) :
    x.choose p + rounded (n-x) k p < q*k.choose p + b.choose p := by
  have h := choose_split_lt (p := p) (y := b-x) (by omega) hx (by omega) (by omega)
  rw [Nat.sub_add_cancel small.le] at h
  have hs : n-x = q*k+(b-x) := (Nat.sub_eq_iff_eq_add le).mpr (by omega)
  rw [hs, rounded_eval (show b-x < k by omega)]
  omega

/-- When the last block has size k-1, removing a smaller nonempty
neighborhood makes the rounded induction bound strict. -/
theorem rounded_strict {n x k p : ℕ} (hr : 3 ≤ p) (fit : p < k) (hx : 0 < x)
    (le : x ≤ n) (small : x+1 < k) (rem : n % k = k-1) :
    x.choose p + rounded (n-x) k p < rounded n k p := by
  unfold rounded
  rw [rem]
  exact split_last (n/k) hr (by omega) (by omega) hx (by omega) le
    (by rw [← rem, Nat.div_add_mod'])

/-- For a multiple of k, split off the last full block. -/
theorem rounded_strict_dvd {n x k p : ℕ} (hr : 3 ≤ p) (fit : p < k) (hx : 0 < x)
    (le : x ≤ n) (small : x < k) (rem : n % k = 0) :
    x.choose p + rounded (n-x) k p < rounded n k p := by
  have split := Nat.div_add_mod' n k
  rw [rem, Nat.add_zero] at split
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (show n/k ≠ 0 by
    intro h
    rw [h, Nat.zero_mul] at split
    omega)
  rw [hq, Nat.succ_mul] at split
  have h := split_last q hr fit.le le_rfl hx small le split
  unfold rounded
  rw [rem, Nat.choose_eq_zero_of_lt (show 0 < p by omega), Nat.add_zero, hq, Nat.succ_mul]
  exact h

end Stars
