import StarLocal

/-!
# Discrete convexity for the rounded clique bound

This is the numerical induction step in Ting-Wei Chao and Zichao Dong,
*A simple proof of the Gan–Loh–Sudakov conjecture*, proof of Theorem 1
assuming Lemma 2 (https://arxiv.org/pdf/2201.05181v2#page=2).
Here k is the maximum degree plus one and r is the clique size.
-/

namespace Stars

/-- Count r-cliques in disjoint complete graphs of order k and one remainder. -/
def rounded (n k r : ℕ) : ℕ := (n / k) * k.choose r + (n % k).choose r

theorem rounded_eval {a b k r : ℕ} (small : b < k) :
    rounded (a*k+b) k r = a*k.choose r + b.choose r := by
  unfold rounded
  rw [Nat.add_comm (a*k), Nat.add_mul_div_right _ _ (by omega : 0 < k),
    Nat.div_eq_of_lt small, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]

/-- Adding t vertices gives at least as many new cliques in the larger block.
Pascal's identity reduces each increment to monotonicity of choose. -/
private theorem choose_increment {a b r : ℕ} (h : a ≤ b) (t : ℕ) :
    (a+t).choose r + b.choose r ≤ (b+t).choose r + a.choose r := by
  cases r with
  | zero => simp
  | succ r =>
    induction t with
    | zero => simp [Nat.add_comm]
    | succ t ih =>
      rw [Nat.add_succ a t, Nat.add_succ b t, Nat.choose_succ_succ, Nat.choose_succ_succ]
      rw [Nat.add_assoc, Nat.add_assoc ((b+t).choose r)]
      exact Nat.add_le_add (Nat.choose_le_choose r (Nat.add_le_add_right h t)) ih

/-- Add a block of size x. If it fills the old remainder to capacity,
the unused vertices form the new remainder. -/
theorem rounded_step {n x k r : ℕ} (hx : x ≤ k) (pos : 0 < k) (hr : 1 ≤ r) :
    x.choose r + rounded n k r ≤ rounded (n+x) k r := by
  have rem := Nat.mod_lt n pos
  have split := Nat.div_add_mod' n k
  by_cases small : n%k + x < k
  · have grow := choose_increment (r := r) (Nat.zero_le (n%k)) x
    rw [Nat.zero_add, Nat.choose_eq_zero_of_lt (show 0 < r from hr)] at grow
    rw [show n+x = n/k*k + (n%k+x) by omega, rounded_eval small]
    unfold rounded
    omega
  · let s := n%k + x - k
    have grow := choose_increment (r := r) (show s ≤ n%k by unfold s; omega) (k - n%k)
    rw [show s + (k - n%k) = x by unfold s; omega, Nat.add_sub_of_le rem.le] at grow
    have hsum : n+x = (n/k).succ*k+s := by rw [Nat.succ_mul]; unfold s; omega
    rw [hsum, rounded_eval (show s < k by unfold s; omega), Nat.succ_mul]
    unfold rounded
    omega

end Stars
