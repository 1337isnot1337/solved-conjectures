import Conjectures.DukesInvolutionInversions.Recurrence

/-!
# The coefficient recurrence and elementary facts about the rows

`count_rec` is the coefficient form of Dukes's Proposition 2.8.  From it we get
`count n k = 0` for `k > n.choose 2` (the degree bound), `count n 0 = 1`,
`count n 1 = n - 1`, and the expansion of `gf n x` in powers of `x`.
-/

namespace DukesInvolutionInversions

open Finset Polynomial

lemma card_invols_filter {n k : ℕ} :
    ((invols n).filter fun w => invs w = k).card = count n k := by
  classical
  unfold count invols
  rw [filter_filter]

lemma coeff_gf (n k : ℕ) : (gf n (X : ℕ[X])).coeff k = count n k := by
  classical
  rw [gf, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [sum_boole, ← card_invols_filter]
  simp only [Nat.cast_id]
  congr 1
  exact filter_congr fun w _ => eq_comm

/-- Coefficient form of the recurrence. -/
lemma count_rec (n k : ℕ) :
    count (n+2) k = count (n+1) k +
      ∑ r ∈ range (n+1), if 2*r+1 ≤ k then count n (k - (2*r+1)) else 0 := by
  have h := congrArg (fun p : ℕ[X] => p.coeff k) (gf_rec n (X : ℕ[X]))
  simp only [coeff_add, coeff_gf, sum_mul, finsetSum_coeff, coeff_X_pow_mul'] at h
  rw [h]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun r => if 2*(n-r)+1 ≤ k then count n (k - (2*(n-r)+1)) else 0),
    ← sum_range_reflect]
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.mp hr
  have e : n - (n + 1 - 1 - r) = r := by omega
  rw [e]

lemma count_zero_n (k : ℕ) : count 0 k = if k = 0 then 1 else 0 := by
  have := coeff_gf 0 k
  rw [gf_zero, coeff_one] at this
  rw [← this]

lemma count_one_n (k : ℕ) : count 1 k = if k = 0 then 1 else 0 := by
  have := coeff_gf 1 k
  rw [gf_one, coeff_one] at this
  rw [← this]

lemma choose_two_succ_succ (n : ℕ) : (n+2).choose 2 = n.choose 2 + (2*n+1) := by
  have h1 := Nat.choose_succ_succ' (n+1) 1
  have h2 := Nat.choose_succ_succ' n 1
  simp only [Nat.choose_one_right, show 1 + 1 = 2 from rfl, show n + 1 + 1 = n + 2 from rfl] at h1 h2
  omega

/-- Degree bound: no involution of `Fin n` has more than `n.choose 2` inversions. -/
lemma count_eq_zero (n k : ℕ) (hk : n.choose 2 < k) : count n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [count_zero_n]; simp at hk; simp [show k ≠ 0 by omega]
    | 1, _ => rw [count_one_n]; simp at hk; simp [show k ≠ 0 by omega]
    | n+2, ih =>
      rw [count_rec]
      have h1 : (n+1).choose 2 ≤ (n+2).choose 2 := Nat.choose_le_choose 2 (by omega)
      rw [ih (n+1) (by omega) k (by omega)]
      rw [choose_two_succ_succ] at hk
      have : ∀ r ∈ range (n+1), (if 2*r+1 ≤ k then count n (k - (2*r+1)) else 0) = 0 := by
        intro r hr
        have := mem_range.mp hr
        split_ifs
        · exact ih n (by omega) _ (by omega)
        · rfl
      rw [sum_congr rfl this]; simp

lemma count_zero (n : ℕ) : count n 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [count_zero_n]
    | 1, _ => simp [count_one_n]
    | n+2, ih => rw [count_rec, ih (n+1) (by omega)]; simp

lemma count_one (n : ℕ) : count n 1 = n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [count_zero_n]
    | 1, _ => simp [count_one_n]
    | n+2, ih =>
      rw [count_rec, ih (n+1) (by omega), sum_range_succ', count_zero]
      have : ∀ r ∈ range n, (if 2*(r+1)+1 ≤ 1 then count n (1 - (2*(r+1)+1)) else 0) = 0 := by
        intro r _; split_ifs with h
        · exact absurd h (by omega)
        · rfl
      rw [sum_congr rfl this]; simp

lemma choose_two_succ (m : ℕ) : (m+1).choose 2 = m.choose 2 + m := by
  have h := Nat.choose_succ_succ' m 1
  simp only [Nat.choose_one_right, show 1 + 1 = 2 from rfl] at h
  omega

/-- The top coefficient: exactly one involution (the reversal) has `n.choose 2` inversions,
so the degree of the row is `n.choose 2`. -/
lemma count_top (n : ℕ) : count n (n.choose 2) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [count_zero_n]
    | 1, _ => simp [count_one_n]
    | n+2, ih =>
      have h1 : (n+2).choose 2 = n.choose 2 + (2*n+1) := choose_two_succ_succ n
      have h2 : (n+1).choose 2 = n.choose 2 + n := choose_two_succ n
      rw [count_rec, count_eq_zero (n+1) _ (by omega), zero_add, sum_range_succ]
      have h0 : ∀ r ∈ range n, (if 2*r+1 ≤ (n+2).choose 2 then
          count n ((n+2).choose 2 - (2*r+1)) else 0) = 0 := by
        intro r hr
        have := mem_range.mp hr
        split_ifs
        · exact count_eq_zero n _ (by omega)
        · rfl
      rw [sum_congr rfl h0, sum_const_zero, zero_add,
        show (n+2).choose 2 - (2*n+1) = n.choose 2 by omega, ih n (by omega)]
      simp only [show 2*n+1 ≤ (n+2).choose 2 by omega, ite_true]

/-- For odd `n ≥ 3` no involution has `n.choose 2 - 1` inversions. -/
lemma count_top_sub_one (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    count n (n.choose 2 - 1) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => omega
    | 1, _ => omega
    | 2, _ => omega
    | 3, _ =>
      rw [show Nat.choose 3 2 - 1 = 2 by decide, count_rec, count_rec]
      simp [sum_range_succ, count_zero_n, count_one_n]
    | n+4, ih =>
      have h1 : (n+4).choose 2 = (n+2).choose 2 + (2*(n+2)+1) := choose_two_succ_succ (n+2)
      have h2 : (n+3).choose 2 = (n+2).choose 2 + (n+2) := choose_two_succ (n+2)
      have h3 : (n+2).choose 2 = n.choose 2 + (2*n+1) := choose_two_succ_succ n
      rw [count_rec, count_eq_zero (n+3) _ (by omega), zero_add, sum_range_succ]
      have h0 : ∀ r ∈ range (n+2), (if 2*r+1 ≤ (n+4).choose 2 - 1 then
          count (n+2) ((n+4).choose 2 - 1 - (2*r+1)) else 0) = 0 := by
        intro r hr
        have := mem_range.mp hr
        split_ifs
        · exact count_eq_zero (n+2) _ (by omega)
        · rfl
      rw [sum_congr rfl h0, sum_const_zero, zero_add,
        show (n+4).choose 2 - 1 - (2*(n+2)+1) = (n+2).choose 2 - 1 by omega,
        ih (n+2) (by omega) (by omega) (by omega)]
      simp

lemma invs_le {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ invols n) : invs w ≤ n.choose 2 := by
  classical
  by_contra h
  have h0 := count_eq_zero n (invs w) (by omega)
  rw [← card_invols_filter, card_eq_zero, filter_eq_empty_iff] at h0
  exact h0 hw rfl

/-- The generating function as a polynomial with the coefficients `count n k`. -/
lemma gf_eq_sum {R : Type*} [CommSemiring R] (n M : ℕ) (hM : n.choose 2 < M) (x : R) :
    gf n x = ∑ k ∈ range M, (count n k : R) * x ^ k := by
  classical
  rw [gf, ← sum_fiberwise_of_maps_to (g := invs) (t := range M)
    (fun w hw => mem_range.mpr (lt_of_le_of_lt (invs_le hw) hM))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (fun w hw => by rw [(mem_filter.mp hw).2]), sum_const, nsmul_eq_mul,
    card_invols_filter]

lemma count_le_total (n k : ℕ) : count n k ≤ gf n (1 : ℕ) := by
  classical
  rw [← card_invols_filter, gf]
  simp only [one_pow, sum_const, smul_eq_mul, mul_one]
  exact card_filter_le _ _

lemma total_mono (n : ℕ) : gf n (1 : ℕ) ≤ gf (n+1) (1 : ℕ) := by
  rcases n with _ | n
  · rw [gf_zero, gf_one]
  · rw [gf_rec n (1 : ℕ)]; omega

lemma total_mono_le {m n : ℕ} (h : m ≤ n) : gf m (1 : ℕ) ≤ gf n (1 : ℕ) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (total_mono _)

end DukesInvolutionInversions
