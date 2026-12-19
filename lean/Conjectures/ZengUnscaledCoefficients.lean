import Conjectures.ZengUnscaledSeries

/-! # The original unscaled coefficients

We remove only the positive, degree-dependent common factor b(n).
The identities shift the row index and the parameter c separately.
-/

open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace ZengUnscaled

def poch (q c : ℝ) (k : ℕ) := ∏ i ∈ Finset.range k, (1 - c * q^i)

def denom (q c : ℝ) (k : ℕ) := poch q q k * poch q c k

def weight (q c : ℝ) (n k : ℕ) : ℝ :=
  q^(k*(k-1)) / (denom q c k * denom q c (n-k))

def row (q c : ℝ) (n : ℕ) := series n (weight q c n)

variable {q c : ℝ} {n k : ℕ}

theorem one_minus (h0 : 0 < q) (h1 : q < 1) (hc : c < 1) (k : ℕ) :
    0 < 1 - c * q^k :=
  sub_pos.mpr ((mul_lt_mul_of_pos_right hc (pow_pos h0 k)).trans_le
    (by rw [one_mul]; exact pow_le_one₀ h0.le h1.le))

theorem one_minus_pow (h0 : 0 < q) (h1 : q < 1) (k : ℕ) :
    0 < 1 - q^(k+1) := by
  simpa only [pow_succ', one_mul] using one_minus h0 h1 h1 k

theorem denom_pos (h0 : 0 < q) (h1 : q < 1) (hc : c < 1) (k : ℕ) :
    0 < denom q c k :=
  mul_pos (Finset.prod_pos (fun i _ => one_minus h0 h1 h1 i))
    (Finset.prod_pos (fun i _ => one_minus h0 h1 hc i))

theorem positive (h0 : 0 < q) (h1 : q < 1) (hc : c < 1) (n : ℕ) :
    Positive n (weight q c n) :=
  fun k _ => div_pos (pow_pos h0 _) (mul_pos (denom_pos h0 h1 hc k) (denom_pos h0 h1 hc (n-k)))

theorem row_cont (h0 : 0 < q) (h1 : q < 1) (n : ℕ) (x : ℝ) :
    ContinuousAt (fun c => row q c n x) 0 := by
  have hb (k : ℕ) : ContinuousAt (fun c => denom q c k) 0 := by
    unfold denom poch
    fun_prop
  unfold ContinuousAt row series
  refine tendsto_finsetSum _ fun i _ => ?_
  have hh := denom_pos h0 h1 (show (0 : ℝ) < 1 by norm_num)
  exact (continuousAt_const.div ((hb i).mul (hb (n-i))) (mul_pos (hh i) (hh (n-i))).ne').mul
    continuousAt_const

theorem denom_succ (q c : ℝ) (i : ℕ) :
    denom q c (i+1) = denom q c i * (1-q^(i+1)) * (1-c*q^i) := by
  simp only [denom, poch, Finset.prod_range_succ, pow_succ']
  ring

theorem vert (h0 : 0 < q) (h1 : q < 1) (hc : c < 1) (hk : k ≤ n) :
    (1-c*q^(n-k)) * ((1-q^(n+1-k)) * weight q c (n+1) k) = weight q c n k := by
  unfold weight
  rw [show n+1-k = n-k+1 by omega, denom_succ q c (n-k)]
  have hq := one_minus_pow h0 h1 (n-k)
  have hq' := one_minus h0 h1 hc (n-k)
  have hl := denom_pos h0 h1 hc k
  have hr := denom_pos h0 h1 hc (n-k)
  field_simp

theorem diag (h0 : 0 < q) (h1 : q < 1) (hc : c < 1) (n k : ℕ) :
    (1-c*q^k) * ((1-q^(k+1)) * weight q c (n+1) (k+1)) =
      (q^2)^k * weight q c n k := by
  have hexp : (k+1)*k = 2*k + k*(k-1) := by
    cases k with
    | zero => rfl
    | succ k => simp only [Nat.succ_sub_one]; ring
  unfold weight
  rw [Nat.add_sub_cancel k 1, show n+1-(k+1) = n-k by omega, hexp, pow_add, pow_mul, denom_succ q c k]
  have hq := one_minus_pow h0 h1 k
  have hq' := one_minus h0 h1 hc k
  have hl := denom_pos h0 h1 hc k
  have hr := denom_pos h0 h1 hc (n-k)
  field_simp
  rw [pow_succ, pow_add, pow_mul, pow_mul]
  ring

theorem shift_denom (q c : ℝ) (k : ℕ) :
    denom q (c*q) k * (1-c) = denom q c k * (1-c*q^k) := by
  have he : poch q (c*q) k * (1-c) = poch q c (k+1) := by
    unfold poch
    rw [Finset.prod_range_succ']
    simp only [pow_zero, mul_one, pow_succ', mul_assoc]
  unfold denom
  rw [mul_assoc, he, mul_assoc]
  unfold poch
  rw [Finset.prod_range_succ _ k]

theorem shift_param (h0 : 0 < q) (h1 : q < 1) (hc : c < 1) (n k : ℕ) :
    (1-c*q^(n-k)) * ((1-c*q^k) * weight q (c*q) n k) =
      (1-c)^2 * weight q c n k := by
  have he (j : ℕ) : denom q (c*q) j = denom q c j * (1-c*q^j) / (1-c) :=
    (eq_div_iff (sub_pos.mpr hc).ne').mpr (shift_denom q c j)
  have hl := denom_pos h0 h1 hc k
  have hr := denom_pos h0 h1 hc (n-k)
  have hq := one_minus h0 h1 hc k
  have hq' := one_minus h0 h1 hc (n-k)
  have ht := sub_pos.mpr hc
  unfold weight
  rw [he, he]
  field_simp

/-- Gaussian Pascal recurrence in the root-magnitude variable. -/
theorem base_step (h0 : 0 < q) (h1 : q < 1) (n : ℕ) (x : ℝ) :
    (1-q^(n+1)) * row q 0 (n+1) x = row q 0 n x - q^n * x * row q 0 n (q*x) := by
  let d := weight q 0 (n+1)
  let A (k : ℕ) := (1-q^(n+1-k)) * d k
  let B (k : ℕ) := q^(n+1-k) * ((1-q^k) * d k)
  have he : (1-q^(n+1)) * row q 0 (n+1) x = series (n+1) A x + series (n+1) B x := by
    unfold row series
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hh : q^(n+1) = q^(n+1-k) * q^k := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    change (1-q^(n+1)) * (d k * (-x)^k) = A k * (-x)^k + B k * (-x)^k
    unfold A B
    rw [hh]
    ring
  have heA : series (n+1) A x = row q 0 n x := by
    unfold row series
    rw [Finset.sum_range_succ _ (n+1)]
    have hz : A (n+1) = 0 := by simp [A]
    rw [hz, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hv := vert h0 h1 (show (0 : ℝ) < 1 by norm_num)
      (show k ≤ n from Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    simp only [zero_mul, sub_zero, one_mul] at hv
    rw [show A k = _ from hv]
  have heB : series (n+1) B x = -(q^n*x * row q 0 n (q*x)) := by
    unfold row series
    rw [Finset.sum_range_succ' _ (n+1), show B 0 = 0 by simp [B],
        zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hd := diag h0 h1 (show (0 : ℝ) < 1 by norm_num) n k
    simp only [zero_mul, sub_zero, one_mul] at hd
    have hpow : q^(n-k) * (q^2)^k = q^n * q^k := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have := Finset.mem_range.mp hk
      omega
    have hb : B (k+1) = q^(n-k) * ((q^2)^k * weight q 0 n k) := by
      unfold B d
      rw [Nat.add_sub_add_right, hd]
    rw [hb, ← mul_assoc (q^(n-k)), hpow, ← mul_neg q x, mul_pow, pow_succ]
    ring
  rw [he, heA, heB, sub_eq_add_neg]
end ZengUnscaled
