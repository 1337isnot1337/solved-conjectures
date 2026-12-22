import Conjectures.YanPengCoreLocal

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- The difference of the powers has at least r equal contributions at
the smaller endpoint. -/
theorem lower_difference {m n : ℝ} (p : 0 ≤ m) (h : m ≤ n) (r : ℕ) :
    r*(n-m)*m^(r-1) ≤ n^r - m^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ n,pow_succ m,Nat.succ_sub_one,Nat.cast_succ]
    have hh : r*(n-m)*m^r ≤ (n^r-m^r)*m := by
      cases r with
      | zero => simp
      | succ r =>
        have a := mul_le_mul_of_nonneg_right ih p
        rw [Nat.succ_sub_one,mul_assoc _ (m^r) m,← pow_succ] at a
        exact a
    linarith only [hh,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h r) (sub_nonneg.mpr h)]

theorem deficit_contradiction {A τ b n k : ℝ} (r : ℕ) (A0 : 0 ≤ A)
    (τ0 : 0 < τ) (n0 : 0 < n) (b0 : 0 < b) (b1 : b ≤ 1/8)
    (budget : r*A-τ/2 < r*A*(1-2*b)^(r-1))
    (kl : b*n ≤ k) (ku : k ≤ 2*b*n) (hr : 1 ≤ r) :
    A*(n-k)^r + k*((r*A-τ)*n^(r-1)) < (A-b*τ/2)*n^r := by
  have k0 : 0 < k := lt_of_lt_of_le (by positivity) kl
  have low : 0 ≤ 1-2*b := by linarith
  have le : (1-2*b)*n ≤ n-k := by linarith
  have m0 : 0 ≤ n-k := (mul_nonneg low n0.le).trans le
  have m1 : n-k ≤ n := sub_le_self _ k0.le
  have slope : (r*A-τ/2)*n^(r-1) < r*A*(n-k)^(r-1) := by
    refine (mul_lt_mul_of_pos_right budget (pow_pos n0 _)).trans_le ?_
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le _) (by positivity)
  have v := lower_difference m0 m1 r
  rw [sub_sub_cancel] at v
  have uk := mul_le_mul_of_nonneg_right kl (show 0 ≤ τ*n^(r-1) by positivity)
  have eq : n*n^(r-1) = n^r := by rw [← pow_succ',Nat.sub_add_cancel hr]
  linarith only [mul_lt_mul_of_pos_left slope k0,mul_le_mul_of_nonneg_left v A0,uk,
    congrArg (fun x => b*τ*x) eq]

end
end YanPengSparsePerfection.Turan
