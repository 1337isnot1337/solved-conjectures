import Conjectures.ZengUnscaledDilation

/-! # Alternating polynomial sums and dilation identities -/

open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace ZengUnscaled


def series (n : ℕ) (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), d k * (-x)^k

def Positive (n : ℕ) (d : ℕ → ℝ) : Prop := ∀ k ≤ n, 0 < d k

variable {n : ℕ} {d : ℕ → ℝ}

theorem series_degree (n : ℕ) (d : ℕ → ℝ) : DegreeBound n (series n d) := by
  refine ⟨∑ k ∈ Finset.range (n+1), C (d k) * (-X)^k, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow, natDegree_neg, natDegree_X, mul_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · intro x
    simp [eval_finsetSum, series]

theorem series_zero (n : ℕ) (d : ℕ → ℝ) : series n d 0 = d 0 := by
  simp [series, Finset.sum_range_succ']

theorem Positive.start (h : Positive n d) : 0 < series n d 0 :=
  (series_zero n d).symm ▸ h 0 (Nat.zero_le _)

theorem Positive.far (h : Positive n d) : Far n (series n d) := by
  intro b
  cases n with
  | zero => exact ⟨b+1, by linarith, by simpa [Sign, series] using h 0 le_rfl⟩
  | succ n =>
    let w := ∑ k ∈ Finset.range (n+1), d k
    obtain ⟨x, hx⟩ := exists_gt (max b (max 1 (w / d (n+1))))
    obtain ⟨hb, hx1, hx2⟩ := (max_lt_iff.mp hx).imp_right (fun a => max_lt_iff.mp a)
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hsmall : |series n d x| ≤ w * x^n := by
      unfold series w
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro k hk
      have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hd := (h k (by omega)).le
      rw [abs_mul, abs_of_nonneg hd, abs_pow, abs_neg, abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le hk') hd
    have hl : w * x^n < d (n+1) * x^(n+1) := by
      have h' := (div_lt_iff₀ (h (n+1) le_rfl)).mp hx2
      convert mul_lt_mul_of_pos_right h' (by positivity : 0 < x^n) using 1
      ring
    have hm : (-1 : ℝ)^(n+1) * (d (n+1) * (-x)^(n+1)) = d (n+1) * x^(n+1) := by
      rw [mul_left_comm, ← mul_pow, neg_one_mul, neg_neg]
    have hs : |(-1 : ℝ)^(n+1) * series n d x| < d (n+1) * x^(n+1) := by
      simpa [abs_mul, abs_pow] using hsmall.trans_lt hl
    refine ⟨x, hb, ?_⟩
    have he : series (n+1) d x = series n d x + d (n+1) * (-x)^(n+1) :=
      Finset.sum_range_succ _ _
    rw [Sign, he, mul_add, hm]
    linarith [(abs_lt.mp hs).1]

theorem forward_identity (n : ℕ) (d : ℕ → ℝ) (q a x : ℝ) :
    series n (fun k => (1-a*q^k) * d k) x =
      series n d x - a * series n d (q*x) := by
  unfold series
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_neg, mul_pow]
  ring

theorem backward_identity (n : ℕ) (d : ℕ → ℝ) {q : ℝ} (h0 : 0 < q) (a x : ℝ) :
    series n (fun k => (1-a*q^(n-k)) * d k) x =
      series n d x - (a*q^n) * series n d (x/q) := by
  unfold series
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  dsimp only
  rw [← neg_div, div_pow, pow_sub₀ _ h0.ne' hn]
  ring

theorem trim_identity (n : ℕ) (d : ℕ → ℝ) {q : ℝ} (h0 : 0 < q) (x : ℝ) :
    series n (fun k => (1-q^(n+1-k)) * d k) x =
      series (n+1) d x - q^(n+1) * series (n+1) d (x/q) := by
  have he := backward_identity (n+1) d h0 1 x
  simp only [one_mul] at he
  rw [← he]
  unfold series
  rw [Finset.sum_range_succ _ (n+1)]
  simp

theorem shift_identity (n : ℕ) (d : ℕ → ℝ) (q x : ℝ) :
    x * series n (fun k => (1-q^(k+1)) * d (k+1)) x =
      series (n+1) d (q*x) - series (n+1) d x := by
  unfold series
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ' _ (n+1)]
  simp only [pow_zero, mul_one, sub_self, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_neg, mul_pow]
  ring
end ZengUnscaled
