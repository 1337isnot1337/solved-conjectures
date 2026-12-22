import Conjectures.DukesRevstackAllOrders.Bulk
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The regime `t² ≥ 9 n`.

Here `S_n(t)` is the alternating sum of the terms `T_k = k^n e^(-kt)`. Let
`T_(s+1)` be a largest term. The product of its two neighbours is at most
`T_(s+1)² / 16`, and the terms farther out decay geometrically with ratio
`1/16`. At a zero of `F_n` the two neighbours have sum at least
`(17/20) T_(s+1)`, so they differ by at least `T_(s+1) / 2`, and this difference is
the main term of the derivative. -/

open Polynomial Filter
open scoped Nat

namespace DukesRevstackAllOrders

open DukesRevstack RossiPermutohedron

theorem nearTerm_nonneg (n : ℕ) (t : ℝ) (k : ℕ) : 0 ≤ nearTerm n t k := by
  unfold nearTerm; positivity

theorem nearTerm_zero {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : nearTerm n t 0 = 0 := by
  simp [nearTerm, show n ≠ 0 by omega]

theorem nearTerm_succ (n : ℕ) (t : ℝ) (k : ℕ) : nearTerm (n + 1) t k = k * nearTerm n t k := by
  unfold nearTerm; ring

/-- The exact form of log-concavity. -/
theorem nearTerm_logconcave (n : ℕ) (t : ℝ) (j : ℕ) :
    nearTerm n t (j + 2) * nearTerm n t j =
      (1 - 1 / ((j : ℝ) + 1) ^ 2) ^ n * nearTerm n t (j + 1) ^ 2 := by
  have h : (1 - 1 / ((j : ℝ) + 1) ^ 2) * ((j : ℝ) + 1) ^ 2 = ((j : ℝ) + 2) * j := by
    field_simp; ring
  simp only [nearTerm_geometric]
  push_cast
  calc
    _ = (((j : ℝ) + 2) * j) ^ n * (Real.exp (-t) ^ (j + 1)) ^ 2 := by rw [mul_pow]; ring
    _ = _ := by
      rw [← h, mul_pow]
      generalize 1 - 1 / ((j : ℝ) + 1) ^ 2 = u
      generalize (j : ℝ) + 1 = v
      ring

theorem exists_peak {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∃ s : ℕ, ∀ k, nearTerm n t k ≤ nearTerm n t (s + 1) := by
  have hlim := (nearTerm_summable n ht).tendsto_atTop_zero
  have hev : ∀ᶠ k in cocompact ℕ, nearTerm n t k ≤ nearTerm n t 1 := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact (hlim.eventually_lt_const (nearTerm_pos n t one_pos)).mono fun _ h => h.le
  obtain ⟨p, hp⟩ := (continuous_of_discreteTopology (f := nearTerm n t)).exists_forall_ge' 1 hev
  have hp0 : p ≠ 0 := by
    rintro rfl
    have h1 := hp 1
    rw [nearTerm_zero hn] at h1
    exact (nearTerm_pos n t one_pos).not_ge h1
  exact ⟨p - 1, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0)]⟩

/-- If `t² ≥ 9 n`, a largest term at the index `s + 1` has `9 s² ≤ n`. -/
theorem peak_small {n s : ℕ} (hn : 1 ≤ n) {t : ℝ} (h0 : 0 < t) (ht : 9 * (n : ℝ) ≤ t ^ 2)
    (hs : nearTerm n t s ≤ nearTerm n t (s + 1)) : 9 * s ^ 2 ≤ n := by
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · simp
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [nearTerm_ratio_right n t hpos] at hs
  have h1 : 1 ≤ (((s : ℝ) + 1) / s) ^ n * Real.exp (-t) :=
    le_of_mul_le_mul_right (by rwa [one_mul]) (nearTerm_pos n t hpos)
  have h2 : ((s : ℝ) + 1) / s ≤ Real.exp (1 / s) := by
    rw [add_div, div_self hs0.ne', add_comm]
    exact Real.add_one_le_exp _
  have h3 : (1 : ℝ) ≤ Real.exp (n * (1 / s) + -t) := by
    rw [Real.exp_add, Real.exp_nat_mul]
    refine h1.trans ?_
    gcongr
  have h4 : t ≤ n * (1 / s) := by linarith [Real.one_le_exp_iff.mp h3]
  have h5 : t * s ≤ n := by
    rw [mul_one_div, le_div_iff₀ hs0] at h4
    exact h4
  have h6 : (t * s) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  have h7 : (n : ℝ) * (9 * (s : ℝ) ^ 2) ≤ n * n := by
    nlinarith only [h6, mul_le_mul_of_nonneg_right ht (sq_nonneg (s : ℝ))]
  exact_mod_cast le_of_mul_le_mul_left h7 hn0

/-- The factor in `nearTerm_logconcave` is at most `1/16` up to the index after the peak. -/
theorem decay {n s j : ℕ} (hn : 128 ≤ n) (hs : 9 * s ^ 2 ≤ n) (hj : j ≤ s + 1) :
    (1 - 1 / ((j : ℝ) + 1) ^ 2) ^ n ≤ 1 / 16 := by
  have h1 : 3 * (j + 1) ^ 2 ≤ n := by
    have : (j + 1) ^ 2 ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rcases Nat.lt_or_ge s 4 with h | h
    · have : (s + 2) ^ 2 ≤ 5 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · nlinarith
  have h1' : 3 * ((j : ℝ) + 1) ^ 2 ≤ n := by exact_mod_cast h1
  have hle : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 := by
    rw [div_le_one₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h2 : 1 - 1 / ((j : ℝ) + 1) ^ 2 ≤ Real.exp (-(1 / ((j : ℝ) + 1) ^ 2)) :=
    Real.one_sub_le_exp_neg _
  have h3 : (3 : ℝ) ≤ n * (1 / ((j : ℝ) + 1) ^ 2) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; exact h1'
  have h4 : (16 : ℝ) ≤ Real.exp 3 := by
    have h := Real.exp_one_gt_d9
    have h5 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    calc
      (16 : ℝ) ≤ (27 / 10) ^ 3 := by norm_num
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ Real.exp (-(1 / ((j : ℝ) + 1) ^ 2)) ^ n := pow_le_pow_left₀ (by linarith) h2 n
    _ = Real.exp (-(n * (1 / ((j : ℝ) + 1) ^ 2))) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
    _ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
    _ = _ := by norm_num

/-! ### Geometric decay away from the peak -/

section Decay

variable {n s : ℕ} {t : ℝ}

/-- Decay to the right of the neighbour `s + 2` of the peak `s + 1`. -/
theorem right_decay (hn : 128 ≤ n) (hs : 9 * s ^ 2 ≤ n)
    (hp : ∀ k, nearTerm n t k ≤ nearTerm n t (s + 1)) (j : ℕ) :
    nearTerm n t (s + 2 + j) ≤ nearTerm n t (s + 1) * (1 / 16) ^ j := by
  have step (j : ℕ) : nearTerm n t (s + 2 + j + 1) ≤ 1 / 16 * nearTerm n t (s + 2 + j) := by
    induction j with
    | zero =>
      have h := nearTerm_logconcave n t (s + 1)
      have hd := decay hn hs (le_refl (s + 1))
      have h0 := nearTerm_pos n t (show 0 < s + 1 by omega)
      have h1 := nearTerm_nonneg n t (s + 2)
      have h2 := hp (s + 2)
      refine le_of_mul_le_mul_right ?_ h0
      change nearTerm n t (s + 1 + 2) * nearTerm n t (s + 1) ≤
        1 / 16 * nearTerm n t (s + 1 + 1) * nearTerm n t (s + 1)
      rw [h]
      calc
        _ ≤ 1 / 16 * nearTerm n t (s + 1 + 1) ^ 2 := by gcongr
        _ = 1 / 16 * nearTerm n t (s + 1 + 1) * nearTerm n t (s + 1 + 1) := by ring
        _ ≤ _ := by gcongr
    | succ j ih =>
      have h := nearTerm_logconcave n t (s + 2 + j)
      have h0 := nearTerm_pos n t (show 0 < s + 2 + j by omega)
      have h1 := nearTerm_nonneg n t (s + 2 + j + 1)
      have hle : (1 - 1 / (((s + 2 + j : ℕ) : ℝ) + 1) ^ 2) ^ n ≤ 1 := by
        have hx : 1 / (((s + 2 + j : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
          rw [div_le_one₀ (by positivity)]
          nlinarith [(Nat.cast_nonneg (s + 2 + j) : (0 : ℝ) ≤ ((s + 2 + j : ℕ) : ℝ))]
        have hy : 0 ≤ 1 / (((s + 2 + j : ℕ) : ℝ) + 1) ^ 2 := by positivity
        exact pow_le_one₀ (by linarith) (by linarith)
      refine le_of_mul_le_mul_right ?_ h0
      change nearTerm n t (s + 2 + j + 2) * nearTerm n t (s + 2 + j) ≤
        1 / 16 * nearTerm n t (s + 2 + j + 1) * nearTerm n t (s + 2 + j)
      rw [h]
      calc
        _ ≤ 1 * nearTerm n t (s + 2 + j + 1) ^ 2 := by gcongr
        _ = nearTerm n t (s + 2 + j + 1) * nearTerm n t (s + 2 + j + 1) := by ring
        _ ≤ nearTerm n t (s + 2 + j + 1) * (1 / 16 * nearTerm n t (s + 2 + j)) := by gcongr
        _ = _ := by ring
  induction j with
  | zero => simpa using hp (s + 2)
  | succ j ih =>
    calc
      _ ≤ 1 / 16 * nearTerm n t (s + 2 + j) := step j
      _ ≤ 1 / 16 * (nearTerm n t (s + 1) * (1 / 16) ^ j) := by gcongr
      _ = _ := by ring

/-- Decay to the left of the neighbour `s` of the peak `s + 1`. -/
theorem left_decay (hn : 128 ≤ n) (hs : 9 * s ^ 2 ≤ n)
    (hp : ∀ k, nearTerm n t k ≤ nearTerm n t (s + 1)) (j : ℕ) (hj : j ≤ s) :
    nearTerm n t (s - j) ≤ nearTerm n t (s + 1) * (1 / 16) ^ j := by
  have step (j : ℕ) (hj : j ≤ s) : nearTerm n t (s - j) ≤ nearTerm n t (s - j + 1) ∧
      (j + 1 ≤ s → nearTerm n t (s - (j + 1)) ≤ 1 / 16 * nearTerm n t (s - j)) := by
    have second (i : ℕ) (hi : i + 1 ≤ s) (hle : nearTerm n t (i + 1) ≤ nearTerm n t (i + 2)) :
        nearTerm n t i ≤ 1 / 16 * nearTerm n t (i + 1) := by
      have h := nearTerm_logconcave n t i
      have hd := decay hn hs (show i ≤ s + 1 by omega)
      have h0 := nearTerm_pos n t (show 0 < i + 2 by omega)
      have h1 := nearTerm_nonneg n t (i + 1)
      refine le_of_mul_le_mul_left ?_ h0
      rw [h]
      calc
        _ ≤ 1 / 16 * nearTerm n t (i + 1) ^ 2 := by gcongr
        _ = 1 / 16 * nearTerm n t (i + 1) * nearTerm n t (i + 1) := by ring
        _ ≤ 1 / 16 * nearTerm n t (i + 1) * nearTerm n t (i + 2) := by gcongr
        _ = _ := by ring
    have conv (j : ℕ) (hj : j + 1 ≤ s) (h : nearTerm n t (s - j) ≤ nearTerm n t (s - j + 1)) :
        nearTerm n t (s - (j + 1)) ≤ 1 / 16 * nearTerm n t (s - j) := by
      have e : s - j = s - (j + 1) + 1 := by omega
      rw [e] at h ⊢
      exact second _ (by omega) h
    induction j with
    | zero => exact ⟨by simpa using hp s, fun h => conv 0 h (by simpa using hp s)⟩
    | succ j ih =>
      have h1 := (ih (by omega)).2 hj
      have h2 : nearTerm n t (s - (j + 1)) ≤ nearTerm n t (s - (j + 1) + 1) := by
        rw [show s - (j + 1) + 1 = s - j by omega]
        linarith [nearTerm_nonneg n t (s - j)]
      exact ⟨h2, fun h => conv (j + 1) h h2⟩
  induction j with
  | zero => simpa using hp s
  | succ j ih =>
    calc
      _ ≤ 1 / 16 * nearTerm n t (s - j) := (step j (by omega)).2 hj
      _ ≤ 1 / 16 * (nearTerm n t (s + 1) * (1 / 16) ^ j) := by
        have := ih (by omega)
        gcongr
      _ = _ := by ring

end Decay

/-- A series with three central terms and two dominated tails. -/
theorem three_term_split {f c : ℕ → ℝ} {C : ℝ} (s : ℕ) (hf : Summable f) (hc : HasSum c C)
    (hc0 : ∀ j, 0 ≤ c j) (hL : ∀ j, j + 1 ≤ s → |f (s - (j + 1))| ≤ c j)
    (hR : ∀ j, |f (s + 3 + j)| ≤ c j) :
    |∑' k, f k - (f s + f (s + 1) + f (s + 2))| ≤ 2 * C := by
  have h1 := hf.sum_add_tsum_nat_add (s + 3)
  have h2 : |∑' k, f (k + (s + 3))| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hc fun j => ?_
    rw [Real.norm_eq_abs, add_comm j]
    exact hR j
  have h3 : |∑ k ∈ Finset.range s, f k| ≤ C := by
    rw [← Finset.sum_range_reflect]
    calc
      _ ≤ ∑ j ∈ Finset.range s, |f (s - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range s, c j := Finset.sum_le_sum fun j hj => by
        have hj' := Finset.mem_range.mp hj
        rw [show s - 1 - j = s - (j + 1) by omega]
        exact hL j (by omega)
      _ ≤ C := sum_le_hasSum _ (fun j _ => hc0 j) hc
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at h1
  rw [← h1]
  have e : ∑ x ∈ Finset.range s, f x + f s + f (s + 1) + f (s + 2) + ∑' k, f (k + (s + 3)) -
      (f s + f (s + 1) + f (s + 2)) = ∑ x ∈ Finset.range s, f x + ∑' k, f (k + (s + 3)) := by ring
  rw [e]
  linarith [abs_add_le (∑ x ∈ Finset.range s, f x) (∑' k, f (k + (s + 3)))]

theorem hasSum_geom : HasSum (fun j : ℕ => (1 / 16 : ℝ) ^ (j + 1)) (1 / 15) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 16)
  convert h using 1
  · funext j; ring
  · norm_num

theorem hasSum_geom_weight :
    HasSum (fun j : ℕ => ((j : ℝ) + 2) * (1 / 16 : ℝ) ^ (j + 1)) (31 / 225) := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 16 : ℝ))
    (by norm_num)).mul_left (1 / 16)
  have h2 := hasSum_geom.mul_left 2
  convert h1.add h2 using 1
  · funext j; ring
  · norm_num

/-! ### The product terms -/

theorem split_power (c d i j : ℕ) (h1 : d ≤ c + 2) (h2 : c ≤ d + 2) :
    2 ^ (c + d) * (i ^ c * j ^ d) ≤ 4 * (i + j) ^ (c + d) := by
  have aux (c e i j : ℕ) (he : e ≤ 2) :
      2 ^ (c + (c + e)) * (i ^ c * j ^ (c + e)) ≤ 4 * (i + j) ^ (c + (c + e)) := by
    have h3 : (4 * (i * j)) ^ c ≤ ((i + j) ^ 2) ^ c :=
      Nat.pow_le_pow_left (by zify; nlinarith [sq_nonneg ((i : ℤ) - j)]) c
    have h4 : 2 ^ e ≤ 4 := by interval_cases e <;> norm_num
    have h5 : j ^ e ≤ (i + j) ^ e := Nat.pow_le_pow_left (by omega) e
    calc
      _ = 2 ^ e * ((4 * (i * j)) ^ c * j ^ e) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ 4 * (((i + j) ^ 2) ^ c * (i + j) ^ e) := by gcongr
      _ = _ := by rw [← pow_mul]; ring
  rcases Nat.le_total c d with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    exact aux c e i j (by omega)
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have := aux d e j i (by omega)
    rw [add_comm (d + e) d, mul_comm (i ^ (d + e)), add_comm i j]
    exact this

theorem abs_S_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    |S m t| ≤ ∑' k : ℕ, nearTerm m t k := by
  rw [S_series m hm ht]
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (nearTerm_summable m ht).hasSum fun k => ?_
  simp [abs_of_nonneg (nearTerm_nonneg m t k)]

theorem summable_weighted (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ => ((k : ℝ) + 1) * nearTerm n t k := by
  refine ((nearTerm_summable (n + 1) ht).add (nearTerm_summable n ht)).congr fun k => ?_
  rw [nearTerm_succ]; ring

/-- The convolution bound for two orders that differ by at most two. -/
theorem convolution_bound {c d : ℕ} (h1 : d ≤ c + 2) (h2 : c ≤ d + 2) {t : ℝ} (ht : 0 < t) :
    2 ^ (c + d) * ((∑' k : ℕ, nearTerm c t k) * ∑' k : ℕ, nearTerm d t k) ≤
      4 * ∑' k : ℕ, ((k : ℝ) + 1) * nearTerm (c + d) t k := by
  have hc := (nearTerm_summable c ht).norm
  have hd := (nearTerm_summable d ht).norm
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hc hd, ← tsum_mul_left,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_)
    ((summable_norm_sum_mul_antidiagonal_of_summable_norm hc hd).of_norm.mul_left _)
    ((summable_weighted (c + d) ht).mul_left 4)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _x ∈ Finset.antidiagonal k, 4 * nearTerm (c + d) t k := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := Finset.mem_antidiagonal.mp hx
      have h := split_power c d x.1 x.2 h1 h2
      have h' : (2 : ℝ) ^ (c + d) * ((x.1 : ℝ) ^ c * (x.2 : ℝ) ^ d) ≤
          4 * ((x.1 : ℝ) + x.2) ^ (c + d) := by exact_mod_cast h
      have hk : (k : ℝ) = x.1 + x.2 := by exact_mod_cast hx'.symm
      unfold nearTerm
      calc
        _ = 2 ^ (c + d) * ((x.1 : ℝ) ^ c * (x.2 : ℝ) ^ d) *
            Real.exp (-((x.1 : ℝ) + x.2) * t) := by
          rw [show -((x.1 : ℝ) + x.2) * t = -(x.1 : ℝ) * t + -(x.2 : ℝ) * t by ring, Real.exp_add]
          ring
        _ ≤ 4 * ((x.1 : ℝ) + x.2) ^ (c + d) * Real.exp (-((x.1 : ℝ) + x.2) * t) := by gcongr
        _ = _ := by rw [hk]; ring
    _ = _ := by
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      push_cast
      ring

/-- The derivative estimate at a zero of `F_n` when `t² ≥ 9 n`. -/
theorem endpoint_dominated {n : ℕ} (hn : 128 ≤ n) {t : ℝ} (h0 : 0 < t)
    (ht : 9 * (n : ℝ) ≤ t ^ 2)
    (hF : S n t + S (leftSize n) t * S (rightSize n) t = 0) :
    |S (leftSize n) t * S (rightSize n + 1) t| <
      |S (n + 1) t + S (leftSize n + 1) t * S (rightSize n) t +
        S (leftSize n) t * S (rightSize n + 1) t| := by
  obtain ⟨s, hp⟩ := exists_peak (show 1 ≤ n by omega) h0
  have hs := peak_small (by omega) h0 ht (hp s)
  have hpos := nearTerm_pos n t (show 0 < s + 1 by omega)
  have hR := right_decay hn hs hp
  have hL := left_decay hn hs hp
  have hTx := nearTerm_nonneg n t s
  have hTy := nearTerm_nonneg n t (s + 2)
  have hxp := hp s
  have hyp := hp (s + 2)
  have hxy : nearTerm n t (s + 2) * nearTerm n t s ≤ 1 / 16 * nearTerm n t (s + 1) ^ 2 := by
    rw [nearTerm_logconcave]
    have := decay hn hs (show s ≤ s + 1 by omega)
    gcongr
  have hsum := nearTerm_summable n h0
  have hsumw := summable_weighted n h0
  set T := nearTerm n t with hT
  have hT0 (k : ℕ) : 0 ≤ T k := nearTerm_nonneg n t k
  -- first series
  have hsgn (k : ℕ) : |(-1 : ℝ) ^ (k + 1)| = 1 := by simp
  have hf1 : Summable fun k : ℕ => (-1 : ℝ) ^ (k + 1) * T k :=
    Summable.of_norm_bounded hsum fun k => by
      rw [Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_nonneg (hT0 k)]
  have hf1' : Summable fun k : ℕ => (-1 : ℝ) ^ (k + 1) * nearTerm (n + 1) t k :=
    Summable.of_norm_bounded (nearTerm_summable (n + 1) h0) fun k => by
      rw [Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_nonneg (nearTerm_nonneg _ _ k)]
  have g1 := three_term_split s hf1 (hasSum_geom.mul_left (T (s + 1)))
    (fun j => by positivity)
    (fun j hj => by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg (hT0 _)]; exact hL (j + 1) hj)
    (fun j => by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg (hT0 _), show s + 3 + j = s + 2 + (j + 1) by ring]
      exact hR (j + 1))
  rw [← S_series n (by omega) h0] at g1
  -- second series
  have hf2 : Summable fun k : ℕ => ((s : ℝ) + 1 - k) * ((-1 : ℝ) ^ (k + 1) * T k) := by
    refine ((hf1.mul_left ((s : ℝ) + 1)).sub hf1').congr fun k => ?_
    rw [nearTerm_succ]; ring
  have hf2sum : ∑' k : ℕ, ((s : ℝ) + 1 - k) * ((-1 : ℝ) ^ (k + 1) * T k) =
      ((s : ℝ) + 1) * S n t - S (n + 1) t := by
    rw [S_series n (by omega) h0, S_series (n + 1) (by omega) h0, ← tsum_mul_left,
      ← (hf1.mul_left ((s : ℝ) + 1)).tsum_sub hf1']
    refine tsum_congr fun k => ?_
    rw [nearTerm_succ]; ring
  have g2 := three_term_split s hf2 (hasSum_geom_weight.mul_left (T (s + 1)))
    (fun j => by positivity)
    (fun j hj => by
      have h := hL (j + 1) hj
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg (hT0 _), Nat.cast_sub hj,
        show (s : ℝ) + 1 - (s - ((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 2 by push_cast; ring,
        abs_of_nonneg (by positivity)]
      calc
        _ ≤ ((j : ℝ) + 2) * (T (s + 1) * (1 / 16) ^ (j + 1)) := by gcongr
        _ = _ := by ring)
    (fun j => by
      have h := hR (j + 1)
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg (hT0 _),
        show (s : ℝ) + 1 - ((s + 3 + j : ℕ) : ℝ) = -((j : ℝ) + 2) by push_cast; ring,
        abs_neg, abs_of_nonneg (by positivity), show s + 3 + j = s + 2 + (j + 1) by ring]
      calc
        _ ≤ ((j : ℝ) + 2) * (T (s + 1) * (1 / 16) ^ (j + 1)) := by gcongr
        _ = _ := by ring)
  rw [hf2sum] at g2
  -- the weighted sum of all terms
  have g3 := three_term_split s hsumw
    (((hasSum_geom.mul_left ((s : ℝ) + 2)).add hasSum_geom_weight).mul_left (T (s + 1)))
    (fun j => by positivity)
    (fun j hj => by
      have h := hL (j + 1) hj
      rw [abs_mul, abs_of_nonneg (hT0 _), abs_of_nonneg (by positivity), Nat.cast_sub hj]
      calc
        _ ≤ ((s : ℝ) + 2 + (j + 2)) * (T (s + 1) * (1 / 16) ^ (j + 1)) := by
          refine mul_le_mul ?_ h (hT0 _) (by positivity)
          push_cast
          linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        _ = _ := by ring)
    (fun j => by
      have h := hR (j + 1)
      rw [abs_mul, abs_of_nonneg (hT0 _), abs_of_nonneg (by positivity),
        show s + 3 + j = s + 2 + (j + 1) by ring]
      calc
        _ ≤ ((s : ℝ) + 2 + (j + 2)) * (T (s + 1) * (1 / 16) ^ (j + 1)) := by
          refine mul_le_mul ?_ h (hT0 _) (by positivity)
          push_cast
          linarith
        _ = _ := by ring)
  set W : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * T k with hW
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hWle : W ≤ 4 * ((s : ℝ) + 2) * T (s + 1) := by
    have h := (abs_le.mp g3).2
    push_cast at h
    have e1 : ((s : ℝ) + 1) * T s ≤ ((s : ℝ) + 1) * T (s + 1) := by gcongr
    have e2 : ((s : ℝ) + 2 + 1) * T (s + 2) ≤ ((s : ℝ) + 2 + 1) * T (s + 1) := by gcongr
    have e3 : 0 ≤ (s : ℝ) * T (s + 1) := by positivity
    linarith only [h, e1, e2, e3, hpos]
  -- the products
  have hsz := split_size_add (show 0 < n by omega)
  have ha : 1 ≤ leftSize n := by unfold leftSize; omega
  have hb : 1 ≤ rightSize n := by unfold rightSize; omega
  have hab : leftSize n ≤ rightSize n := by unfold leftSize rightSize; omega
  have hba : rightSize n ≤ leftSize n + 1 := by unfold leftSize rightSize; omega
  set a := leftSize n
  set b := rightSize n
  set ε : ℝ := T (s + 1) / (100 * ((n : ℝ) + 10)) with hε
  have hε0 : 0 < ε := by positivity
  have hsn : (s : ℝ) ≤ n := by
    exact_mod_cast (show s ≤ n by nlinarith)
  have hprod {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hcd : c + d = n) (h1 : d ≤ c + 2)
      (h2 : c ≤ d + 2) :
      (∑' k : ℕ, nearTerm c t k) * ∑' k : ℕ, nearTerm d t k ≤ ε := by
    have h := convolution_bound h1 h2 h0
    rw [hcd] at h
    have hbig : 100000 * ((n : ℝ) + 1) ^ 5 ≤ 2 ^ n := by exact_mod_cast pow_two_big n hn
    have hnr : (128 : ℝ) ≤ n := by exact_mod_cast hn
    have hbig' : 1600 * ((n : ℝ) + 10) * (n + 2) ≤ 2 ^ n := by
      refine le_trans ?_ hbig
      have : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 5 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith only [this, hnr]
    have hW' : 4 * W ≤ 2 ^ n * ε := by
      have e1 : 4 * W ≤ 16 * ((n : ℝ) + 2) * T (s + 1) := by
        have : ((s : ℝ) + 2) * T (s + 1) ≤ ((n : ℝ) + 2) * T (s + 1) := by gcongr
        linarith only [this, hWle]
      refine e1.trans ?_
      rw [hε, mul_div_assoc', le_div_iff₀ (by positivity)]
      calc
        _ = 1600 * ((n : ℝ) + 10) * (n + 2) * T (s + 1) := by ring
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_left (h.trans hW') (by positivity)
  have hA0 (c : ℕ) : 0 ≤ ∑' k : ℕ, nearTerm c t k := tsum_nonneg (nearTerm_nonneg c t)
  have hmul {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) : |S c t * S d t| ≤
      (∑' k : ℕ, nearTerm c t k) * ∑' k : ℕ, nearTerm d t k := by
    rw [abs_mul]
    exact mul_le_mul (abs_S_le hc h0) (abs_S_le hd h0) (abs_nonneg _) (hA0 c)
  have p1 : |S a t * S (b + 1) t| ≤ ε :=
    (hmul ha (by omega)).trans (hprod ha (by omega) (by omega) (by omega) (by omega))
  have p2 : |S (a + 1) t * S b t| ≤ ε :=
    (hmul (by omega) hb).trans (hprod (by omega) hb (by omega) (by omega) (by omega))
  have p3 : |S a t * S b t| ≤ ε := by
    refine (hmul ha hb).trans (le_trans ?_
      (hprod ha (show 1 ≤ b + 1 by omega) (by omega) (by omega) (by omega)))
    refine mul_le_mul_of_nonneg_left ?_ (hA0 a)
    refine (nearTerm_summable b h0).tsum_le_tsum (fun k => ?_) (nearTerm_summable (b + 1) h0)
    rw [nearTerm_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [nearTerm_zero hb]; simp
    · exact le_mul_of_one_le_left (nearTerm_nonneg b t k) (by exact_mod_cast hk)
  -- comparison
  have hε1 : ((s : ℝ) + 10) * ε ≤ T (s + 1) / 100 := by
    calc
      _ ≤ ((n : ℝ) + 10) * ε := by gcongr
      _ = _ := by rw [hε]; field_simp
  have hsε : 0 ≤ (s : ℝ) * ε := by positivity
  clear_value ε W T a b
  set x := T s
  set y := T (s + 2)
  set p := T (s + 1)
  have hSn : |S n t| ≤ ε := by
    rw [show S n t = -(S a t * S b t) by linarith only [hF], abs_neg]; exact p3
  have eσ : (-1 : ℝ) ^ (s + 1 + 1) = -(-1) ^ (s + 1) := by ring
  have eσ2 : (-1 : ℝ) ^ (s + 2 + 1) = (-1) ^ (s + 1) := by ring
  rw [eσ, eσ2] at g1 g2
  push_cast at g2
  have hxysum : 85 / 100 * p ≤ x + y := by
    have h1 := abs_le.mp g1
    have h2 := abs_le.mp hSn
    rcases neg_one_pow_eq_or ℝ (s + 1) with h | h <;> rw [h] at h1 <;>
      linarith only [h1.1, h1.2, h2.1, h2.2, hε1, hsε, hε0, hpos]
  have hdiff : 1 / 2 * p ≤ |x - y| := by
    refine (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp ?_
    rw [sq_abs]
    have h1 : (85 / 100 * p) ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ (by positivity) hxysum 2
    nlinarith only [h1, hxy, sq_nonneg p]
  have hmain : 1 / 5 * p ≤ |((s : ℝ) + 1) * S n t - S (n + 1) t| := by
    have h1 := abs_le.mp g2
    have h3 := neg_abs_le (((s : ℝ) + 1) * S n t - S (n + 1) t)
    have h4 := le_abs_self (((s : ℝ) + 1) * S n t - S (n + 1) t)
    rcases abs_cases (x - y) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> rw [h5] at hdiff <;>
    rcases neg_one_pow_eq_or ℝ (s + 1) with h | h <;> rw [h] at h1 <;>
      linarith only [h1.1, h1.2, h3, h4, hdiff, hpos]
  have hsSn : |((s : ℝ) + 1) * S n t| ≤ ((s : ℝ) + 1) * ε := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
  have q1 := abs_le.mp p1
  have q2 := abs_le.mp p2
  have q3 := abs_le.mp hsSn
  have r1 := neg_abs_le (S (n + 1) t + S (a + 1) t * S b t + S a t * S (b + 1) t)
  have r2 := le_abs_self (S (n + 1) t + S (a + 1) t * S b t + S a t * S (b + 1) t)
  refine p1.trans_lt ?_
  rcases abs_cases (((s : ℝ) + 1) * S n t - S (n + 1) t) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] at hmain <;>
    linarith only [hmain, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, r1, r2, hε1, hε0, hpos]

end DukesRevstackAllOrders
