import Conjectures.GriffithsRestrictedSums.Average
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# The number of singleton pairs in a uniform subset

`q N j s` is the probability of `s` singleton pairs. We show that its largest value is at least of
order `1 / √N`, locate the maximizer `mode N j`, and show that `q` is asymptotically constant on
bounded even shifts of the maximizer.
-/

namespace GriffithsRestrictedSums

open Finset Filter Topology

lemma M_ratio (N t a : ℕ) : (M N (t + 2) a : ℝ) * ((t + 1) * (t + 2)) =
    M N t (a + 1) * ((2 * a + 2) * (2 * N - 2 * t - 2 * a - 2)) := by
  have h1 := M_rec_succ N t a
  unfold M
  by_cases h : t + 2 ≤ N
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h1 := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq (n + (t + 2)) (t + 1))
    have h2 := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq (n + (t + 2)) t)
    have h3 := congrArg (fun x : ℕ => (x : ℝ)) (Nat.add_one_mul_choose_eq (n + 1) a)
    have h4 := mul_choose_pred (n + 1) a
    rw [show n + (t + 2) - (t + 1) = n + 1 by omega] at h1
    rw [show n + (t + 2) - t = n + 2 by omega] at h2 ⊢
    rw [show n + (t + 2) - (t + 2) = n by omega]
    simp only [Nat.add_sub_cancel] at h4
    push_cast at h1 h2 h3 h4 ⊢
    rw [show t + 1 + 1 = t + 2 by ring] at h1
    rw [show n + 1 + 1 = n + 2 by ring] at h3
    have e1 : ((n + (t + 2)).choose (t + 2) : ℝ) * ((t + 1) * (t + 2)) =
        (n + (t + 2)).choose t * ((n + 2) * (n + 1)) := by
      linear_combination (t + 1 : ℝ) * h1 + (n + 1 : ℝ) * h2
    have e2 : (n.choose a : ℝ) * ((n + 2) * (n + 1)) =
        (n + 2).choose (a + 1) * ((a + 1) * (n + 1 - a)) := by
      linear_combination (n + 2 : ℝ) * h4 + (n + 1 - a : ℝ) * h3
    rw [pow_add]
    linear_combination (n.choose a : ℝ) * 2 ^ t * 4 * e1 +
      ((n + (t + 2)).choose t : ℝ) * 2 ^ t * 4 * e2
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < t + 2)]
    rcases (by omega : N = t + 1 ∨ N ≤ t) with rfl | h
    · rcases a with _ | a
      · simp; right; ring
      · rw [show t + 1 - t = 1 by omega, Nat.choose_eq_zero_of_lt (by omega : 1 < a + 1 + 1)]
        simp
    · rw [show N - t = 0 by omega]; simp

lemma cnt_ratio (N j s : ℕ) : (cnt N j (s + 2) : ℝ) * ((s + 1) * (s + 2)) =
    cnt N j s * ((j - s) * (2 * N - j - s)) := by
  unfold cnt
  by_cases h : s + 2 ≤ j ∧ (j - (s + 2)) % 2 = 0
  · obtain ⟨a, rfl⟩ : ∃ a, j = s + 2 + 2 * a := ⟨(j - (s + 2)) / 2, by omega⟩
    rw [ite_eq_left h, ite_eq_left (by omega)]
    rw [show (s + 2 + 2 * a - (s + 2)) / 2 = a by omega,
      show (s + 2 + 2 * a - s) / 2 = a + 1 by omega, M_ratio]
    push_cast; ring
  · rw [ite_eq_right h]
    by_cases h' : s ≤ j ∧ (j - s) % 2 = 0
    · have : s = j := by omega
      subst this
      simp
    · rw [ite_eq_right h']; simp

lemma q_ratio (N j s : ℕ) : q N j (s + 2) * ((s + 1) * (s + 2)) =
    q N j s * ((j - s) * (2 * N - j - s)) := by
  unfold q
  rw [div_mul_eq_mul_div, cnt_ratio, div_mul_eq_mul_div]

lemma q_nonneg (N j s : ℕ) : 0 ≤ q N j s := by unfold q; positivity

lemma q_of_gt {N j s : ℕ} (h : j < s) : q N j s = 0 := by simp [q, cnt_of_gt h]

lemma q_parity {N j s : ℕ} (h : (j - s) % 2 ≠ 0) : q N j s = 0 := by
  unfold q cnt; rw [ite_eq_right (by tauto)]; simp

lemma balance (N j K : ℕ) (hK : j < K) (f : ℕ → ℝ) :
    ∑ s ∈ range (K + 2), q N j s * (f s * ((j - s) * (2 * N - j - s))) =
      ∑ s ∈ range (K + 2), q N j s * (f (s - 2) * (s * (s - 1))) := by
  rw [sum_range_succ, sum_range_succ, q_of_gt (by omega : j < K + 1), q_of_gt hK]
  rw [sum_range_succ' _ (K + 1), sum_range_succ' _ K]
  simp only [zero_mul, add_zero]
  push_cast
  simp only [sub_self, mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun s _ => ?_
  have := q_ratio N j s
  rw [show s + 1 + 1 = s + 2 by ring]
  linear_combination -f s * this

lemma mean (N j K : ℕ) (hK : j < K) (hj : j ≤ 2 * N) :
    (2 * N - 1 : ℝ) * ∑ s ∈ range (K + 2), q N j s * s = j * (2 * N - j) := by
  have h := balance N j K hK (fun _ => 1)
  have h1 := sum_q N j (K + 2) (by omega) hj
  rw [← sub_eq_zero, ← sum_sub_distrib] at h
  have h2 : ∑ s ∈ range (K + 2), (q N j s * (1 * ((j - s) * (2 * N - j - s))) -
      q N j s * (1 * (s * (s - 1)))) = (j * (2 * N - j) : ℝ) * ∑ s ∈ range (K + 2), q N j s -
      (2 * N - 1 : ℝ) * ∑ s ∈ range (K + 2), q N j s * s := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [h2, h1] at h
  linarith

lemma second (N j K : ℕ) (hK : j < K) :
    (2 * N - 3 : ℝ) * ∑ s ∈ range (K + 2), q N j s * (s : ℝ) ^ 2 =
      (j * (2 * N - j) - 2) * ∑ s ∈ range (K + 2), q N j s * s := by
  have h := balance N j K hK (fun s => s)
  have h0 : ∀ s : ℕ, ((s - 2 : ℕ) : ℝ) * (s * (s - 1)) = (s - 2) * (s * (s - 1)) := by
    intro s
    rcases s with _ | _ | s
    · simp
    · simp
    · push_cast [Nat.add_sub_cancel]; ring
  simp only [h0] at h
  rw [← sub_eq_zero, ← sum_sub_distrib] at h
  rw [← sub_eq_zero, mul_sum, mul_sum, ← sum_sub_distrib, ← neg_eq_zero, ← sum_neg_distrib]
  refine Eq.trans (sum_congr rfl fun s _ => ?_) h
  ring

/-- The variance of the number of singleton pairs is at most the number of positions. -/
lemma variance_le (N j K : ℕ) (hK : j < K) (hj : j ≤ 2 * N) (hN : 5 ≤ N) :
    ∃ μ : ℝ, ∑ s ∈ range (K + 2), q N j s * ((s : ℝ) - μ) ^ 2 ≤ 2 * N := by
  have h0 := sum_q N j (K + 2) (by omega) hj
  have h1 := mean N j K hK hj
  have h2 := second N j K hK
  set E1 := ∑ s ∈ range (K + 2), q N j s * (s : ℝ)
  set E2 := ∑ s ∈ range (K + 2), q N j s * (s : ℝ) ^ 2
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  set n : ℝ := 2 * N
  have hn : (10 : ℝ) ≤ n := by simp only [n]; linarith
  have hjn : (j : ℝ) ≤ n := by simp only [n]; exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := by positivity
  refine ⟨E1, ?_⟩
  have e : ∑ s ∈ range (K + 2), q N j s * ((s : ℝ) - E1) ^ 2 = E2 - E1 ^ 2 := by
    have : ∀ c : ℝ, ∑ s ∈ range (K + 2), q N j s * ((s : ℝ) - c) ^ 2 =
        E2 - 2 * c * E1 + c ^ 2 * ∑ s ∈ range (K + 2), q N j s := by
      intro c
      simp only [E1, E2]
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [this, h0]; ring
  rw [e]
  set J : ℝ := j * (n - j)
  have hJ0 : 0 ≤ J := mul_nonneg hj0 (by linarith)
  have hJ : 4 * J ≤ n ^ 2 := by simp only [J]; nlinarith [sq_nonneg (n - 2 * j)]
  have hE1 : 0 ≤ E1 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hE1n : E1 ≤ n := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hp : 0 < (n - 1) * (n - 3) := by nlinarith
  refine le_of_mul_le_mul_left ?_ hp
  have h3 : (n - 1) * (n - 3) * (E2 - E1 ^ 2) = E1 * (2 * J - 2 * n + 2) := by
    linear_combination (n - 1) * h2 - (n - 3) * E1 * h1
  rw [h3]
  calc E1 * (2 * J - 2 * n + 2) ≤ n * ((n - 1) * (n - 3)) := by
        rcases le_total (2 * J - 2 * n + 2) 0 with h | h
        · exact (mul_nonpos_of_nonneg_of_nonpos hE1 h).trans (by positivity)
        · refine mul_le_mul hE1n (by nlinarith) h (by linarith)
    _ = _ := by ring

lemma exists_mode (N j : ℕ) : ∃ r ≤ j, ∀ s, q N j s ≤ q N j r := by
  obtain ⟨r, hr, h⟩ := exists_max_image (range (j + 1)) (q N j) ⟨0, by simp⟩
  refine ⟨r, by simpa [Nat.lt_succ_iff] using hr, fun s => ?_⟩
  by_cases hs : s ≤ j
  · exact h s (by simpa [Nat.lt_succ_iff] using hs)
  · rw [q_of_gt (by omega)]; exact q_nonneg _ _ _

/-- A most likely number of singleton pairs. -/
noncomputable def mode (N j : ℕ) : ℕ := (exists_mode N j).choose

lemma mode_le (N j : ℕ) : mode N j ≤ j := (exists_mode N j).choose_spec.1

lemma q_le_mode (N j s : ℕ) : q N j s ≤ q N j (mode N j) := (exists_mode N j).choose_spec.2 s

lemma q_mode_lower {N j : ℕ} (hj : j ≤ 2 * N) (hN : 5 ≤ N) :
    1 / (10 * √(2 * N)) ≤ q N j (mode N j) := by
  obtain ⟨μ, hμ⟩ := variance_le N j (j + 1) (by omega) hj hN
  have h0 := sum_q N j (j + 1 + 2) (by omega) hj
  set n : ℝ := 2 * N
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (10 : ℝ) ≤ n := by simp only [n]; linarith
  set x := √n
  have hx2 : x ^ 2 = n := Real.sq_sqrt (by linarith)
  have hx1 : 1 ≤ x := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  set m := q N j (mode N j)
  have hm0 : 0 ≤ m := q_nonneg _ _ _
  set R := range (j + 1 + 2)
  set I := R.filter fun s : ℕ => |(s : ℝ) - μ| ≤ 2 * x
  have h1 : ∑ s ∈ R.filter (fun s : ℕ => ¬ |(s : ℝ) - μ| ≤ 2 * x), q N j s ≤ 1 / 4 := by
    have : (4 * n) * ∑ s ∈ R.filter (fun s : ℕ => ¬ |(s : ℝ) - μ| ≤ 2 * x), q N j s ≤ n := by
      refine le_trans ?_ hμ
      rw [mul_sum]
      refine le_trans (sum_le_sum fun s hs => ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun s _ _ => mul_nonneg (q_nonneg _ _ _) (sq_nonneg _))
      have h2 := (mem_filter.1 hs).2
      push Not at h2
      have h3 : 4 * n ≤ ((s : ℝ) - μ) ^ 2 := by
        rw [← sq_abs, ← hx2]; nlinarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h3 (q_nonneg _ _ _)
    nlinarith
  have hcard : (I.card : ℝ) ≤ 4 * x + 1 := by
    have hsub : I ⊆ Finset.Icc ⌈μ - 2 * x⌉₊ ⌊μ + 2 * x⌋₊ := by
      intro s hs
      have h2 := abs_le.1 (mem_filter.1 hs).2
      rw [Finset.mem_Icc]
      exact ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
    rcases I.eq_empty_or_nonempty with h | ⟨s, hs⟩
    · rw [h]; simp; linarith
    have h4 := Finset.mem_Icc.1 (hsub hs)
    have h5 : (I.card : ℝ) ≤ ((⌊μ + 2 * x⌋₊ + 1 - ⌈μ - 2 * x⌉₊ : ℕ) : ℝ) := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      exact_mod_cast this
    have h2 := abs_le.1 (mem_filter.1 hs).2
    have h6 : (⌊μ + 2 * x⌋₊ : ℝ) ≤ μ + 2 * x :=
      Nat.floor_le (by have : (0 : ℝ) ≤ s := by positivity
                       linarith)
    have h7 := Nat.le_ceil (μ - 2 * x)
    rw [Nat.cast_sub (by omega)] at h5
    push_cast at h5
    linarith
  have h2 : ∑ s ∈ I, q N j s ≤ (4 * x + 1) * m := by
    refine (sum_le_card_nsmul _ _ _ fun s _ => q_le_mode N j s).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hm0
  have h3 := sum_filter_add_sum_filter_not R (fun s : ℕ => |(s : ℝ) - μ| ≤ 2 * x) (q N j)
  rw [h0] at h3
  rw [div_le_iff₀ (by positivity)]
  nlinarith

section location

variable {N j : ℕ}

lemma q_mode_pos (hj : j ≤ 2 * N) (hN : 5 ≤ N) : 0 < q N j (mode N j) := by
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact lt_of_lt_of_le (by positivity) (q_mode_lower hj hN)

lemma mode_lower (hj : j ≤ 2 * N) (hN : 5 ≤ N) :
    (j * (2 * N - j) : ℝ) ≤ (2 * N + 3) * mode N j + 2 := by
  have h0 := q_mode_pos hj hN
  have h1 := q_ratio N j (mode N j)
  have h2 := q_le_mode N j (mode N j + 2)
  set r : ℝ := ((mode N j : ℕ) : ℝ)
  have hr : 0 ≤ r := by simp only [r]; positivity
  have h3 : q N j (mode N j) * ((j - r) * (2 * N - j - r)) ≤
      q N j (mode N j) * ((r + 1) * (r + 2)) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 := le_of_mul_le_mul_left h3 h0
  nlinarith

lemma mode_upper (hj : j ≤ N) (hN : 5 ≤ N) (h2r : 2 ≤ mode N j) :
    (2 * N * (mode N j - 2) : ℝ) ≤ j * (2 * N - j) := by
  have h0 := q_mode_pos (by omega : j ≤ 2 * N) hN
  obtain ⟨t, ht⟩ : ∃ t, mode N j = t + 2 := ⟨mode N j - 2, by omega⟩
  have h1 := q_ratio N j t
  have h2 := q_le_mode N j t
  have h5 := mode_le N j
  rw [ht] at h0 h2 h5 ⊢
  have h6 : ((t + 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast h5
  have h7 : (j : ℝ) ≤ N := by exact_mod_cast hj
  push_cast at h6 ⊢
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have h3 : q N j (t + 2) * ((t + 1) * (t + 2)) ≤
      q N j (t + 2) * ((j - t) * (2 * N - j - t)) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith) (by linarith))
  have h4 := le_of_mul_le_mul_left h3 h0
  nlinarith

end location

/-- Orders between a quarter and a half of the number of positions, with that number growing. -/
def orders : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓ 𝓟 {x | x.1 ≤ 2 * x.2 ∧ x.2 ≤ x.1}

lemma orders_large (N₀ : ℕ) : ∀ᶠ x in orders, N₀ ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ x.1 := by
  have h1 : ∀ᶠ x in orders, N₀ ≤ x.1 :=
    Filter.Eventually.filter_mono inf_le_left (tendsto_comap.eventually_ge_atTop N₀)
  have h2 : ∀ᶠ x in orders, x.1 ≤ 2 * x.2 ∧ x.2 ≤ x.1 :=
    Filter.Eventually.filter_mono inf_le_right (mem_principal_self _)
  exact h1.and h2

/-- Explicit location of the mode. -/
lemma mode_location : ∀ᶠ x in orders,
    (x.1 : ℝ) / 4 ≤ mode x.1 x.2 ∧ |(x.2 * (2 * x.1 - x.2) : ℝ) - 2 * x.1 * mode x.1 x.2| ≤
      6 * x.1 := by
  filter_upwards [orders_large 100] with ⟨N, j⟩ ⟨hN, h1, h2⟩
  simp only at hN h1 h2 ⊢
  have a1 := mode_lower (by omega : j ≤ 2 * N) (by omega)
  have a3 := mode_le N j
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have h1' : (N : ℝ) ≤ 2 * j := by exact_mod_cast h1
  have h2' : (j : ℝ) ≤ N := by exact_mod_cast h2
  have a3' : (mode N j : ℝ) ≤ j := by exact_mod_cast a3
  have b1 : (3 / 4 : ℝ) * N ^ 2 ≤ j * (2 * N - j) := by nlinarith
  have b2 : (N : ℝ) / 4 ≤ mode N j := by
    by_contra h; push Not at h; nlinarith
  have b3 : (2 : ℝ) ≤ mode N j := by linarith
  have a2 := mode_upper h2 (by omega) (by exact_mod_cast b3)
  refine ⟨b2, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith

lemma tendsto_mode : Tendsto (fun x : ℕ × ℕ => mode x.1 x.2) orders atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [mode_location, orders_large (4 * b)] with x h1 h2
  have : ((4 * b : ℕ) : ℝ) ≤ x.1 := by exact_mod_cast h2.1
  push_cast at this
  have h3 : (b : ℝ) ≤ mode x.1 x.2 := by linarith [h1.1]
  exact_mod_cast h3

lemma tendsto_inv_orders (C : ℝ) : Tendsto (fun x : ℕ × ℕ => C / (x.1 : ℝ)) orders (𝓝 0) := by
  have h : Tendsto (fun x : ℕ × ℕ => (x.1 : ℝ)) orders atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left)
  exact h.const_div_atTop C

lemma tendsto_mode_div : Tendsto (fun x : ℕ × ℕ =>
    (mode x.1 x.2 : ℝ) / x.2 - (1 - x.2 / (2 * x.1))) orders (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_inv_orders 6)
  filter_upwards [mode_location, orders_large 100] with ⟨N, j⟩ ⟨_, h⟩ ⟨hN, h1, h2⟩
  simp only at h hN h1 h2 ⊢
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have h1' : (N : ℝ) ≤ 2 * j := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < N := by linarith
  have hj : (0 : ℝ) < j := by linarith
  have e : (mode N j : ℝ) / j - (1 - j / (2 * N)) =
      -((j * (2 * N - j) : ℝ) - 2 * N * mode N j) / (2 * N * j) := by
    field_simp; ring
  rw [e, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * N * j),
    div_le_div_iff₀ (by positivity) hN0]
  calc _ ≤ 6 * (N : ℝ) * N := mul_le_mul_of_nonneg_right h hN0.le
    _ ≤ 6 * (2 * N * j) := by nlinarith

/-- One step of the ratio between weights near the mode. -/
lemma tendsto_step (i : ℤ) : Tendsto (fun x : ℕ × ℕ =>
    ((x.2 - (mode x.1 x.2 + 2 * i : ℝ)) * (2 * x.1 - x.2 - (mode x.1 x.2 + 2 * i))) /
      ((mode x.1 x.2 + 2 * i + 1) * (mode x.1 x.2 + 2 * i + 2)) - 1) orders (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_inv_orders (64 * (14 + 10 * |(i : ℝ)|)))
  filter_upwards [mode_location, orders_large (100 + 16 * i.natAbs)]
    with ⟨N, j⟩ ⟨hr, h⟩ ⟨hN, h1, h2⟩
  simp only at h hN h1 h2 hr ⊢
  have a3 := mode_le N j
  have h2' : (j : ℝ) ≤ N := by exact_mod_cast h2
  have a3' : (mode N j : ℝ) ≤ j := by exact_mod_cast a3
  have hN' : (100 : ℝ) + 16 * |(i : ℝ)| ≤ N := by
    have : ((100 + 16 * i.natAbs : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast [Nat.cast_natAbs] at this
    exact this
  set r : ℝ := ((mode N j : ℕ) : ℝ)
  set y : ℝ := ((i : ℤ) : ℝ)
  have hy := neg_abs_le y
  have hy' := le_abs_self y
  have hy0 := abs_nonneg y
  have hN0 : (0 : ℝ) < N := by linarith
  have hs : (N : ℝ) / 8 ≤ r + 2 * y := by linarith
  have hden : (N : ℝ) ^ 2 / 64 ≤ (r + 2 * y + 1) * (r + 2 * y + 2) := by nlinarith
  have hden0 : 0 < (r + 2 * y + 1) * (r + 2 * y + 2) := lt_of_lt_of_le (by positivity) hden
  have e : ((j - (r + 2 * y)) * (2 * N - j - (r + 2 * y))) /
      ((r + 2 * y + 1) * (r + 2 * y + 2)) - 1 =
      (((j * (2 * N - j) : ℝ) - 2 * N * r) - 4 * N * y - 3 * (r + 2 * y) - 2) /
        ((r + 2 * y + 1) * (r + 2 * y + 2)) := by
    rw [div_sub_one hden0.ne']; congr 1; ring
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hden0, div_le_div_iff₀ hden0 hN0]
  have hnum : |((j * (2 * N - j) : ℝ) - 2 * N * r) - 4 * N * y - 3 * (r + 2 * y) - 2| ≤
      (14 + 10 * |y|) * N := by
    have := abs_le.1 h
    have c1 : -(N * |y|) ≤ N * y := by nlinarith
    have c2 : N * y ≤ N * |y| := by nlinarith
    have c3 : |y| ≤ N * |y| := by nlinarith
    rw [abs_le]; constructor <;> nlinarith
  calc _ ≤ (14 + 10 * |y|) * N * N := mul_le_mul_of_nonneg_right hnum hN0.le
    _ = 64 * (14 + 10 * |y|) * (N ^ 2 / 64) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

lemma tendsto_q_up (i : ℕ) : Tendsto (fun x : ℕ × ℕ =>
    q x.1 x.2 (mode x.1 x.2 + 2 * i) / q x.1 x.2 (mode x.1 x.2)) orders (𝓝 1) := by
  induction i with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [orders_large 5] with x hx
    have := q_mode_pos (by omega : x.2 ≤ 2 * x.1) hx.1
    simp [this.ne']
  | succ i ih =>
    have h := ih.mul ((tendsto_step i).add_const 1)
    rw [zero_add, mul_one] at h
    refine h.congr' ?_
    filter_upwards [orders_large 5] with x hx
    have h1 := q_mode_pos (by omega : x.2 ≤ 2 * x.1) hx.1
    have h2 := q_ratio x.1 x.2 (mode x.1 x.2 + 2 * i)
    rw [show mode x.1 x.2 + 2 * (i + 1) = mode x.1 x.2 + 2 * i + 2 by ring]
    push_cast at h2 ⊢
    rw [sub_add_cancel]
    field_simp
    linear_combination -h2

lemma tendsto_q_down (i : ℕ) : Tendsto (fun x : ℕ × ℕ =>
    q x.1 x.2 (mode x.1 x.2 - 2 * i) / q x.1 x.2 (mode x.1 x.2)) orders (𝓝 1) := by
  induction i with
  | zero => exact tendsto_q_up 0
  | succ i ih =>
    have h0 := (tendsto_step (-(i + 1 : ℕ))).add_const 1
    rw [zero_add] at h0
    have h := ih.div h0 one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [orders_large 5, tendsto_mode.eventually_ge_atTop (2 * (i + 1)),
      h0.eventually_ne one_ne_zero] with x hx hr hne
    have h1 := q_mode_pos (by omega : x.2 ≤ 2 * x.1) hx.1
    have h2 := q_ratio x.1 x.2 (mode x.1 x.2 - 2 * (i + 1))
    rw [show mode x.1 x.2 - 2 * (i + 1) + 2 = mode x.1 x.2 - 2 * i by omega] at h2
    push_cast [Nat.cast_sub hr] at h2 hne ⊢
    rw [sub_add_cancel] at hne
    simp only [Pi.div_apply, sub_add_cancel]
    have hd : ((mode x.1 x.2 + 2 * -(i + 1 : ℝ) + 1) * (mode x.1 x.2 + 2 * -(i + 1 : ℝ) + 2)) ≠
        0 := fun h => hne (by rw [h, div_zero])
    have hn := (div_ne_zero_iff.1 hne).1
    rw [div_div, div_eq_div_iff (mul_ne_zero h1.ne' hne) h1.ne']
    rw [mul_div_assoc', eq_comm, mul_div_assoc', div_eq_iff hd]
    linear_combination -(q x.1 x.2 (mode x.1 x.2)) * h2

end GriffithsRestrictedSums
