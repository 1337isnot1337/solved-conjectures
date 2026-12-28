import Conjectures.GriffithsRestrictedSums.Compare

/-!
# Counterexamples to a restricted sumset inequality of Griffiths

For a finite set `A` of integers, `W A j` is the number of distinct sums of `j` distinct elements
of `A`, and `P A j = W A j / (A.card.choose j)`. Griffiths (Integers 12 (2012), A55, Question 1.2) asks
whether `P A (k + 1) ≤ P A k` whenever `A.card > 2 * k`.

* `middle_layer`: for some `c > 0` and every large multiple `n` of eight there is a set `A` of `n`
  positive integers with `P A (n / 2) - P A (n / 2 - 1) ≥ c / √n`.
* `layer_range`: for some `δ, c > 0`, every large even `n` and every `j` with
  `(1 / 2 - δ) * n ≤ j ≤ n / 2` there is a set `A` of `n` positive integers with
  `P A j - P A (j - 1) ≥ c / √n`.
* `question_fails`, `question_fails_linearly`: the resulting failures of the inequality.

The sets are unions of pairs with random offsets, as in the written proof. The law of the offsets
differs from the written one: most offsets lie in a short interval and a few are spread uniformly
over a long one. The limit of the expected fraction of distinct subset sums then follows from
counting solutions of binary linear systems and a local limit theorem for binomial coefficients.
-/

namespace GriffithsRestrictedSums

open Finset Filter Topology

/-- Some sample of the offset law does at least as well as the average. -/
lemma exists_set {Ω : Type*} [Fintype Ω] [Nonempty Ω] {w : Ω → ℕ} (hw : ∀ a, 0 < w a) {N j : ℕ}
    (hj : 1 ≤ j) (hjN : j ≤ 2 * N) : ∃ A : Finset ℤ, A.card = 2 * N ∧ (∀ a ∈ A, 0 < a) ∧
      Sd (g w) N j ≤ P A j - P A (j - 1) := by
  set B := 2 * ∑ ω : Fin N → Ω, ∑ i, w (ω i) + 1
  have hB : ∀ ω : Fin N → Ω, 2 * ∑ i, w (ω i) < B := by
    intro ω
    have := single_le_sum (f := fun ω : Fin N → Ω => ∑ i, w (ω i)) (fun _ _ => Nat.zero_le _)
      (mem_univ ω)
    simp only [B]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 this)
  have h := avg_diff w hw hB hj hjN
  obtain ⟨ω, _, hω⟩ : ∃ ω ∈ (univ : Finset (Fin N → Ω)), Sd (g w) N j ≤
      P (pairSet (w ∘ ω) B) j - P (pairSet (w ∘ ω) B) (j - 1) := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [h, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have hd : ∀ i, 0 < (w ∘ ω) i := fun i => hw _
  have hdB : ∀ i, (w ∘ ω) i < B := by
    intro i
    have h1 := hB ω
    have h2 := single_le_sum (f := fun i => w (ω i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp only [Function.comp] at h2 ⊢
    omega
  exact ⟨pairSet (w ∘ ω) B, card_pairSet hd hdB, pairSet_pos hd hdB, hω⟩

/-- Counterexamples in a whole interval of layers below the middle one. -/
theorem layer_range : ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n → ∀ j : ℕ,
    (1 / 2 - δ) * n ≤ j → (j : ℝ) ≤ n / 2 →
      ∃ A : Finset ℤ, A.card = n ∧ (∀ a ∈ A, 0 < a) ∧ c / √n ≤ P A j - P A (j - 1) := by
  obtain ⟨x, hx, hF⟩ := exists_FF_pos
  have h1 := (Sd_eventually hx hF).and ((((tendsto_kap.comp tendsto_mode).eventually_ge_atTop 1).and
    (((tendsto_qq hx).comp tendsto_mode).eventually_ge_atTop 1)).and
    (tendsto_mode.eventually_ge_atTop 1))
  rw [orders, eventually_inf_principal, eventually_comap] at h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h1
  refine ⟨min (1 / 4) (FF x / 8), by positivity, FF x / 80, by positivity, 2 * N₀ + 10, ?_⟩
  rintro n hn hev j hj1 hj2
  obtain ⟨N, rfl⟩ := hev.two_dvd
  have hN5 : 5 ≤ N := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  push_cast at hj1 hj2
  have hδ1 := min_le_left (1 / 4 : ℝ) (FF x / 8)
  have hδ2 := min_le_right (1 / 4 : ℝ) (FF x / 8)
  have hj3 : (N : ℝ) ≤ 2 * j := by nlinarith
  have hj3' : N ≤ 2 * j := by exact_mod_cast hj3
  have hj4 : j ≤ N := by
    have : (j : ℝ) ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨h2, ⟨h3, h4⟩, h5⟩ := hN₀ N (by omega) (N, j) rfl ⟨hj3', hj4⟩
  simp only at h2 h3 h4 h5
  have : Nonempty (Fin (kap (mode N j) ^ 7) × Fin (LL x (mode N j))) := law_nonempty h3 h4 h5
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_set (w := law x (mode N j)) (N := N) (j := j)
    (wt_pos _ _ _) (by omega) (by omega)
  refine ⟨A, hA1, hA2, le_trans ?_ (h2.trans hA3)⟩
  have h6 := q_mode_lower (by omega : j ≤ 2 * N) hN5
  have h7 : 1 / 2 - FF x / 8 ≤ ra (N, j) := by
    unfold ra
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h8 : FF x / 8 ≤ FF x / 4 - (1 / 2 - ra (N, j)) := by linarith
  have h9 : 0 < √(2 * N : ℝ) := Real.sqrt_pos.2 (by positivity)
  push_cast
  calc FF x / 80 / √(2 * N : ℝ) = 1 / (10 * √(2 * N)) * (FF x / 8) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul h6 h8 (by positivity) (q_nonneg _ _ _)

/-- Counterexamples at the middle layer. -/
theorem middle_layer : ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, 8 ∣ n →
    ∃ A : Finset ℤ, A.card = n ∧ (∀ a ∈ A, 0 < a) ∧
      c / √n ≤ P A (n / 2) - P A (n / 2 - 1) := by
  obtain ⟨δ, hδ, c, hc, n₀, h⟩ := layer_range
  refine ⟨c, hc, n₀, fun n hn h8 => ?_⟩
  obtain ⟨m, rfl⟩ := h8
  have e : 8 * m / 2 = 4 * m := by omega
  refine h (8 * m) hn ⟨4 * m, by ring⟩ (8 * m / 2) ?_ ?_
  · rw [e]; push_cast
    have : (0 : ℝ) ≤ δ * (8 * m) := by positivity
    linarith
  · rw [e]; push_cast; linarith

/-- A larger proportion in layer `k + 1` contradicts the inequality between the numbers of sums. -/
lemma lt_of_P_lt {A : Finset ℤ} {k : ℕ} (hk : 2 * k < A.card) (h : P A k < P A (k + 1)) :
    (A.card - k) * W A k < (k + 1) * W A (k + 1) := by
  have h1 : (0 : ℝ) < A.card.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < A.card.choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : (A.card.choose (k + 1) : ℝ) * (k + 1) = A.card.choose k * (A.card - k : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq A.card k
  unfold P at h
  rw [div_lt_div_iff₀ h1 h2] at h
  have h4 : (A.card.choose k : ℝ) * ((A.card - k : ℕ) * W A k) <
      A.card.choose k * ((k + 1) * W A (k + 1)) := by
    calc _ = W A k * (A.card.choose (k + 1) : ℝ) * (k + 1) := by linear_combination -(W A k : ℝ) * h3
      _ < W A (k + 1) * (A.card.choose k : ℝ) * (k + 1) :=
        mul_lt_mul_of_pos_right h (by positivity)
      _ = _ := by ring
  exact_mod_cast lt_of_mul_lt_mul_left h4 h1.le

/-- The inequality in Griffiths's Question 1.2 fails for sets of `n = 2 * k + 2` positive integers,
for every large multiple `n` of eight. -/
theorem question_fails : ∃ n₀ : ℕ, ∀ n ≥ n₀, 8 ∣ n → ∀ k : ℕ, n = 2 * k + 2 →
    ∃ A : Finset ℤ, A.card = n ∧ (∀ a ∈ A, 0 < a) ∧ P A k < P A (k + 1) ∧
      (A.card - k) * W A k < (k + 1) * W A (k + 1) := by
  obtain ⟨c, hc, n₀, h⟩ := middle_layer
  refine ⟨n₀, fun n hn h8 k hk => ?_⟩
  obtain ⟨A, h1, h2, h3⟩ := h n hn h8
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h4 : 0 < c / √(n : ℝ) := div_pos hc (Real.sqrt_pos.2 hn0)
  rw [show n / 2 = k + 1 by omega, Nat.add_sub_cancel] at h3
  have h5 : P A k < P A (k + 1) := by linarith
  exact ⟨A, h1, h2, h5, lt_of_P_lt (by omega) h5⟩

/-- The inequality also fails for some `k` for which `n - 2 * k` is at least a fixed multiple of
`n`. -/
theorem question_fails_linearly : ∃ η > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n →
    ∃ k : ℕ, η * n ≤ n - 2 * k ∧ ∃ A : Finset ℤ, A.card = n ∧ (∀ a ∈ A, 0 < a) ∧
      P A k < P A (k + 1) ∧ (A.card - k) * W A k < (k + 1) * W A (k + 1) := by
  obtain ⟨δ, hδ, c, hc, n₀, h⟩ := layer_range
  set δ' := min δ (1 / 4)
  have hδ' : 0 < δ' := by positivity
  have hd1 : δ' ≤ δ := min_le_left _ _
  have hd2 : δ' ≤ 1 / 4 := min_le_right _ _
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / δ')
  refine ⟨2 * δ', by positivity, n₀ + n₁ + 1, fun n hn hev => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : 1 < δ' * n := by
    have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast (by omega : n₁ ≤ n)
    have h2 := hn₁.trans_le h1
    rwa [div_lt_iff₀' hδ'] at h2
  have hj := Nat.le_ceil ((1 / 2 - δ') * (n : ℝ))
  have hj' := Nat.ceil_lt_add_one (show 0 ≤ (1 / 2 - δ') * (n : ℝ) by
    exact mul_nonneg (by linarith) hn0.le)
  obtain ⟨k, hk⟩ : ∃ k, ⌈(1 / 2 - δ') * (n : ℝ)⌉₊ = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (mul_pos (by linarith) hn0)).ne'
  rw [hk] at hj hj'
  obtain ⟨A, h1, h2, h3⟩ := h n (by omega) hev (k + 1) (by nlinarith) (by nlinarith)
  push_cast at hj hj'
  have h4 : 0 < c / √(n : ℝ) := div_pos hc (Real.sqrt_pos.2 hn0)
  rw [Nat.add_sub_cancel] at h3
  have h5 : P A k < P A (k + 1) := by linarith
  have h6 : 2 * δ' * n ≤ n - 2 * k := by nlinarith
  have h7 : 2 * k < A.card := by
    have : (2 * k : ℝ) < n := by nlinarith
    rw [h1]; exact_mod_cast this
  exact ⟨k, h6, A, h1, h2, h5, lt_of_P_lt h7 h5⟩

/-- The answer to Griffiths's Question 1.2 is negative. -/
theorem question_negative : ¬ ∀ (A : Finset ℤ) (k : ℕ), 2 * k < A.card →
    (k + 1) * W A (k + 1) ≤ (A.card - k) * W A k := by
  intro hq
  obtain ⟨n₀, h⟩ := question_fails
  obtain ⟨A, h1, -, -, h2⟩ := h (8 * (n₀ + 1)) (by omega) ⟨_, rfl⟩ (4 * n₀ + 3) (by omega)
  exact absurd (hq A (4 * n₀ + 3) (by omega)) (by omega)

section Further

/-- The printed form of the inequality, with quotients of numbers of sums, is equivalent to the
comparison of the proportions `P A k` and `P A (k + 1)`. -/
theorem ratio_le_iff {A : Finset ℤ} {k : ℕ} (hk : k < A.card) :
    (W A (k + 1) : ℝ) / W A k ≤ ((A.card : ℝ) - k) / (k + 1) ↔ P A (k + 1) ≤ P A k := by
  have h0 : (0 : ℝ) < W A k := by
    have : 0 < W A k := Finset.card_pos.2 ((Finset.powersetCard_nonempty.2 hk.le).image _)
    exact_mod_cast this
  have h1 : (0 : ℝ) < A.card.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have h2 : (0 : ℝ) < A.card.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  have h3 : (A.card.choose (k + 1) : ℝ) * (k + 1) = A.card.choose k * ((A.card : ℝ) - k) := by
    have := Nat.choose_succ_right_eq A.card k
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast this
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  unfold P
  rw [div_le_div_iff₀ h0 hk1, div_le_div_iff₀ h2 h1]
  have e1 : (A.card.choose k : ℝ) * (W A (k + 1) * (k + 1)) =
      W A (k + 1) * A.card.choose k * (k + 1) := by ring
  have e2 : (A.card.choose k : ℝ) * (((A.card : ℝ) - k) * W A k) =
      W A k * A.card.choose (k + 1) * (k + 1) := by linear_combination -(W A k : ℝ) * h3
  constructor <;> intro h
  · exact le_of_mul_le_mul_right (by rw [← e1, ← e2]; exact mul_le_mul_of_nonneg_left h h1.le) hk1
  · exact le_of_mul_le_mul_left (by rw [e1, e2]; exact mul_le_mul_of_nonneg_right h hk1.le) h1

/-- The inequality fails for every `k` with `(1 / 2 - δ) * n ≤ k + 1 ≤ n / 2`, for an absolute
`δ > 0` and every large even `n`. The set may depend on `k`. -/
theorem question_fails_range : ∃ δ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n → ∀ k : ℕ,
    (1 / 2 - δ) * n ≤ k + 1 → 2 * k + 2 ≤ n →
      ∃ A : Finset ℤ, A.card = n ∧ (∀ a ∈ A, 0 < a) ∧ P A k < P A (k + 1) ∧
        (A.card - k) * W A k < (k + 1) * W A (k + 1) := by
  obtain ⟨δ, hδ, c, hc, n₀, h⟩ := layer_range
  refine ⟨δ, hδ, n₀, fun n hn hev k hk1 hk2 => ?_⟩
  have hk2' : (2 * k + 2 : ℝ) ≤ n := by exact_mod_cast hk2
  obtain ⟨A, h1, h2, h3⟩ := h n hn hev (k + 1) (by push_cast; exact hk1) (by push_cast; linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h4 : 0 < c / √(n : ℝ) := div_pos hc (Real.sqrt_pos.2 hn0)
  rw [Nat.add_sub_cancel] at h3
  have h5 : P A k < P A (k + 1) := by linarith
  exact ⟨A, h1, h2, h5, lt_of_P_lt (by omega) h5⟩

end Further

end GriffithsRestrictedSums
