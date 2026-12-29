import Conjectures.EffectiveSelfSimilarNormality.Orbit
import Mathlib.Algebra.Order.Chebyshev

/-!
# The exponential sum estimate
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality
open scoped Finset

namespace EffectiveSelfSimilarNormality

/-- A stretched exponential of the observation time beats the exponential of a longer delay. -/
lemma eventually_exp_delay_le (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ∀ᶠ N : ℕ in atTop, Real.exp (c₁ * (N : ℝ) ^ (1 / 4 : ℝ) - c₂ * (N : ℝ) ^ (1 / 2 : ℝ))
      ≤ ((N : ℝ) ^ (2 : ℕ))⁻¹ := by
  filter_upwards [eventually_pow_mul_exp_le 2 (c := c₂ / 2) (s := 1 / 2) (by positivity)
    (by norm_num) one_pos, eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 4) (2 * c₁ / c₂),
    eventually_ge_atTop 1] with N h1 h2 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have h3 : c₁ * (N : ℝ) ^ (1 / 4 : ℝ) ≤ c₂ / 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hc₂] at h2
    have : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [e1]; nlinarith
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ h1
  have e2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) := by exact_mod_cast Real.rpow_natCast (N : ℝ) 2
  rw [e2]
  gcongr
  linarith

/-- The three parts of the sum: the fine error, the differences of the conditional averages, and the
coarse averages, which are bounded by terms with small squares after the first `s` indices. -/
lemma norm_sum_three_le {F Φ Γ : ℕ → ℂ} {a : ℕ → ℝ} {N s : ℕ} (hN : 1 ≤ N) {E1 E2 C qs : ℝ}
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hC : 0 ≤ C) (hqs : 0 < qs) (hone : 1 ≤ N * qs)
    (hs : (s : ℝ) ≤ 2 * (N * qs)) (h23 : (N : ℝ) ^ (23 / 24 : ℝ) ≤ N * qs)
    (hfine : ∀ n, ‖F n - Φ n‖ ≤ E1 * (N : ℝ)⁻¹)
    (hdiff : ‖∑ n ∈ range (N + 1), (Φ n - Γ n)‖ ≤ 2 * (N : ℝ) ^ (23 / 24 : ℝ))
    (hcoarse : ∀ n, s < n → ‖Γ n‖ ≤ a n + E2 * (N : ℝ)⁻¹) (hΓ : ∀ n, ‖Γ n‖ ≤ 1)
    (hsq : ∑ n ∈ Ioc s N, a n ^ 2 ≤ C * N * qs ^ 2) :
    ‖∑ n ∈ range (N + 1), F n‖ ≤ (2 * E1 + 2 + 3 + (√C + E2)) * (N * qs) := by
  classical
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hIc : (#(Ioc s N) : ℝ) ≤ N := by
    rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
  have hmod : ∑ n ∈ Ioc s N, a n ≤ √C * (N * qs) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (sq_sum_le_card_mul_sum_sq (s := Ioc s N) (f := a)).trans ?_
    calc _ ≤ (N : ℝ) * (C * N * qs ^ 2) :=
          mul_le_mul hIc hsq (sum_nonneg fun _ _ => sq_nonneg _) hN0.le
      _ = _ := by rw [mul_pow, Real.sq_sqrt hC]; ring
  have hC2 : ∑ n ∈ range (N + 1), ‖Γ n‖ ≤ (s + 1) + (√C * (N * qs) + E2) := by
    have h3 : range (N + 1) ⊆ range (s + 1) ∪ Ioc s N := by
      intro n hn
      rw [mem_union, mem_range, mem_Ioc]
      have := mem_range.1 hn; omega
    calc _ ≤ ∑ n ∈ range (s + 1) ∪ Ioc s N, ‖Γ n‖ :=
          sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => norm_nonneg _
      _ ≤ ∑ n ∈ range (s + 1), ‖Γ n‖ + ∑ n ∈ Ioc s N, ‖Γ n‖ := by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ _ := by
          refine add_le_add ((sum_le_sum fun n _ => hΓ n).trans (by simp)) ?_
          refine (sum_le_sum fun n hn => hcoarse n (mem_Ioc.1 hn).1).trans ?_
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          refine add_le_add hmod ?_
          calc _ ≤ (N : ℝ) * (E2 * (N : ℝ)⁻¹) := by gcongr
            _ = E2 := by field_simp
  have hF1 : ∑ n ∈ range (N + 1), ‖F n - Φ n‖ ≤ 2 * E1 := by
    refine (sum_le_sum fun n _ => hfine n).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast
    calc ((N : ℝ) + 1) * (E1 * (N : ℝ)⁻¹) ≤ (2 * N) * (E1 * (N : ℝ)⁻¹) := by gcongr; linarith
      _ = 2 * E1 := by field_simp
  have e1 : ∑ n ∈ range (N + 1), F n = ∑ n ∈ range (N + 1), (F n - Φ n)
      + ∑ n ∈ range (N + 1), (Φ n - Γ n) + ∑ n ∈ range (N + 1), Γ n := by
    rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
  have htot : ‖∑ n ∈ range (N + 1), F n‖
      ≤ 2 * E1 + 2 * (N : ℝ) ^ (23 / 24 : ℝ) + ((s + 1) + (√C * (N * qs) + E2)) := by
    rw [e1]
    exact (norm_add₃_le).trans (add_le_add (add_le_add ((norm_sum_le _ _).trans hF1) hdiff)
      ((norm_sum_le _ _).trans hC2))
  have h3 : 2 * E1 ≤ 2 * E1 * (N * qs) := le_mul_of_one_le_right (by positivity) hone
  have h4 : E2 ≤ E2 * (N * qs) := le_mul_of_one_le_right hE2 hone
  linarith

variable {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}

/-- **The exponential sum estimate.** The observation base `b i₀` is a power of `B`. The functions
are Lipschitz and `f i₀` has a first order expansion with a power saving on the support, with
derivative `g`. For almost every `x` with `g x ≠ 0` the exponential sums with a nonzero
coefficient at `i₀`, all other active bases smaller, and coefficients up to `Q ^ (1/2)`, are at most
a constant multiple of `Q ^ (-σ/6)`. -/
theorem exists_sum_bound (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {B : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B)
    (hirr : ∃ i, Irrational (lens B r i)) {ι : Type*} [Fintype ι] (b : ι → ℕ) (i₀ : ι) {v : ℕ}
    (hv : 1 ≤ v) (hb : b i₀ = B ^ v) {f : ι → ℝ → ℝ} {Λ : ℝ}
    (hΛ : ∀ i x y, |f i x - f i y| ≤ Λ * |x - y|) {g : ℝ → ℝ} {α G : ℝ} (hα : 0 < α)
    (hg : ∀ x ∈ μ.support, ∀ z ∈ μ.support,
      |f i₀ z - f i₀ x - g x * (z - x)| ≤ G * |z - x| ^ (1 + α)) :
    ∃ c₁ > 0, ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∀ᵐ x ∂μ, g x ≠ 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ k : ι → ℤ, k i₀ ≠ 0 → (∀ i, i ≠ i₀ → k i ≠ 0 → b i < b i₀) →
        (∀ i, |(k i : ℝ)| ≤ (rate c₀ σ B (lens B r) N : ℝ) ^ (1 / 2 : ℝ)) →
        ‖avg (fun n => ex (orbitPhase b f k n x)) N‖
          ≤ C * (rate c₀ σ B (lens B r) N : ℝ) ^ (-(σ / 6)) := by
  classical
  have hP := h.prob
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0 : ℝ) < B := by linarith
  have hlB : 0 < Real.log B := Real.log_pos hB1
  obtain ⟨M, p', r', t', c, h', ht⟩ := exists_lazy h B
  have hP' := h'.weights.isProbabilityMeasure_code
  set l := lens B r' with hl
  have hl0 : ∀ j, 0 < l j := fun j => lens_pos (b := B) hB1 h'.ratio_ne h'.ratio_lt j
  obtain ⟨a₀, A₀, ha0, ha, hA, hA0⟩ := exists_len_bounds hl0
  obtain ⟨A, hAA⟩ := exists_nat_gt A₀
  obtain ⟨-, D, -, -, hD0, -, -, hD⟩ := exists_code_bounds h'.contracting t'
  obtain ⟨c₁, hc₁, hav⟩ := exists_averages h hσ0 hσ1 hμ hB2 hB hirr h'.weights ht A
  refine ⟨c₁, hc₁, fun c₀ hc₀ hc₀₁ => ?_⟩
  obtain ⟨K, hK, hav⟩ := hav c₀ hc₀ hc₀₁
  set Q := rate c₀ σ B (lens B r) with hQ
  set C₁ := ⌈v / a₀⌉₊ + 2 with hC₁
  have hae1 : ∀ᵐ ω ∂codeLaw p', ∀ C₀ : ℕ, 1 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ β : ℝ,
      (C₀ : ℝ)⁻¹ ≤ β → β ≤ C₀ * (Q N : ℝ) ^ (1 / 2 : ℝ) →
        ∑ j ∈ range (C₁ * N), perio μ B A (β * (B : ℝ) ^ K N) (len l ω j)
          ≤ C * N * (Q N : ℝ) ^ (-(σ / 3)) := by
    rw [ae_all_iff]
    intro C₀
    by_cases hC₀ : 1 ≤ C₀
    · obtain ⟨C, hC0, hC⟩ := hav C₀ C₁ hC₀
      filter_upwards [hC] with ω hω _
      exact ⟨C, hC0, hω⟩
    · exact ae_of_all _ fun ω hC => absurd hC hC₀
  -- the conditional averages
  let Df : ℕ → ℕ := fun N => ⌈4 * Real.logb B N⌉₊
  have hfm : ∀ i, Measurable (f i) := fun i =>
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      exact (hΛ i x y).trans (by gcongr; exact Real.le_coe_toNNReal Λ)).continuous.measurable
  have hΦm : ∀ (k : ι → ℤ) n, Measurable (orbitPhase b f k n) := fun k n =>
    Finset.measurable_sum _ fun i _ => ((hfm i).const_mul _).const_mul _
  let F : (ι → ℤ) → ℕ → Code M → ℂ := fun k n ω => ex (orbitPhase b f k n (pt r' t' ω))
  let Gs : ℕ → Finset (ι → ℤ) := fun N => Fintype.piFinset fun _ => Icc (-(N : ℤ)) N
  have hae2 := ae_condAvg_sub h'.weights hl0 F
    (fun k n => continuous_ex.measurable.comp ((hΦm k n).comp (measurable_pt r' t')))
    (fun k n ω => (norm_ex _).le) Gs (by
      filter_upwards [eventually_pow_mul_exp_le (Fintype.card ι) (c := 1) (s := 1 / 4) one_pos
        (by norm_num) (show (0 : ℝ) < 1 / 3 ^ Fintype.card ι by positivity), eventually_ge_atTop 1]
        with N h1 hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _)
        (by positivity), one_mul, Real.rpow_natCast, ← mul_pow] at h1
      refine le_trans ?_ h1
      simp only [Gs]
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, prod_const, card_univ]
      push_cast
      gcongr
      have : (((N : ℤ) + 1 - -(N : ℤ)).toNat : ℝ) = 2 * N + 1 := by
        have h2 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
        rw [h2]; push_cast; ring
      rw [this]; linarith) hv K Df (by
      have h1 := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
        tendsto_natCast_atTop_atTop).bound (show 0 < Real.log B / 4 by positivity)
      filter_upwards [h1, hK, eventually_ge_atTop 1] with N h1 h2 hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h3 : 1 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      simp only [Function.comp] at h1
      rw [Real.norm_of_nonneg (Real.log_nonneg hN1), Real.norm_of_nonneg (by positivity)] at h1
      have h4 : 4 * Real.logb B N ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlB]; linarith
      have h5 : (Df N : ℝ) < 4 * Real.logb B N + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.logb_nonneg hB1 hN1))
      linarith)
  refine ae_of_ae_code h' ?_
  filter_upwards [hae1, hae2] with ω h1 h2 hgx
  set x := pt r' t' ω with hx
  -- the size of the derivative
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (max 1 (max |g x| |g x|⁻¹))
  have hC₀1 : (1 : ℝ) < C₀ := (le_max_left _ _).trans_lt hC₀
  have hC₀2 : |g x| ≤ C₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hC₀).le
  have hgx0 : 0 < |g x| := abs_pos.2 hgx
  have hC₀3 : (C₀ : ℝ)⁻¹ ≤ |g x| :=
    inv_le_of_inv_le₀ hgx0 (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hC₀).le
  obtain ⟨C, hC0, hC⟩ := h1 C₀ (by exact_mod_cast hC₀1.le)
  have hΛ0 : 0 ≤ Λ := by
    have := (abs_nonneg _).trans (hΛ i₀ 1 0)
    simpa using this
  have hxs : x ∈ μ.support := h'.pt_mem_support ω
  have hG0 : 0 ≤ G := by
    by_contra hG
    obtain ⟨ω₁, ω₂, hne⟩ := exists_pt_ne h'
    have h3 := (abs_nonneg _).trans (hg _ (h'.pt_mem_support ω₁) _ (h'.pt_mem_support ω₂))
    have h4 : 0 < |pt r' t' ω₂ - pt r' t' ω₁| ^ (1 + α) :=
      Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hne.symm)) _
    nlinarith
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hb2 : 2 ≤ b i₀ := by
    rw [hb]
    calc 2 ≤ B := hB2
      _ = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ v := Nat.pow_le_pow_right (by omega) hv
  have hb0r : (0 : ℝ) < b i₀ := by exact_mod_cast (by omega : 0 < b i₀)
  have hbB : (b i₀ : ℝ) = (B : ℝ) ^ v := by rw [hb]; push_cast; rfl
  have hbn : ∀ n : ℕ, (b i₀ : ℝ) ^ n = (B : ℝ) ^ ((v : ℝ) * n) := fun n => by
    rw [hbB, ← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
  set θ : ℝ := ((b i₀ - 1 : ℕ) : ℝ) / b i₀ with hθ
  have hb1r : (0 : ℝ) < ((b i₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b i₀ - 1)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hb0r]; exact_mod_cast (by omega : b i₀ - 1 < b i₀)
  have hlθ : 0 < -Real.log θ := by linarith [Real.log_neg hθ0 hθ1]
  set E1 := 2 * Real.pi * (d * (Λ * (2 * D))) with hE1
  set E2 := 2 * Real.pi * (G * (2 * D) ^ (1 + α) + d * (Λ * (2 * D))) with hE2
  have hE10 : 0 ≤ E1 := by positivity
  have hE20 : 0 ≤ E2 := by positivity
  refine ⟨2 * E1 + 2 + 4 + (√C + E2) + 1, by positivity, ?_⟩
  filter_upwards [hC, h2, hK, eventually_rate_le c₀ hσ0 B (lens B r),
    (tendsto_rate hc₀ σ B (lens B r)).eventually_ge_atTop 1, eventually_ge_atTop 1,
    eventually_exp_delay_le (2 * (1 + α) * Real.log B) (c₂ := α * Real.log B) (by positivity),
    eventually_exp_delay_le (2 * Real.log B) hlθ,
    eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 4) 2] with N hC h2 hK hQN hQ1 hN hX1 hX2 hN4 k hk0
      hkb hkQ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ1' : (1 : ℝ) ≤ Q N := by exact_mod_cast hQ1
  have hQ0 : (0 : ℝ) < Q N := by linarith
  have hQhN : (Q N : ℝ) ^ (1 / 2 : ℝ) ≤ N := by
    calc _ ≤ (Q N : ℝ) := Real.rpow_le_self_of_one_le hQ1' (by norm_num)
      _ ≤ (N : ℝ) ^ (σ / 1000) := hQN
      _ ≤ _ := Real.rpow_le_self_of_one_le hN1 (by linarith)
  have hkN : ∀ i, |(k i : ℝ)| ≤ N := fun i => (hkQ i).trans hQhN
  have hkG : k ∈ Gs N := by
    refine Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 ?_)
    have := hkN i
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have h2 := h2 k hkG
  -- the levels
  let co : ℕ → Code M → ℕ := fun n => hit l (v * n - K N)
  let fi : ℕ → Code M → ℕ := fun n => hit l (v * n + Df N)
  have hND : (N : ℝ) ^ (4 : ℕ) ≤ (B : ℝ) ^ (Df N : ℝ) := by
    calc (N : ℝ) ^ (4 : ℕ) = (B : ℝ) ^ (4 * Real.logb B N) := by
          rw [mul_comm, Real.rpow_mul hB0.le, Real.rpow_logb hB0 hB1.ne' hN0]
          exact_mod_cast (Real.rpow_natCast (N : ℝ) 4).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB1.le (Nat.le_ceil _)
  have hfine : ∀ n, ‖F k n ω - condAvg p' (fi n) (F k n) ω‖ ≤ E1 * (N : ℝ)⁻¹ := by
    intro n
    refine (norm_sub_condAvg_le h'.weights (hΦm k n) (fi n) ω
      (E := d * (Λ * (2 * D)) * (N : ℝ)⁻¹) fun ω' => ?_).trans (le_of_eq (by rw [hE1]; ring))
    refine (orbitPhase_sub_le (i₀ := i₀) (fun i hi => ?_) hΛ hkN n _ _).trans ?_
    · by_cases hii : i = i₀
      · rw [hii]
      · exact (hkb i hii hi).le
    have h3 : |x - pt r' t' (splice ω (fi n ω) ω')| ≤ 2 * D * (B : ℝ) ^ (-(v * n + Df N : ℝ)) := by
      rw [abs_sub_comm]
      refine (abs_pt_splice_sub_le h' hB1 hD ω ω' (fi n ω)).trans ?_
      gcongr
      · exact hB1.le
      · exact le_len_hit hl0 _ ω
    calc _ ≤ d * (N * ((b i₀ : ℝ) ^ n * (Λ * (2 * D * (B : ℝ) ^ (-(v * n + Df N : ℝ)))))) := by gcongr
      _ = d * (Λ * (2 * D)) * (N * ((B : ℝ) ^ (Df N : ℝ))⁻¹) := by
          have e1 : (b i₀ : ℝ) ^ n * (B : ℝ) ^ (-(v * n + Df N : ℝ)) = ((B : ℝ) ^ (Df N : ℝ))⁻¹ := by
            rw [hbn, ← Real.rpow_neg hB0.le, ← Real.rpow_add hB0]; congr 1; ring
          rw [← e1]; ring
      _ ≤ d * (Λ * (2 * D)) * (N : ℝ)⁻¹ := by
          gcongr
          rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hN0, one_mul]
          refine le_trans ?_ hND
          calc (N : ℝ) * N = (N : ℝ) ^ 2 := by ring
            _ ≤ _ := pow_le_pow_right₀ hN1 (by norm_num)
  set β := |(k i₀ : ℝ) * g x| with hβ
  have hk1 : (1 : ℝ) ≤ |(k i₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
  have hβ1 : (C₀ : ℝ)⁻¹ ≤ β := by
    rw [hβ, abs_mul]; exact hC₀3.trans (le_mul_of_one_le_left hgx0.le hk1)
  have hβ2 : β ≤ C₀ * (Q N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hβ, abs_mul, mul_comm]
    exact mul_le_mul hC₀2 (hkQ i₀) (abs_nonneg _) (by positivity)
  set s := ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊ with hs
  have hKn : ∀ n, s < n → (K N : ℝ) ≤ v * n := by
    intro n hn
    have h3 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn.le)
    have h4 : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    have h5 : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
    calc (K N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := hK
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by rw [h4]; gcongr
      _ ≤ n := h3
      _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hv)
  have hcoarse : ∀ n, s < n → ‖condAvg p' (co n) (F k n) ω‖
      ≤ ‖ft μ (β * (B : ℝ) ^ ((K N : ℝ) - over l (v * n - K N) ω))‖ + E2 * (N : ℝ)⁻¹ := by
    intro n hn
    have hnr : (N : ℝ) ^ (1 / 2 : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn.le)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
    set T := (B : ℝ) ^ ((K N : ℝ) - v * n) with hT
    have hT0 : 0 < T := by positivity
    have hδ : ∀ ω', |pt r' t' (splice ω (co n ω) ω') - x| ≤ 2 * D * T := fun ω' => by
      refine (abs_pt_splice_sub_le h' hB1 hD ω ω' (co n ω)).trans ?_
      rw [hT]
      gcongr
      · exact hB1.le
      · have := le_len_hit hl0 (v * n - K N) ω
        change _ ≤ len l ω (hit l (v * n - K N) ω) at this
        linarith
    have e1 : (N : ℝ) * ((b i₀ : ℝ) ^ n * T ^ (1 + α)) ≤ (N : ℝ)⁻¹ := by
      have h3 : (b i₀ : ℝ) ^ n * T ^ (1 + α)
          ≤ Real.exp (2 * (1 + α) * Real.log B * (N : ℝ) ^ (1 / 4 : ℝ)
            - α * Real.log B * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [hbn, hT, ← Real.rpow_mul hB0.le, ← Real.rpow_add hB0, Real.rpow_def_of_pos hB0,
          Real.exp_le_exp]
        have h4 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ v * n := hnr.trans (le_mul_of_one_le_left hn0 hv1)
        have h5 : (1 + α) * K N ≤ (1 + α) * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        have h6 : α * (N : ℝ) ^ (1 / 2 : ℝ) ≤ α * (v * n) := by gcongr
        have h7 : (v : ℝ) * n + (K N - v * n) * (1 + α)
            ≤ 2 * (1 + α) * (N : ℝ) ^ (1 / 4 : ℝ) - α * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
        calc _ ≤ Real.log B * (2 * (1 + α) * (N : ℝ) ^ (1 / 4 : ℝ) - α * (N : ℝ) ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = _ := by ring
      calc _ ≤ (N : ℝ) * ((N : ℝ) ^ (2 : ℕ))⁻¹ := by gcongr; exact h3.trans hX1
        _ = _ := by field_simp
    have e2 : (N : ℝ) * (((b i₀ - 1 : ℕ) : ℝ) ^ n * T) ≤ (N : ℝ)⁻¹ := by
      have h3 : ((b i₀ - 1 : ℕ) : ℝ) ^ n * T ≤ Real.exp (2 * Real.log B * (N : ℝ) ^ (1 / 4 : ℝ)
          - -Real.log θ * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        have h4 : ((b i₀ - 1 : ℕ) : ℝ) ^ n * T = θ ^ n * (B : ℝ) ^ (K N : ℝ) := by
          rw [hT, Real.rpow_sub hB0, ← hbn, hθ, div_pow]; field_simp
        rw [h4, ← Real.rpow_natCast θ, Real.rpow_def_of_pos hθ0, Real.rpow_def_of_pos hB0,
          ← Real.exp_add, Real.exp_le_exp]
        have h5 : Real.log B * K N ≤ Real.log B * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        have h6 : -Real.log θ * (N : ℝ) ^ (1 / 2 : ℝ) ≤ -Real.log θ * n := by gcongr
        linarith
      calc _ ≤ (N : ℝ) * ((N : ℝ) ^ (2 : ℕ))⁻¹ := by gcongr; exact h3.trans hX2
        _ = _ := by field_simp
    have h3 := norm_condAvg_le_ft h' (hΦm k n) (co n) ω (γ := k i₀ * (b i₀ : ℝ) ^ n * g x)
      (E := (G * (2 * D) ^ (1 + α) + d * (Λ * (2 * D))) * (N : ℝ)⁻¹) fun ω' => by
        refine (orbitPhase_linear (E₀ := G * (2 * D * T) ^ (1 + α))
          (fun i hi hki => Nat.le_sub_one_of_lt (hkb i hi hki)) hΛ hkN n
          ((hg x hxs _ (h'.pt_mem_support _)).trans ?_)).trans ?_
        · gcongr; exact hδ ω'
        · calc _ ≤ N * ((b i₀ : ℝ) ^ n * (G * (2 * D * T) ^ (1 + α)))
                + d * (N * (((b i₀ - 1 : ℕ) : ℝ) ^ n * (Λ * (2 * D * T)))) := by
                gcongr; exact hδ ω'
            _ = G * (2 * D) ^ (1 + α) * (N * ((b i₀ : ℝ) ^ n * T ^ (1 + α)))
                + d * (Λ * (2 * D)) * (N * (((b i₀ - 1 : ℕ) : ℝ) ^ n * T)) := by
                rw [Real.mul_rpow (by positivity) hT0.le]; ring
            _ ≤ G * (2 * D) ^ (1 + α) * (N : ℝ)⁻¹ + d * (Λ * (2 * D)) * (N : ℝ)⁻¹ := by gcongr
            _ = _ := by ring
    refine h3.trans (add_le_add (le_of_eq ?_) (le_of_eq (by rw [hE2]; ring)))
    rw [← norm_ft_abs, abs_mul, abs_scale hB1 h'.ratio_ne]
    congr 2
    have h4 : |(k i₀ : ℝ) * (b i₀ : ℝ) ^ n * g x| = β * (b i₀ : ℝ) ^ n := by
      rw [hβ, mul_right_comm, abs_mul, abs_of_pos (by positivity : 0 < (b i₀ : ℝ) ^ n)]
    rw [h4, hbn, mul_assoc, ← Real.rpow_add hB0]
    congr 2
    change (v : ℝ) * n + -len l ω (hit l (v * n - K N) ω) = K N - (len l ω (hit l (v * n - K N) ω) - (v * n - K N))
    ring
  -- the squares
  have hsq : ∑ n ∈ Ioc s N, ‖ft μ (β * (B : ℝ) ^ ((K N : ℝ) - over l (v * n - K N) ω))‖ ^ 2
      ≤ C * N * (Q N : ℝ) ^ (-(σ / 3)) := by
    refine (sum_sq_le (A := A) hB1 hl0 (fun j => (hA j).trans_lt hAA) hv β ω (J := C₁ * N)
      fun n hn => ?_).trans (hC β hβ1 hβ2)
    obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hn
    refine ⟨hKn n hn1, ?_⟩
    have h3 := hit_le ha0 ha (s := v * n - K N) (by linarith [hKn n hn1]) ω
    have h4 : (v * n - K N : ℝ) / a₀ ≤ v / a₀ * N := by
      rw [div_mul_eq_mul_div]
      gcongr
      have : (v : ℝ) * n ≤ v * N := by gcongr
      linarith [(Nat.cast_nonneg (K N) : (0 : ℝ) ≤ K N)]
    have h5 : (v / a₀ : ℝ) * N ≤ ⌈v / a₀⌉₊ * N := by gcongr; exact Nat.le_ceil _
    have h6 : ((hit l (v * n - K N) ω : ℕ) : ℝ) < ((C₁ * N : ℕ) : ℝ) := by
      rw [hC₁]; push_cast; linarith
    exact_mod_cast h6
  set qs := (Q N : ℝ) ^ (-(σ / 6)) with hqs
  have hqs0 : 0 < qs := by positivity
  have hqs2 : (Q N : ℝ) ^ (-(σ / 3)) = qs ^ 2 := by
    rw [hqs, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; congr 1; push_cast; ring
  rw [hqs2] at hsq
  -- the sum
  have hqslow : (N : ℝ) ^ (-(1 / 1000) : ℝ) ≤ qs := by
    calc (N : ℝ) ^ (-(1 / 1000) : ℝ) ≤ (N : ℝ) ^ (σ / 1000 * -1) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = ((N : ℝ) ^ (σ / 1000)) ^ (-1 : ℝ) := Real.rpow_mul hN0.le _ _
      _ ≤ (Q N : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos hQ0 hQN (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ1' (by linarith)
  have hpow : ∀ s : ℝ, s ≤ 999 / 1000 → (N : ℝ) ^ s ≤ N * qs := fun s hs => by
    calc (N : ℝ) ^ s ≤ (N : ℝ) ^ (1 + -(1 / 1000) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N * (N : ℝ) ^ (-(1 / 1000) : ℝ) := by rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ _ := by gcongr
  have hone : 1 ≤ N * qs := by simpa using hpow 0 (by norm_num)
  have hco1 : ∀ n, ‖condAvg p' (co n) (F k n) ω‖ ≤ 1 := fun n =>
    norm_condAvg_le h'.weights (fun ω => (norm_ex _).le) ω
  have hs2 : (s : ℝ) ≤ 2 * (N * qs) := by
    have h3 := hpow (1 / 2) (by norm_num)
    have h4 : (s : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h23 := hpow (23 / 24) (by norm_num)
  have htot := norm_sum_three_le (F := fun n => F k n ω) hN hE10 hE20 hC0 hqs0 hone hs2 h23 hfine h2
    hcoarse hco1 hsq
  rw [avg_eq_range, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  have e1 : ∑ n ∈ range N, ex (orbitPhase b f k (n + 1) x) = ∑ n ∈ range (N + 1), F k n ω - F k 0 ω := by
    rw [sum_range_succ' (fun n => F k n ω), add_sub_cancel_right]
  rw [e1, inv_mul_le_iff₀ hN0]
  have h0 : ‖F k 0 ω‖ = 1 := norm_ex _
  calc _ ≤ ‖∑ n ∈ range (N + 1), F k n ω‖ + ‖F k 0 ω‖ := norm_sub_le _ _
    _ ≤ (2 * E1 + 2 + 3 + (√C + E2)) * (N * qs) + N * qs := by rw [h0]; exact add_le_add htot hone
    _ ≤ N * ((2 * E1 + 2 + 4 + (√C + E2) + 1) * qs) := by linarith

end EffectiveSelfSimilarNormality
