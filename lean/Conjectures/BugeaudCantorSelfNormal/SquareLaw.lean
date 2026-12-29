import Conjectures.PisotRajchmanNormality.Average
import Conjectures.PisotRajchmanNormality.Code

/-!
# Averages of square integrable differences

A strong law along the squares for real functions with bounded second moments and finite range
correlations, and its use for nonnegative sequences that contract on average.
-/

open MeasureTheory Filter Topology Finset PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Strong law along the squares.** -/
theorem ae_tendsto_avg_squares {D : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (D n))
    (hb : ∀ n, ∃ C, ∀ ω, |D n ω| ≤ C) {M : ℝ} (hM : ∀ n, ∫ ω, D n ω ^ 2 ∂P ≤ M) (H : ℕ)
    (horth : ∀ m n, m + H ≤ n → ∫ ω, D m ω * D n ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => avg (fun n => D n ω) ((k + 1) ^ 2)) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => sq_nonneg _).trans (hM 0)
  have hbdd : ∀ {f : Ω → ℝ}, Measurable f → (∃ C, ∀ ω, |f ω| ≤ C) → Integrable f P :=
    fun hf ⟨C, hC⟩ => Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hprod : ∀ m n, Integrable (fun ω => D m ω * D n ω) P := fun m n => by
    obtain ⟨C, hC⟩ := hb m
    obtain ⟨C', hC'⟩ := hb n
    refine hbdd ((hm m).mul (hm n)) ⟨C * C', fun ω => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC _) (hC' _) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
  have hint : ∀ m n, ∫ ω, D m ω * D n ω ∂P ≤ M := by
    intro m n
    have h1 : ∫ ω, D m ω * D n ω ∂P ≤ ∫ ω, (D m ω * D m ω + D n ω * D n ω) / 2 ∂P :=
      integral_mono (hprod m n) (((hprod m m).add (hprod n n)).div_const 2) fun ω => by
        simp only; nlinarith [sq_nonneg (D m ω - D n ω)]
    rw [integral_div, integral_add (hprod m m) (hprod n n)] at h1
    have h2 := hM m
    have h3 := hM n
    simp only [sq] at h2 h3
    linarith
  have hsm : ∀ N : ℕ, ∫ ω, (∑ n ∈ Icc 1 N, D n ω) ^ 2 ∂P ≤ N * (2 * H + 1) * M := by
    intro N
    have e1 : ∫ ω, (∑ n ∈ Icc 1 N, D n ω) ^ 2 ∂P
        = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ∫ ω, D m ω * D n ω ∂P := by
      simp only [sq, sum_mul_sum]
      rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hprod m n]
      exact sum_congr rfl fun m _ => integral_finsetSum _ fun n _ => hprod m n
    rw [e1]
    calc _ ≤ ∑ m ∈ Icc 1 N, ((2 * H + 1 : ℕ) : ℝ) * M := by
          refine sum_le_sum fun m _ => ?_
          have h1 : ∑ n ∈ Icc 1 N, ∫ ω, D m ω * D n ω ∂P
              = ∑ n ∈ (Icc 1 N).filter (fun n => n ∈ Icc (m - H) (m + H)),
                ∫ ω, D m ω * D n ω ∂P := by
            rw [sum_filter_of_ne]
            intro n _ hn
            rw [mem_Icc]
            by_contra hh
            rcases not_and_or.1 hh with hh | hh
            · refine hn ?_
              simp only [mul_comm (D m _)]
              exact horth n m (by omega)
            · exact hn (horth m n (by omega))
          rw [h1]
          refine (sum_le_sum fun n _ => hint m n).trans ?_
          rw [sum_const, nsmul_eq_mul]
          gcongr
          refine (card_le_card (t := Icc (m - H) (m + H)) fun n hn => (mem_filter.1 hn).2).trans ?_
          rw [Nat.card_Icc]; omega
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc]; push_cast; simp [mul_assoc]
  set f : ℕ → Ω → ℝ := fun k ω => avg (fun n => D n ω) ((k + 1) ^ 2) ^ 2 with hf
  have hfm : ∀ k, Measurable (f k) := fun k => by
    simp only [hf, avg, smul_eq_mul]
    exact ((Finset.measurable_sum _ fun n _ => hm n).const_mul _).pow_const 2
  have e1 : ∀ k ω, f k ω = ((((k + 1) ^ 2 : ℕ) : ℝ)⁻¹) ^ 2 * (∑ n ∈ Icc 1 ((k + 1) ^ 2), D n ω) ^ 2 :=
    fun k ω => by simp only [hf, avg, smul_eq_mul, mul_pow]
  have hfi : ∀ k, Integrable (f k) P := fun k => by
    have : f k = fun ω => ((((k + 1) ^ 2 : ℕ) : ℝ)⁻¹) ^ 2 *
        ∑ m ∈ Icc 1 ((k + 1) ^ 2), ∑ n ∈ Icc 1 ((k + 1) ^ 2), D m ω * D n ω := by
      funext ω; rw [e1, sq (∑ n ∈ _, _), sum_mul_sum]
    rw [this]
    exact (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hprod m n).const_mul _
  have hfs : ∀ k, ∫ ω, f k ω ∂P ≤ (2 * H + 1) * M * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro k
    simp only [e1]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hsm _) (by positivity)).trans (le_of_eq ?_)
    push_cast
    field_simp
  have hsum : Summable fun k => ∫ ω, f k ω ∂P := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun ω => by positivity) hfs ?_
    refine Summable.mul_left _ ?_
    exact (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have hae : ∀ᵐ ω ∂P, Summable fun k => f k ω := by
    have h1 : ∑' k, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P ≠ ⊤ := by
      have : ∀ k, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P = ENNReal.ofReal (∫ ω, f k ω ∂P) := fun k =>
        (ofReal_integral_eq_lintegral_ofReal (hfi k) (ae_of_all _ fun ω => by
          simp only [hf]; positivity)).symm
      simp only [this]
      exact hsum.tsum_ofReal_ne_top
    rw [← lintegral_tsum fun k => (hfm k).ennreal_ofReal.aemeasurable] at h1
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k =>
      (hfm k).ennreal_ofReal.aemeasurable) h1] with ω hω
    refine (ENNReal.summable_toReal hω.ne).congr fun k => ?_
    rw [ENNReal.toReal_ofReal (by simp only [hf]; positivity)]
  filter_upwards [hae] with ω hω
  have h2 := hω.tendsto_atTop_zero.sqrt
  rw [Real.sqrt_zero] at h2
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact h2.congr fun k => Real.sqrt_sq_eq_abs _

end

/-- A nonnegative sequence that contracts up to terms with bounded averages along the squares has
bounded averages. -/
lemma bounded_avg {k D : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) {n₀ L : ℕ}
    (h : ∀ n ≥ n₀, k (n + L) ≤ D n + 2 + k n / 4)
    (hD : Tendsto (fun j : ℕ => avg D ((j + 1) ^ 2)) atTop (𝓝 0)) : ∃ M, ∀ N, avg k N ≤ M := by
  obtain ⟨M₁, hM₁⟩ := hD.bddAbove_range
  have hM₁ : ∀ j : ℕ, avg D ((j + 1) ^ 2) ≤ M₁ := fun j => hM₁ ⟨j, rfl⟩
  set e : ℕ → ℝ := fun n => k (n + L) + |D n| with he
  have he0 : ∀ n, 0 ≤ e n := fun n => add_nonneg (hk _) (abs_nonneg _)
  set c := ∑ n ∈ Icc 1 L, k n + ∑ n ∈ range n₀, e n with hc
  have hc0 : 0 ≤ c := add_nonneg (sum_nonneg fun n _ => hk n) (sum_nonneg fun n _ => he0 n)
  have h1 : ∀ n, k (n + L) ≤ D n + 2 + k n / 4 + if n < n₀ then e n else 0 := by
    intro n
    split_ifs with hn
    · have := hk n; have := neg_abs_le (D n); simp only [he]; linarith
    · linarith [h n (not_lt.1 hn)]
  have h2 : ∀ N, 3 / 4 * ∑ n ∈ Icc 1 N, k n ≤ c + ∑ n ∈ Icc 1 N, D n + 2 * N := by
    intro N
    have h3 : ∑ n ∈ Icc 1 N, k n ≤ ∑ n ∈ Icc 1 L, k n + ∑ n ∈ Icc 1 N, k (n + L) := by
      have h4 : ∑ n ∈ Icc 1 N, k (n + L) = ∑ n ∈ Icc (1 + L) (N + L), k n := by
        rw [← Finset.map_add_right_Icc, sum_map]; rfl
      rw [h4, ← sum_union (disjoint_left.2 fun n => by simp only [mem_Icc]; omega)]
      exact sum_le_sum_of_subset_of_nonneg (fun n => by simp only [mem_Icc, mem_union]; omega)
        fun n _ _ => hk n
    have h5 : ∑ n ∈ Icc 1 N, (if n < n₀ then e n else 0) ≤ ∑ n ∈ range n₀, e n := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun n => by simp only [mem_filter, mem_range]; tauto)
        fun n _ _ => he0 n
    have h6 := sum_le_sum fun n (_ : n ∈ Icc 1 N) => h1 n
    simp only [sum_add_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
      ← sum_div] at h6
    linarith
  set M := 4 / 3 * (c + |M₁| + 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have h3 : ∀ j : ℕ, ∑ n ∈ Icc 1 ((j + 1) ^ 2), k n ≤ ((j + 1) ^ 2 : ℕ) * M := by
    intro j
    have h4 := h2 ((j + 1) ^ 2)
    have hN : (1 : ℝ) ≤ ((j + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos j)
    set N := (j + 1) ^ 2
    have h5 : ∑ n ∈ Icc 1 N, D n = N * avg D N := by
      rw [avg, smul_eq_mul, mul_inv_cancel_left₀ (by linarith)]
    have h6 : (N : ℝ) * avg D N ≤ N * |M₁| := by
      gcongr; exact (hM₁ j).trans (le_abs_self _)
    have h7 : c ≤ N * c := le_mul_of_one_le_left hc0 hN
    rw [hM]; linarith
  refine ⟨4 * M, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [avg]; exact hM0
  set j := N.sqrt with hj
  have hj1 : 1 ≤ j := Nat.le_sqrt.2 (by omega)
  have h4 : N ≤ (j + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt N; rw [sq]; exact this.le
  have h5 : (j + 1) ^ 2 ≤ 4 * N := by
    have : j * j ≤ N := Nat.sqrt_le N
    nlinarith
  have h6 : ∑ n ∈ Icc 1 N, k n ≤ N * (4 * M) := by
    calc _ ≤ ∑ n ∈ Icc 1 ((j + 1) ^ 2), k n :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h4) fun n _ _ => hk n
      _ ≤ _ := h3 j
      _ ≤ (4 * N : ℕ) * M := by gcongr
      _ = _ := by push_cast; ring
  rw [avg, smul_eq_mul, inv_mul_le_iff₀ (by exact_mod_cast hN)]
  exact h6

/-! ### Averages over the tail after a stopped prefix -/

variable {m : ℕ} {p : Fin m → ℝ}

/-- The real average of `F` over the tail after the stopped prefix. -/
noncomputable def cavg (p : Fin m → ℝ) (τ : Code m → ℕ) (F : Code m → ℝ) (ω : Code m) : ℝ :=
  ∫ ω', F (splice ω (τ ω) ω') ∂(codeLaw p)

lemma ofReal_cavg (τ : Code m → ℕ) (F : Code m → ℝ) (ω : Code m) :
    condAvg p τ (fun ω => (F ω : ℂ)) ω = (cavg p τ F ω : ℂ) := by
  rw [condAvg, cavg]; exact integral_complex_ofReal

lemma determined_cavg {τ : Code m → ℕ} (hτ : Stopping τ) (F : Code m → ℝ) :
    Determined τ (cavg p τ F) := by
  intro ω ω' h
  have := determined_condAvg (p := p) hτ (fun ω => (F ω : ℂ)) ω ω' h
  rw [ofReal_cavg, ofReal_cavg] at this
  exact_mod_cast this

lemma measurable_tail {τ : Code m → ℕ} (hτ : Stopping τ) (ω : Code m) :
    Measurable fun ω' => splice ω (τ ω) ω' :=
  (measurable_splice_stopping hτ).comp measurable_prodMk_left

section

variable (hp : Weights p) {τ : Code m → ℕ} (hτ : Stopping τ)
include hp hτ

lemma integral_cavg {F : Code m → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ ω, |F ω| ≤ C) :
    ∫ ω, cavg p τ F ω ∂(codeLaw p) = ∫ ω, F ω ∂(codeLaw p) := by
  have h := integral_condAvg hp hτ (F := fun ω => (F ω : ℂ)) (by fun_prop) (C := C)
    fun ω => by simpa using hC ω
  simp only [ofReal_cavg] at h
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

omit hτ in
lemma abs_cavg_le {F : Code m → ℝ} {C : ℝ} (hC : ∀ ω, |F ω| ≤ C) (ω : Code m) :
    |cavg p τ F ω| ≤ C := by
  have h := norm_condAvg_le hp (τ := τ) (F := fun ω => (F ω : ℂ)) (C := C)
    (fun ω => by simpa using hC ω) ω
  rw [ofReal_cavg] at h
  simpa using h

/-- Differences from the tail average are orthogonal to functions of the prefix. -/
lemma integral_mul_sub_cavg {H F : Code m → ℝ} (hH : Determined τ H) {C : ℝ}
    (hHC : ∀ ω, |H ω| ≤ C) (hF : Measurable F) {C' : ℝ} (hC : ∀ ω, |F ω| ≤ C') :
    ∫ ω, H ω * (F ω - cavg p τ F ω) ∂(codeLaw p) = 0 := by
  have h1 := hp.isProbabilityMeasure_code
  have hHm : Measurable H := hH.measurable hτ
  have hcm : Measurable (cavg p τ F) := (determined_cavg hτ F).measurable hτ
  have hb : ∀ {G : Code m → ℝ}, (∀ ω, |G ω| ≤ C') → ∀ ω, |H ω * G ω| ≤ C * C' := fun hG ω => by
    rw [abs_mul]
    exact mul_le_mul (hHC _) (hG _) (abs_nonneg _) ((abs_nonneg _).trans (hHC ω))
  have h2 := integral_cavg hp hτ (F := fun ω => H ω * F ω) (hHm.mul hF) (hb hC)
  have h3 : ∀ ω, cavg p τ (fun ω => H ω * F ω) ω = H ω * cavg p τ F ω := by
    intro ω
    unfold cavg
    simp only [hH.splice]
    rw [integral_const_mul]
  simp only [h3] at h2
  simp only [mul_sub]
  have h4 : Integrable (fun ω => H ω * F ω) (codeLaw p) :=
    Integrable.of_bound (hHm.mul hF).aestronglyMeasurable (C * C') (ae_of_all _ (hb hC))
  have h5 : Integrable (fun ω => H ω * cavg p τ F ω) (codeLaw p) :=
    Integrable.of_bound (hHm.mul hcm).aestronglyMeasurable (C * C')
      (ae_of_all _ (hb (abs_cavg_le hp hC)))
  rw [integral_sub h4 h5, h2, sub_self]

/-- The second moment of the difference from the tail average. -/
lemma integral_sub_cavg_sq_le {F : Code m → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ ω, |F ω| ≤ C) :
    ∫ ω, (F ω - cavg p τ F ω) ^ 2 ∂(codeLaw p) ≤ ∫ ω, F ω ^ 2 ∂(codeLaw p) := by
  have h1 := hp.isProbabilityMeasure_code
  have hd := determined_cavg (p := p) hτ F
  have hcm : Measurable (cavg p τ F) := hd.measurable hτ
  have hcb := abs_cavg_le (τ := τ) hp hC
  have h2 := integral_mul_sub_cavg hp hτ hd hcb hF hC
  have hi : ∀ {G G' : Code m → ℝ}, Measurable G → Measurable G' → (∀ ω, |G ω| ≤ C) →
      (∀ ω, |G' ω| ≤ C) → Integrable (fun ω => G ω * G' ω) (codeLaw p) := fun hG hG' h3 h4 =>
    Integrable.of_bound (hG.mul hG').aestronglyMeasurable (C * C) (ae_of_all _ fun ω => by
      rw [norm_mul]
      exact mul_le_mul (h3 _) (h4 _) (abs_nonneg _) ((abs_nonneg _).trans (h3 ω)))
  have h5 : ∫ ω, (F ω - cavg p τ F ω) ^ 2 ∂(codeLaw p) = ∫ ω, F ω * F ω ∂(codeLaw p)
      - ∫ ω, cavg p τ F ω * cavg p τ F ω ∂(codeLaw p) := by
    have e1 : ∀ ω, (F ω - cavg p τ F ω) ^ 2 = (F ω * F ω - cavg p τ F ω * cavg p τ F ω)
        - 2 * (cavg p τ F ω * (F ω - cavg p τ F ω)) := fun ω => by ring
    simp only [e1]
    have hs : Integrable (fun ω => cavg p τ F ω * (F ω - cavg p τ F ω)) (codeLaw p) := by
      simp only [mul_sub]; exact (hi hcm hF hcb hC).sub (hi hcm hcm hcb hcb)
    have hs' : Integrable (fun ω => F ω * F ω - cavg p τ F ω * cavg p τ F ω) (codeLaw p) :=
      (hi hF hF hC hC).sub (hi hcm hcm hcb hcb)
    rw [integral_sub hs' (hs.const_mul 2), integral_const_mul, h2, integral_sub (hi hF hF hC hC) (hi hcm hcm hcb hcb)]
    ring
  rw [h5]
  simp only [sq]
  have h6 : 0 ≤ ∫ ω, cavg p τ F ω * cavg p τ F ω ∂(codeLaw p) :=
    integral_nonneg fun ω => mul_self_nonneg _
  linarith

end

end BugeaudCantorSelfNormal
