import Conjectures.RadialLimitsSmallCoefficients.Product

/-!
# One step of the construction in the proof of Theorem 1

Given the partial sum `F`, `exists_step` constructs the next block `P` and the next radius `r`.
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped Real

namespace RadialLimitsSmallCoefficients

noncomputable section

theorem tsum_coeff_X_pow_mul {φ : ℂ → ℝ} (h0 : φ 0 = 0) (m : ℕ) (q : ℂ[X]) :
    ∑' n, φ ((X ^ m * q).coeff n) = ∑' n, φ (q.coeff n) := by
  have key : ∑' n, φ ((X ^ m * q).coeff (n + m)) = ∑' n, φ ((X ^ m * q).coeff n) := by
    refine (add_left_injective m).tsum_eq (f := fun n => φ ((X ^ m * q).coeff n)) ?_
    intro n hn
    by_contra hc
    refine hn ?_
    have : ¬ m ≤ n := fun h => hc ⟨n - m, by simp; omega⟩
    change φ ((X ^ m * q).coeff n) = 0
    rw [coeff_X_pow_mul', ite_eq_right this, h0]
  rw [← key]
  exact tsum_congr fun n => by rw [coeff_X_pow_mul]

theorem norm_eval_le_e1 (p : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖p.eval z‖ ≤ e1 p := by
  rw [eval_eq_sum, Polynomial.sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun n _ => ?_).trans
    ((summable_coeff (φ := fun z => ‖z‖) (by simp) p).sum_le_tsum p.support fun _ _ => norm_nonneg _)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

theorem e2_le_sq (p : ℂ[X]) : e2 p ≤ e1 p ^ 2 := by
  rw [sq, e1, ← tsum_mul_left]
  refine (summable_coeff (φ := fun z => ‖z‖ ^ 2) (by simp) p).tsum_le_tsum (fun n => ?_)
    ((summable_coeff (φ := fun z => ‖z‖) (by simp) p).mul_left _)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (coeff_le_e1 p n) (norm_nonneg _)

/-- `t ^ m (1 - t) ≤ 1 / (m + 1)` on `[0,1]`. -/
theorem pow_mul_one_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (m : ℕ) :
    t ^ m * (1 - t) ≤ 1 / (m + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have a1 : (m + 1 : ℝ) * t ^ m ≤ ∑ i ∈ Finset.range (m + 1), t ^ i := by
    have := Finset.card_nsmul_le_sum (Finset.range (m + 1)) (fun i => t ^ i) (t ^ m)
      fun i hi => pow_le_pow_of_le_one h0 h1 (by rw [Finset.mem_range] at hi; omega)
    simpa using this
  have a2 := geom_sum_mul_neg t (m + 1)
  have a3 := mul_le_mul_of_nonneg_right a1 (sub_nonneg.2 h1)
  have := pow_nonneg h0 (m + 1)
  linarith

theorem abs_pow_sub_pow_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {l d : ℕ} (hl : l ≤ 2 * d) :
    |t ^ l - t ^ d| ≤ d * (1 - t) := by
  have key : ∀ a b : ℕ, b ≤ d → |t ^ (a + b) - t ^ a| ≤ d * (1 - t) := by
    intro a b hb
    have b1 : 1 - t ^ b ≤ b * (1 - t) := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ t - 1 by linarith) b
      rw [add_sub_cancel] at this
      linarith
    have b2 : t ^ b ≤ 1 := pow_le_one₀ h0 h1
    have b3 : t ^ a ≤ 1 := pow_le_one₀ h0 h1
    have b4 : t ^ (a + b) - t ^ a = -(t ^ a * (1 - t ^ b)) := by rw [pow_add]; ring
    rw [b4, abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg h0 _) (by linarith))]
    calc _ ≤ 1 * (1 - t ^ b) := mul_le_mul_of_nonneg_right b3 (by linarith)
      _ ≤ b * (1 - t) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by linarith)
  rcases le_total d l with h | h
  · have := key d (l - d) (by omega)
    rwa [Nat.add_sub_cancel' h] at this
  · have := key l (d - l) (by omega)
    rwa [Nat.add_sub_cancel' h, abs_sub_comm] at this

/-- The block built from the trigonometric polynomial `ζ ^ (-d) * Q ζ` and `W`. -/
def block (m d : ℕ) (Q W : ℂ[X]) : ℂ[X] := X ^ m * (Q * expand ℂ (m + d) W)

section

variable {m d : ℕ} {Q W : ℂ[X]} (hQ : Q.natDegree ≤ 2 * d) (hm : d < m)
include hQ hm

theorem block_e1 : e1 (block m d Q W) = e1 Q * e1 W := by
  rw [← e1_mul_expand Q W (show Q.natDegree < m + d by omega)]
  exact tsum_coeff_X_pow_mul (φ := fun z => ‖z‖) (by simp) _ _

theorem block_e2 : e2 (block m d Q W) = e2 Q * e2 W := by
  rw [← e2_mul_expand Q W (show Q.natDegree < m + d by omega)]
  exact tsum_coeff_X_pow_mul (φ := fun z => ‖z‖ ^ 2) (by simp) _ _

theorem block_coeff_le {η : ℝ} (hW : ∀ n, ‖W.coeff n‖ ≤ η) (n : ℕ) :
    ‖(block m d Q W).coeff n‖ ≤ (1 + e1 Q) * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hW 0)
  have := e1_nonneg Q
  rw [block, coeff_X_pow_mul']
  split_ifs
  · rw [coeff_mul_expand _ _ (by omega), norm_mul]
    exact mul_le_mul (by linarith [coeff_le_e1 Q ((n - m) % (m + d))]) (hW _) (norm_nonneg _)
      (by linarith)
  · rw [norm_zero]; positivity

omit hQ hm in
theorem block_low {n : ℕ} (h : (block m d Q W).coeff n ≠ 0) : m ≤ n := by
  by_contra hc
  exact h (by rw [block, coeff_X_pow_mul', ite_eq_right hc])

omit hm in
/-- Comparison of the block at `t ζ` with its boundary model. -/
theorem block_radial {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ζ : Circle) :
    ‖(block m d Q W).eval (t * (ζ : ℂ)) - ((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) *
      ((t * (ζ : ℂ)) ^ (m + d) * W.eval ((t * (ζ : ℂ)) ^ (m + d)))‖ ≤ e1 Q * e1 W * d / (m + 1) := by
  have hζ := Circle.coe_ne_zero ζ
  have hw : ‖(t * (ζ : ℂ)) ^ (m + d)‖ ≤ 1 := by
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, Circle.norm_coe, mul_one]
    exact pow_le_one₀ h0 h1
  set w := W.eval ((t * (ζ : ℂ)) ^ (m + d)) with hwdef
  have e : (block m d Q W).eval (t * (ζ : ℂ)) - ((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) *
      ((t * (ζ : ℂ)) ^ (m + d) * w) = w * ((t : ℂ) ^ m * (ζ : ℂ) ^ m) *
        (Q.eval (t * (ζ : ℂ)) - (t : ℂ) ^ d * Q.eval (ζ : ℂ)) := by
    rw [block, eval_mul, eval_mul, expand_eval, eval_pow, eval_X, ← hwdef]
    field_simp
    ring
  have e' : Q.eval (t * (ζ : ℂ)) - (t : ℂ) ^ d * Q.eval (ζ : ℂ) =
      ∑ i ∈ Finset.range (2 * d + 1), Q.coeff i * (ζ : ℂ) ^ i * ((t ^ i - t ^ d : ℝ) : ℂ) := by
    rw [eval_eq_sum_range' (show Q.natDegree < 2 * d + 1 by omega),
      eval_eq_sum_range' (show Q.natDegree < 2 * d + 1 by omega), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have b : ‖Q.eval (t * (ζ : ℂ)) - (t : ℂ) ^ d * Q.eval (ζ : ℂ)‖ ≤ e1 Q * (d * (1 - t)) := by
    rw [e']
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (2 * d + 1), ‖Q.coeff i‖ * (d * (1 - t)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le h0 h1
            (by rw [Finset.mem_range] at hi; omega)) (norm_nonneg _)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
          exact (summable_coeff (φ := fun z => ‖z‖) (by simp) Q).sum_le_tsum _
            fun _ _ => norm_nonneg _
  rw [e, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Circle.norm_coe, one_pow, mul_one,
    Complex.norm_real, Real.norm_of_nonneg h0]
  have hwn : ‖w‖ ≤ e1 W := norm_eval_le_e1 W hw
  have q0 := e1_nonneg Q
  have q1 := e1_nonneg W
  calc _ ≤ e1 W * t ^ m * (e1 Q * (d * (1 - t))) := by gcongr
    _ = e1 Q * e1 W * d * (t ^ m * (1 - t)) := by ring
    _ ≤ e1 Q * e1 W * d * (1 / (m + 1)) := by gcongr; exact pow_mul_one_sub_le h0 h1 m
    _ = _ := by ring

end

/-- The growth gauge `ω` of condition (A). -/
structure IsGauge (ω : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < t → 0 < ω t
  mono : MonotoneOn ω (Ioi 0)
  lim : Tendsto ω (𝓝[>] 0) (𝓝 0)

/-- The radial majorant `M` of condition (B). -/
structure IsMajorant (M : ℝ → ℝ) : Prop where
  pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < M t
  mono : MonotoneOn M (Ico 0 1)
  unbounded : ∀ A : ℝ, ∃ t ∈ Ico (0 : ℝ) 1, A < M t

/-- One step.  `F` is the current partial sum with exponents below `D`, `V` bounds the coefficient
sums so far, and `ρ` is the last radius.  The new block is `P`, the new radius `r`. -/
theorem exists_step {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : Circle → ℂ}
    (hg : AEMeasurable g mT) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (F : ℂ[X]) (D : ℕ) (V ρ : ℝ)
    (hρ : ρ < 1) :
    ∃ (P : ℂ[X]) (r : ℝ), ρ < r ∧ 1 - ε < r ∧ r < 1 ∧ (∀ n, P.coeff n ≠ 0 → D ≤ n) ∧
      ∑' n, ‖P.coeff n‖ ^ 2 * ω ‖P.coeff n‖ ≤ ε ∧ 2 * (V + e1 P) ≤ M r ∧
      ∑' n, ‖P.coeff n‖ * r ^ n ≤ ε * M 0 ∧
      (∀ ζ : Circle, ∀ t : ℝ, r ≤ t → t ≤ 1 → ‖F.eval (t * (ζ : ℂ)) - F.eval (ζ : ℂ)‖ ≤ ε) ∧
      mT {ζ | ¬ (‖F.eval (ζ : ℂ) + P.eval (ζ : ℂ) - g ζ‖ ≤ 2 * ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ‖P.eval (t * (ζ : ℂ))‖ ≤ (1 + C1) * (‖g ζ - F.eval (ζ : ℂ)‖ + ε) + ε)} ≤
        ENNReal.ofReal (2 * ε) := by
  -- the trigonometric polynomial
  obtain ⟨d, Q, hQ, hZ⟩ := exists_trig_near_measure
    (hg.sub (F.continuous.comp circle_coe_cont).measurable.aemeasurable) hε0
  set A := 1 + e1 Q with hA
  have hQ0 := e1_nonneg Q
  have hA1 : 1 ≤ A := by linarith
  -- the parameters of Lemma 5
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ A * Real.exp (-L) ≤ ε := by
    refine ⟨max 1 (Real.log (A / ε)), le_max_left (1 : ℝ) _, ?_⟩
    have : Real.exp (-max 1 (Real.log (A / ε))) ≤ ε / A := by
      rw [← Real.exp_log (show 0 < ε / A by positivity), Real.exp_le_exp]
      have e : Real.log (A / ε) = -Real.log (ε / A) := by rw [← Real.log_inv, inv_div]
      linarith [le_max_right (1 : ℝ) (Real.log (A / ε))]
    calc _ ≤ A * (ε / A) := by gcongr
      _ = ε := by field_simp
  obtain ⟨B, hB0, hB⟩ := lemma5 hL1 hε0 hε1
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ω (A * η) * (A ^ 2 * B) ≤ ε := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ω t < ε / (A ^ 2 * B) :=
      hω.lim.eventually_lt_const (by positivity)
    have h2 : Tendsto (fun η : ℝ => A * η) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun η : ℝ => A * η) (𝓝 0) (𝓝 (A * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact mul_pos (zero_lt_one.trans_le hA1) hη
    have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    obtain ⟨η, ⟨a1, a2⟩, a3⟩ := (((h2.eventually h1).and h3).and self_mem_nhdsWithin).exists
    refine ⟨η, a3, a2, ?_⟩
    exact ((lt_div_iff₀ (by positivity)).1 a1).le
  obtain ⟨Ψ, E, hE, hEm, hΨ0, hΨη, hΨB, hΨ⟩ := hB η hη0 hη1
  set W : ℂ[X] := -Ψ.divX with hW
  have hWc : ∀ n, W.coeff n = -Ψ.coeff (n + 1) := fun n => by rw [hW, coeff_neg, coeff_divX]
  have hWe : ∀ z, z * W.eval z = 1 - Ψ.eval z := fun z => by
    have := congrArg (eval z) (divX_mul_X_add Ψ)
    rw [eval_add, eval_mul, eval_X, eval_C, hΨ0] at this
    rw [hW, eval_neg]; linear_combination -this
  have hWη : ∀ n, ‖W.coeff n‖ ≤ η := fun n => by
    rw [hWc, norm_neg]; exact hΨη _ (by omega)
  have hWB : e2 W ≤ B := by
    refine le_trans ?_ hΨB
    rw [e2, e2, (summable_coeff (φ := fun z => ‖z‖ ^ 2) (by simp) Ψ).tsum_eq_zero_add]
    simp only [hWc, norm_neg]
    linarith [sq_nonneg ‖Ψ.coeff 0‖]
  -- the radius
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_radial F hε0
  obtain ⟨τ, hτ, hτM⟩ := hM.unbounded (2 * (V + e1 Q * e1 W))
  obtain ⟨r, hr, hr1⟩ : ∃ r, max (max ρ (1 - ε)) (max β τ) < r ∧ r < 1 :=
    exists_between (max_lt (max_lt hρ (by linarith)) (max_lt hβ1 hτ.2))
  simp only [max_lt_iff] at hr
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hr
  have hr0 : 0 ≤ r := hβ0.trans r3.le
  -- the frequency
  have hM0 : 0 < M 0 := hM.pos 0 (by simp)
  have l1 : ∀ᶠ m : ℕ in atTop, e1 Q * e1 W * d / (m + 1) ≤ ε := by
    have : Tendsto (fun m : ℕ => e1 Q * e1 W * d * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (e1 Q * e1 W * d)
    filter_upwards [this.eventually_le_const hε0] with m hm
    simpa [div_eq_mul_inv] using hm
  have l2 : ∀ᶠ m : ℕ in atTop, e1 Q * e1 W * r ^ m ≤ ε * M 0 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (e1 Q * e1 W)
    rw [mul_zero] at this
    exact this.eventually_le_const (by positivity)
  obtain ⟨m, ⟨⟨m1, m2⟩, m3⟩, m4⟩ :=
    (((l1.and l2).and (eventually_gt_atTop d)).and (eventually_ge_atTop D)).exists
  set P := block m d Q W with hP
  have hP1 : e1 P = e1 Q * e1 W := block_e1 hQ m3
  refine ⟨P, r, r1, r2, hr1, fun n hn => m4.trans (block_low hn), ?_, ?_, ?_,
    fun ζ t ht => hβ ζ t (r3.le.trans ht), ?_⟩
  · calc _ ≤ ∑' n, ω (A * η) * ‖P.coeff n‖ ^ 2 := by
          refine (summable_coeff (φ := fun z => ‖z‖ ^ 2 * ω ‖z‖) (by simp) P).tsum_le_tsum
            (fun n => ?_)
            ((summable_coeff (φ := fun z => ‖z‖ ^ 2) (by simp) P).mul_left _)
          change ‖P.coeff n‖ ^ 2 * ω ‖P.coeff n‖ ≤ _
          rcases (norm_nonneg (P.coeff n)).eq_or_lt with h | h
          · rw [← h]; simp
          · rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hω.mono h (show 0 < A * η by positivity)
              (block_coeff_le hQ m3 hWη n)) (sq_nonneg _)
      _ = ω (A * η) * (e2 Q * e2 W) := by rw [tsum_mul_left, ← block_e2 hQ m3]; rfl
      _ ≤ ω (A * η) * (A ^ 2 * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (hω.pos _ (by positivity)).le
          refine mul_le_mul ((e2_le_sq Q).trans ?_) hWB (e2_nonneg _) (by positivity)
          exact pow_le_pow_left₀ hQ0 (by linarith) 2
      _ ≤ ε := hη
  · rw [hP1]
    exact hτM.le.trans (hM.mono hτ ⟨hr0, hr1⟩ r4.le)
  · calc _ ≤ ∑' n, ‖P.coeff n‖ * r ^ m := by
          refine Summable.tsum_le_tsum (fun n => ?_) ?_
            ((summable_coeff (φ := fun z => ‖z‖) (by simp) P).mul_right _)
          · by_cases h : P.coeff n = 0
            · simp [h]
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le (block_low h))
                (norm_nonneg _)
          · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
              (summable_coeff (φ := fun z => ‖z‖) (by simp) P)
            exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1.le)
      _ = e1 P * r ^ m := tsum_mul_right
      _ ≤ _ := by rw [hP1]; exact m2
  · set Z : Set Circle := {ζ : Circle | ε < ‖((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) -
      (g - fun ζ : Circle => F.eval (ζ : ℂ)) ζ‖}
    set E' : Set Circle := (fun ζ : Circle => ζ ^ (m + d)) ⁻¹' E
    have hE' : mT E' ≤ ENNReal.ofReal ε := by
      rw [(pow_preserving (show 0 < m + d by omega)).measure_preimage hE.nullMeasurableSet]
      exact hEm
    calc _ ≤ mT (Z ∪ E') := by
          refine measure_mono fun ζ hζ => ?_
          by_contra hc
          simp only [mem_union, not_or] at hc
          obtain ⟨c1, c2⟩ := hc
          refine hζ ?_
          obtain ⟨p1, p2⟩ := hΨ (ζ ^ (m + d)) c2
          set H := ((ζ : ℂ) ^ d)⁻¹ * Q.eval (ζ : ℂ) with hH
          have c1' : ‖H - (g ζ - F.eval (ζ : ℂ))‖ ≤ ε := not_lt.1 c1
          have hHA : ‖H‖ ≤ A := by
            rw [hH, norm_mul, norm_inv, norm_pow, Circle.norm_coe, one_pow, inv_one, one_mul]
            exact (norm_eval_le_e1 Q (by simp)).trans (by linarith)
          have hHg : ‖H‖ ≤ ‖g ζ - F.eval (ζ : ℂ)‖ + ε := by
            have := norm_add_le (H - (g ζ - F.eval (ζ : ℂ))) (g ζ - F.eval (ζ : ℂ))
            rw [sub_add_cancel] at this
            linarith
          have hrad := fun t h0 h1 => (block_radial (W := W) hQ (t := t) h0 h1 ζ).trans m1
          simp only [hWe, ← hP, ← hH] at hrad
          refine ⟨?_, fun t h0 h1 => ?_⟩
          · have e : P.eval (ζ : ℂ) = H * (1 - Ψ.eval ((ζ ^ (m + d) : Circle) : ℂ)) := by
              rw [hP, block, eval_mul, eval_mul, expand_eval, eval_pow, eval_X, Circle.coe_pow,
                ← hWe, hH]
              have := Circle.coe_ne_zero ζ
              field_simp
              ring
            have : F.eval (ζ : ℂ) + P.eval (ζ : ℂ) - g ζ = (H - (g ζ - F.eval (ζ : ℂ))) -
                H * Ψ.eval ((ζ ^ (m + d) : Circle) : ℂ) := by rw [e]; ring
            rw [this]
            refine (norm_sub_le _ _).trans ?_
            have : ‖H * Ψ.eval ((ζ ^ (m + d) : Circle) : ℂ)‖ ≤ A * Real.exp (-L) := by
              rw [norm_mul]
              exact mul_le_mul hHA p1 (norm_nonneg _) (by linarith)
            linarith
          · have h3 := hrad t h0 h1
            have e : (t * (ζ : ℂ)) ^ (m + d) =
                ((t ^ (m + d) : ℝ) : ℂ) * ((ζ ^ (m + d) : Circle) : ℂ) := by
              rw [mul_pow]; push_cast; rfl
            rw [e] at h3
            have h4 := p2 _ (pow_nonneg h0 (m + d)) (pow_le_one₀ h0 h1)
            set y := Ψ.eval (((t ^ (m + d) : ℝ) : ℂ) * ((ζ ^ (m + d) : Circle) : ℂ))
            have h5 : ‖H * (1 - y)‖ ≤ (1 + C1) * (‖g ζ - F.eval (ζ : ℂ)‖ + ε) := by
              rw [norm_mul, mul_comm]
              have : ‖1 - y‖ ≤ 1 + C1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
              exact mul_le_mul this hHg (norm_nonneg _) ((norm_nonneg _).trans this)
            have h6 := norm_add_le (P.eval (t * (ζ : ℂ)) - H * (1 - y)) (H * (1 - y))
            rw [sub_add_cancel] at h6
            linarith
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := (measure_union_le _ _).trans (add_le_add hZ hE')
      _ = _ := by rw [← ENNReal.ofReal_add hε0.le hε0.le, two_mul]

end

end RadialLimitsSmallCoefficients
