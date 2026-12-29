import Conjectures.BugeaudCantorSelfNormal.Mean

/-!
# An exponential moment bound for occupation sums

A bounded function with negative mean for the Rényi–Parry probability, whose occupation sums vary
by a bounded amount on cylinders, has occupation sums with bounded exponential moments for
Lebesgue measure on the unit interval.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {b : ℝ} {h : ℝ → ℝ} {H : ℝ}

/-- Long blocks: the expected occupation sum over a block is a large multiple of the mean. -/
lemma exists_blocks (hb : 1 < b) (hm : Measurable h) (hH : ∀ x, |h x| ≤ H) (q : ℕ) :
    ∃ (J : Type) (_ : Countable J) (len : J → ℕ) (u : J → ℝ), Blocks b J len u ∧
      ExpMoment b len ∧
      HasSum (term b h len u) ((q + 1) * (mass b * ∫ x, h x ∂(parry b))) := by
  induction q with
  | zero =>
    exact ⟨_, inferInstance, _, _, blocks_base hb, expMoment_base hb, by
      simpa using hasSum_term_base hb hm hH⟩
  | succ q ih =>
    obtain ⟨J, hJ, len, u, hB, hs, hM⟩ := ih
    have h1 := hs.prod hb (expMoment_base hb)
    refine ⟨_, inferInstance, _, _, hB.prod hb (blocks_base hb), h1, ?_⟩
    convert hB.hasSum_term_prod hb hm hH (blocks_base hb) h1 hM (hasSum_term_base hb hm hH) using 1
    push_cast; ring

lemma exp_le_quadratic (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
    have := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  have h3 := Real.add_one_le_exp x
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    nlinarith [mul_le_mul_of_nonneg_left h1 hx]
  · have h4 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h4), mul_nonneg (neg_nonneg.2 hx)
      (sub_nonneg.2 h3)]

/-- **Exponential moments of occupation sums.** -/
theorem chernoff (hb : 1 < b) (hm : Measurable h) (hH : ∀ x, |h x| ≤ H) {K : ℝ}
    (hK : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, digs b n x = digs b n y →
      birkhoffSum (greedy b) h n x ≤ birkhoffSum (greedy b) h n y + K)
    (hneg : ∫ x, h x ∂(parry b) < 0) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ∫⁻ x, ENNReal.ofReal (Real.exp (θ * birkhoffSum (greedy b) h n x)) ∂uI ≤ ENNReal.ofReal C := by
  have hb0 : 0 < b := by linarith
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hm1 := one_le_mass hb
  set M0 := mass b * ∫ x, h x ∂(parry b) with hM0
  have hM0neg : M0 < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
  obtain ⟨q, hq⟩ := exists_nat_gt ((K + 1) / (-M0))
  rw [div_lt_iff₀ (by linarith)] at hq
  obtain ⟨J, hJ, len, u, hB, ⟨s, hs0, hs⟩, hM⟩ := exists_blocks hb hm hH q
  rw [← hM0] at hM
  set c : J → ℝ := fun j => (b⁻¹) ^ len j with hc
  have hc0 : ∀ j, 0 < c j := fun j => by positivity
  have hc1 : HasSum c 1 := hB.hasSum_one hb
  -- the sup of the occupation sum over a block
  set e : J → ℝ := fun j =>
    ∫ z, birkhoffSum (greedy b) h (len j) (br b (len j) (u j) z) ∂uI + K with he
  have he1 : ∀ j, ∀ z ∈ Ico (0 : ℝ) 1,
      birkhoffSum (greedy b) h (len j) (br b (len j) (u j) z) ≤ e j := by
    intro j z hz
    have hmb : Measurable fun z => birkhoffSum (greedy b) h (len j) (br b (len j) (u j) z) :=
      (measurable_birkhoffSum_greedy b hm _).comp (measurable_br _ _ _)
    have h1 : ∫ _, (birkhoffSum (greedy b) h (len j) (br b (len j) (u j) z) - K) ∂uI
        ≤ ∫ z, birkhoffSum (greedy b) h (len j) (br b (len j) (u j) z) ∂uI := by
      refine integral_mono_ae (integrable_const _) (Integrable.of_bound hmb.aestronglyMeasurable
        (len j * H) (ae_of_all _ fun z => abs_birkhoffSum_le hH _ _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
      have := hK (len j) _ (br_mem hb (hB.full j) hz) _ (br_mem hb (hB.full j) hy)
        ((digs_br hb (hB.full j) hz).trans (digs_br hb (hB.full j) hy).symm)
      linarith
    rw [integral_const, probReal_univ, one_smul] at h1
    simp only [he]; linarith
  have he2 : HasSum (fun j => c j * e j) ((q + 1) * M0 + K) := by
    have h1 := hM.add (hc1.mul_right K)
    rw [one_mul] at h1
    refine h1.congr_fun fun j => ?_
    simp only [term, he, hc]; ring
  have hMK : (q + 1) * M0 + K ≤ -1 := by linarith
  set D := H + |K| + 1 with hD
  have hD0 : 0 < D := by positivity
  have hl1 : ∀ j, (1 : ℝ) ≤ len j := fun j => by exact_mod_cast hB.pos j
  have he3 : ∀ j, |e j| ≤ D * len j := by
    intro j
    have h1 : |∫ z, birkhoffSum (greedy b) h (len j) (br b (len j) (u j) z) ∂uI| ≤ len j * H := by
      have := norm_integral_le_of_norm_le_const (μ := uI) (C := len j * H)
        (f := fun z => birkhoffSum (greedy b) h (len j) (br b (len j) (u j) z))
        (ae_of_all _ fun z => abs_birkhoffSum_le hH _ _)
      simpa using this
    refine (abs_add_le _ _).trans ?_
    have h2 := hl1 j
    have h3 : |K| * 1 ≤ |K| * len j := by gcongr
    simp only [hD]; nlinarith
  -- constants
  set W := ∑' j, c j * Real.exp (s * len j) with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun j => by positivity
  set B := D ^ 2 * (8 / s ^ 2) * W + 1 with hB'
  have hB0 : 0 < B := by positivity
  set θ := min (s / (2 * D)) (1 / (2 * B)) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ1 : θ * D ≤ s / 2 := by
    calc _ ≤ s / (2 * D) * D := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  have hθ2 : θ * B ≤ 1 / 2 := by
    calc _ ≤ 1 / (2 * B) * B := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hquad : ∀ j, c j * Real.exp (θ * e j)
      ≤ c j + θ * (c j * e j) + θ ^ 2 * (D ^ 2 * (8 / s ^ 2) * (c j * Real.exp (s * len j))) := by
    intro j
    have h1 := exp_le_quadratic (θ * e j)
    have h2 : (θ * e j) ^ 2 * Real.exp |θ * e j|
        ≤ θ ^ 2 * (D ^ 2 * (8 / s ^ 2) * Real.exp (s * len j)) := by
      have h3 : |θ * e j| ≤ s / 2 * len j := by
        rw [abs_mul, abs_of_pos hθ0]
        calc _ ≤ θ * (D * len j) := by gcongr; exact he3 j
          _ = θ * D * len j := by ring
          _ ≤ _ := by gcongr
      have h4 : (e j) ^ 2 ≤ D ^ 2 * (len j : ℝ) ^ 2 := by
        rw [← sq_abs, ← mul_pow]; gcongr; exact he3 j
      have h5 : (len j : ℝ) ^ 2 ≤ 8 / s ^ 2 * Real.exp (s / 2 * len j) := by
        have := Real.quadratic_le_exp_of_nonneg (x := s / 2 * len j) (by positivity)
        have h6 : 8 / s ^ 2 * ((s / 2 * len j) ^ 2 / 2) = (len j : ℝ) ^ 2 := by field_simp; ring
        rw [← h6]
        gcongr
        have : 0 ≤ s / 2 * len j := by positivity
        linarith
      calc _ = θ ^ 2 * ((e j) ^ 2 * Real.exp |θ * e j|) := by ring
        _ ≤ θ ^ 2 * ((D ^ 2 * (8 / s ^ 2 * Real.exp (s / 2 * len j)))
            * Real.exp (s / 2 * len j)) := by
          gcongr
          exact h4.trans (by gcongr)
        _ = θ ^ 2 * (D ^ 2 * (8 / s ^ 2)
            * (Real.exp (s / 2 * len j) * Real.exp (s / 2 * len j))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 4; ring
    calc _ ≤ c j * (1 + θ * e j + θ ^ 2 * (D ^ 2 * (8 / s ^ 2) * Real.exp (s * len j))) := by
          have := (hc0 j).le
          gcongr; linarith
      _ = _ := by ring
  have hsumR := (hc1.add (he2.mul_left θ)).add ((hs.hasSum.mul_left (D ^ 2 * (8 / s ^ 2))).mul_left
    (θ ^ 2))
  have hsumκ : Summable fun j => c j * Real.exp (θ * e j) :=
    Summable.of_nonneg_of_le (fun j => by have := hc0 j; positivity) hquad hsumR.summable
  set κ := ∑' j, c j * Real.exp (θ * e j) with hκ
  have hκ1 : κ < 1 := by
    have h1 := hsumκ.tsum_le_tsum hquad hsumR.summable
    rw [hsumR.tsum_eq] at h1
    have h2 : D ^ 2 * (8 / s ^ 2) * W ≤ B := by rw [hB']; linarith
    have h3 : θ ^ 2 * (D ^ 2 * (8 / s ^ 2) * W) ≤ θ * (1 / 2) := by
      calc _ ≤ θ ^ 2 * B := by gcongr
        _ = θ * (θ * B) := by ring
        _ ≤ _ := by gcongr
    have h4 : θ * ((q + 1) * M0 + K) ≤ θ * (-1) := by gcongr
    change κ ≤ _ at h1
    change κ ≤ 1 + θ * ((q + 1) * M0 + K) + θ ^ 2 * (D ^ 2 * (8 / s ^ 2) * W) at h1
    linarith
  set C := W / (1 - κ) with hC
  have hC0 : 0 ≤ C := div_nonneg hW0 (by linarith)
  have hCeq : κ * C + W = C := by
    have : 1 - κ ≠ 0 := by linarith
    rw [hC]; field_simp; ring
  refine ⟨θ, hθ0, C, hC0, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hmn : ∀ n, Measurable fun x =>
        ENNReal.ofReal (Real.exp (θ * birkhoffSum (greedy b) h n x)) := fun n =>
      (((measurable_birkhoffSum_greedy b hm n).const_mul θ).exp).ennreal_ofReal
    rw [hB.split, lintegral_sum_measure]
    have h1 : ∀ j, ∫⁻ x, ENNReal.ofReal (Real.exp (θ * birkhoffSum (greedy b) h n x))
        ∂(ENNReal.ofReal ((b⁻¹) ^ len j) • uI.map (br b (len j) (u j)))
        ≤ ENNReal.ofReal (c j * Real.exp (θ * e j) * C + c j * Real.exp (s * len j)) := by
      intro j
      rw [lintegral_smul_measure, lintegral_map (hmn n) (measurable_br _ _ _), smul_eq_mul]
      have hcj := (hc0 j).le
      suffices h2 : ∫⁻ z, ENNReal.ofReal (Real.exp (θ * birkhoffSum (greedy b) h n
          (br b (len j) (u j) z))) ∂uI
          ≤ ENNReal.ofReal (Real.exp (θ * e j) * C + Real.exp (s * len j)) by
        refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [hc]; ring
      rcases le_or_gt (len j) n with hjn | hjn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
        have h3 : ∀ z ∈ Ico (0 : ℝ) 1, ENNReal.ofReal (Real.exp (θ * birkhoffSum (greedy b) h
            (len j + k) (br b (len j) (u j) z))) ≤ ENNReal.ofReal (Real.exp (θ * e j)) *
              ENNReal.ofReal (Real.exp (θ * birkhoffSum (greedy b) h k z)) := by
          intro z hz
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, birkhoffSum_add_right_apply,
            iterate_br (hB.full j) hz]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          rw [← mul_add]
          gcongr
          exact he1 j z hz
        refine (setLIntegral_mono' measurableSet_Ico h3).trans ?_
        rw [lintegral_const_mul _ (hmn k)]
        refine (mul_le_mul_right (ih k (by have := hB.pos j; omega)) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by have := Real.exp_pos (s * len j); linarith)
      · have h3 : ∀ z : ℝ, ENNReal.ofReal (Real.exp (θ * birkhoffSum (greedy b) h
            n (br b (len j) (u j) z))) ≤ ENNReal.ofReal (Real.exp (s * len j)) := by
          intro z
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h4 := (le_abs_self _).trans (abs_birkhoffSum_le (T := greedy b) hH n
            (br b (len j) (u j) z))
          have h5 : (n : ℝ) ≤ len j := by exact_mod_cast hjn.le
          have h6 : H ≤ D := by simp only [hD]; linarith [abs_nonneg K]
          calc _ ≤ θ * (len j * D) := by
                gcongr; exact h4.trans (by gcongr)
            _ = θ * D * len j := by ring
            _ ≤ s / 2 * len j := by gcongr
            _ ≤ _ := by gcongr; linarith
        refine (lintegral_mono h3).trans ?_
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_le_ofReal (by have := Real.exp_pos (θ * e j); nlinarith)
    refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
    have h2 := (hsumκ.hasSum.mul_right C).add hs.hasSum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := hc0 j; positivity) h2.summable,
      h2.tsum_eq]
    exact congrArg _ hCeq

end BugeaudCantorSelfNormal
