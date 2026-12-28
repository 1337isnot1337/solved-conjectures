import Conjectures.HadamardGapDeficiency.LogIneq
import Conjectures.HadamardGapDeficiency.Interval
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# One scale of the recursion

This file contains Lemma 1 of the written proof for normalized data, a change of the centre of the
Poisson kernel, and the comparison of the Poisson kernel with the uniform distribution on an
interval.
-/

open MeasureTheory Real Complex Filter Topology Finset
open scoped ENNReal

namespace HadamardGapDeficiency

lemma decay_P : Decay P 1 := by
  intro ω hω
  have e : ∀ t, ex ω t = cexp (ω * t * I) := fun t => by rw [ex]; push_cast; rfl
  simp only [e]
  rw [integral_exp_P, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h : 0 < |ω| := abs_pos.2 hω
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ h (by linarith [Real.add_one_le_exp |ω|])

lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : rexp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

/-- Lemma 1 of the written proof in normalized form. -/
lemma mean_oscillation {q : ℝ} (hq : 1 < q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s : ℝ) (m : ℕ) (l : ℕ → ℝ) (b : ℕ → ℂ) (A : ℂ) (n : ℕ), Dat q s m l b → 0 < s →
      ∫ x, ‖G A b l (m + n) x - (A + ∑ k ∈ range (m + n), b k * (rexp (-l k) : ℂ))‖ ∂P
        ≤ C * s := by
  have hcl : 0 ≤ cl q := cub_nonneg (by positivity)
  have hg : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  have hcu : 0 ≤ cub q⁻¹ := cub_nonneg (by positivity)
  have hc2 : 0 ≤ c2 q := by unfold c2; positivity
  set g : ℝ := ∫ x, (1 + |x|) ^ (3 / 4 : ℝ) ∂P with hgdef
  have hg0 : 0 ≤ g := integral_nonneg fun x => by positivity
  refine ⟨4 * cl q * g + (1 + c2 q / 2) + cub q⁻¹, by positivity, ?_⟩
  intro s m l b A n H hs
  have hL := H.lac
  set h : ℕ → ℂ := fun i => b (m + i)
  have hh : ∀ i, ‖h i‖ ≤ s := fun i => H.high _ (by omega)
  set lm : ℕ → ℝ := fun i => l (m + i)
  have low : ∀ x, ‖∑ j ∈ range m, b j * (ex (l j) x - (rexp (-l j) : ℂ))‖
      ≤ 4 * cl q * s * (1 + |x|) ^ (3 / 4 : ℝ) := by
    intro x
    calc _ ≤ ∑ j ∈ range m, (‖b j‖ * l j ^ (3 / 4 : ℝ)) * (4 * (1 + |x|) ^ (3 / 4 : ℝ)) := by
          refine norm_sum_le_of_le _ fun j _ => ?_
          have hj := H.pos j
          rw [norm_mul, mul_assoc]
          gcongr
          have h1 := norm_ex_sub_one_le (l j) x
          rw [abs_mul, abs_of_pos hj, Real.mul_rpow hj.le (abs_nonneg _)] at h1
          have h2 : ‖(1 : ℂ) - (rexp (-l j) : ℂ)‖ ≤ 2 * l j ^ (3 / 4 : ℝ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))]
            exact le_two_rpow hj.le (by linarith [Real.exp_pos (-l j)])
              (by linarith [Real.add_one_le_exp (-l j)])
          have h3 : |x| ^ (3 / 4 : ℝ) ≤ (1 + |x|) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num)
          have h4 : 1 ≤ (1 + |x|) ^ (3 / 4 : ℝ) :=
            Real.one_le_rpow (by linarith [abs_nonneg x]) (by norm_num)
          have h5 : 0 ≤ l j ^ (3 / 4 : ℝ) := by positivity
          calc _ = ‖(ex (l j) x - 1) + (1 - (rexp (-l j) : ℂ))‖ := by congr 1; ring
            _ ≤ 2 * (l j ^ (3 / 4 : ℝ) * |x| ^ (3 / 4 : ℝ)) + 2 * l j ^ (3 / 4 : ℝ) :=
                (norm_add_le _ _).trans (add_le_add h1 h2)
            _ ≤ 2 * (l j ^ (3 / 4 : ℝ) * (1 + |x|) ^ (3 / 4 : ℝ))
                + 2 * (l j ^ (3 / 4 : ℝ) * (1 + |x|) ^ (3 / 4 : ℝ)) := by
                gcongr
                exact le_mul_of_one_le_right h5 h4
            _ = _ := by ring
      _ ≤ s * cl q * (4 * (1 + |x|) ^ (3 / 4 : ℝ)) := by
          rw [← sum_mul]; gcongr; exact H.sum_low_mul
      _ = _ := by ring
  have high : ‖∑ i ∈ range n, h i * (rexp (-lm i) : ℂ)‖ ≤ s * cub q⁻¹ := by
    calc _ ≤ ∑ i ∈ range n, s * (((i : ℝ) + 1) ^ 3 * q⁻¹ ^ i) := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          have h3 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 3 :=
            one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          calc _ ≤ s * (1 * q⁻¹ ^ i) := by
                rw [one_mul]; gcongr
                · exact hh i
                · exact (exp_neg_le_inv (hL.pos i)).trans (hL.inv_le i)
            _ ≤ _ := by gcongr
      _ ≤ _ := by
          rw [← mul_sum]; gcongr
          exact sum_le_cub (by positivity) (inv_lt_one_of_one_lt₀ hq) n
  have iS := integrable_S_sq (ν := P) (l := lm) hh n 2
  have hpt : ∀ x, ‖G A b l (m + n) x - (A + ∑ k ∈ range (m + n), b k * (rexp (-l k) : ℂ))‖
      ≤ 4 * cl q * s * (1 + |x|) ^ (3 / 4 : ℝ) + ((s⁻¹ / 2) * ‖S h lm n x‖ ^ 2
        + (s / 2 + s * cub q⁻¹)) := by
    intro x
    have e : G A b l (m + n) x - (A + ∑ k ∈ range (m + n), b k * (rexp (-l k) : ℂ))
        = ∑ j ∈ range m, b j * (ex (l j) x - (rexp (-l j) : ℂ))
          + (S h lm n x - ∑ i ∈ range n, h i * (rexp (-lm i) : ℂ)) := by
      rw [G, S, sum_range_add, sum_range_add, S]
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [e]
    have h1 : ‖S h lm n x‖ ≤ (s⁻¹ / 2) * ‖S h lm n x‖ ^ 2 + s / 2 := by
      have : 0 ≤ (s⁻¹ / 2) * (‖S h lm n x‖ - s) ^ 2 := by positivity
      have e2 : (s⁻¹ / 2) * (‖S h lm n x‖ - s) ^ 2
          = (s⁻¹ / 2) * ‖S h lm n x‖ ^ 2 + s / 2 - ‖S h lm n x‖ := by field_simp; ring
      linarith
    have h2 := (norm_add_le _ _).trans (add_le_add (low x)
      ((norm_sub_le (S h lm n x) (∑ i ∈ range n, h i * (rexp (-lm i) : ℂ))).trans
        (add_le_add h1 high)))
    linarith
  have i1 : Integrable (fun x : ℝ => 4 * cl q * s * (1 + |x|) ^ (3 / 4 : ℝ)) P :=
    integrable_growth.const_mul _
  have i2 : Integrable (fun x : ℝ => (s⁻¹ / 2) * ‖S h lm n x‖ ^ 2 + (s / 2 + s * cub q⁻¹)) P :=
    (iS.const_mul _).add (integrable_const _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (i1.add i2)
    (Eventually.of_forall hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i1 i2, integral_add (iS.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, ← hgdef]
  have m2 := (abs_le.1 (second_moment decay_P zero_le_one hL hs.le hh n)).2
  have m3 : ∫ x, ‖S h lm n x‖ ^ 2 ∂P ≤ s ^ 2 * (1 + c2 q) := by
    have : ∑ i ∈ range n, ‖h i‖ ^ 2 ≤ s ^ 2 := H.energy n
    linarith
  have m4 : (s⁻¹ / 2) * ∫ x, ‖S h lm n x‖ ^ 2 ∂P ≤ s * (1 + c2 q) / 2 := by
    calc _ ≤ (s⁻¹ / 2) * (s ^ 2 * (1 + c2 q)) := by gcongr
      _ = _ := by field_simp
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- A change of the centre of the Poisson kernel. -/
lemma lintegral_P_shift {t₁ Λ : ℝ} (h : |t₁| ≤ Λ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂P ≤ ENNReal.ofReal (2 + 2 * Λ ^ 2) * ∫⁻ x, φ (x + t₁) ∂P := by
  have hd := continuous_dens.measurable.ennreal_ofReal
  rw [P_eq, lintegral_withDensity_eq_lintegral_mul _ hd hφ,
    lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  rw [← lintegral_add_right_eq_self _ t₁]
  refine lintegral_mono fun x => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  unfold dens
  have h1 : t₁ ^ 2 ≤ Λ ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2
  rw [mul_left_comm]
  gcongr
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x + 2 * t₁), sq_nonneg (Λ * (x + t₁))]

/-- Comparison of the uniform distribution on an interval with the Poisson kernel at the
height `θ`. -/
lemma unif_le_P {R θ₀ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ₀) : ∃ c : ℝ, 0 < c ∧ ∀ θ, θ₀ ≤ θ → θ ≤ 1 →
    ∀ E : Set ℝ, MeasurableSet E →
      c * (unif R).real E ≤ P.real ((fun x => θ * x) ⁻¹' E) := by
  refine ⟨R * dens (R / (2 * θ₀)), mul_pos hR (dens_pos _), fun θ h0 h1 E hE => ?_⟩
  have hθ : 0 < θ := hθ₀.trans_le h0
  set J := Set.Ioc (-(R / 2)) (R / 2)
  have hJ : MeasurableSet J := measurableSet_Ioc
  have hpre : MeasurableSet ((fun x => θ * x) ⁻¹' (E ∩ J)) :=
    (hE.inter hJ).preimage (measurable_const_mul θ)
  have e1 : (unif R).real E = R⁻¹ * volume.real (E ∩ J) := by
    rw [unif, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity),
      measureReal_restrict_apply hE]
  have hfin : volume ((fun x => θ * x) ⁻¹' (E ∩ J)) ≠ ∞ := by
    rw [Real.volume_preimage_mul_left hθ.ne']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono Set.inter_subset_right).trans_lt (by simp [J])).ne
  have e2 : volume.real (E ∩ J) ≤ volume.real ((fun x => θ * x) ⁻¹' (E ∩ J)) := by
    rw [measureReal_def, measureReal_def, Real.volume_preimage_mul_left hθ.ne', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
    exact le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_inv_iff₀.2 ⟨hθ, h1⟩)
  have e3 : dens (R / (2 * θ₀)) * volume.real ((fun x => θ * x) ⁻¹' (E ∩ J))
      ≤ P.real ((fun x => θ * x) ⁻¹' (E ∩ J)) := by
    rw [← integral_indicator_one (μ := P) hpre, integral_P]
    simp only [smul_eq_mul]
    have e4 : ∀ x, dens x * Set.indicator ((fun x => θ * x) ⁻¹' (E ∩ J)) 1 x
        = Set.indicator ((fun x => θ * x) ⁻¹' (E ∩ J)) dens x := by
      intro x
      by_cases hx : x ∈ (fun x => θ * x) ⁻¹' (E ∩ J)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    simp only [e4]
    rw [integral_indicator hpre]
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const hfin) integrable_dens.integrableOn hpre
      fun x hx => ?_
    have hx2 : θ * x ∈ J := hx.2
    have h3 : |θ * x| ≤ R / 2 := abs_le.2 ⟨hx2.1.le, hx2.2⟩
    rw [abs_mul, abs_of_pos hθ] at h3
    have h4 : |x| ≤ R / (2 * θ₀) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [abs_nonneg x]
    have h5 : x ^ 2 ≤ (R / (2 * θ₀)) ^ 2 := by rw [← sq_abs]; gcongr
    unfold dens
    gcongr
  calc _ = dens (R / (2 * θ₀)) * volume.real (E ∩ J) := by rw [e1]; field_simp
    _ ≤ dens (R / (2 * θ₀)) * volume.real ((fun x => θ * x) ⁻¹' (E ∩ J)) := by
        gcongr; exact (dens_pos _).le
    _ ≤ _ := e3.trans (measureReal_mono (Set.preimage_mono Set.inter_subset_left))

end HadamardGapDeficiency
