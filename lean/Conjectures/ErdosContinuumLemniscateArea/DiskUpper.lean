import Conjectures.ErdosContinuumLemniscateArea.Covering
import Conjectures.ErdosContinuumLemniscateArea.Reflection
import Conjectures.ErdosContinuumLemniscateArea.Separator
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The upper bound for zeros on a circle

For `s ≥ 8192` put `ε = 2048 / s`. If the degree is at least `16 ^ s` and `c ≤ exp (-16 ^ s)`, then
there is a polynomial with all zeros of modulus `1 - c` that exceeds `1` in absolute value off a
set of area at most `40 ε`. It is a product of reflected polynomials.
-/

open MeasureTheory Set Metric Filter Topology Polynomial
open scoped ENNReal ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The part of the plane where the polynomials are large. -/
def largeSet (ε : ℝ) : Set ℂ :=
  {w | (‖w‖ ≤ 1 - 3 * ε ∧ (ε ≤ |w.im| ∨ w.re ≤ -ε)) ∨ 1 + ε ≤ ‖w‖}

/-- The perturbation `F` of the constant `1`. -/
lemma exists_perturbation {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ} (hs : 2048 / ε ≤ s) :
    ∃ F : ℂ[X], F.natDegree ≤ 6 * 2 ^ s ∧ F.coeff 0 = 1 ∧ (∀ w, ‖w‖ ≤ 1 → 3 / 4 ≤ ‖F.eval w‖) ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → (ε ≤ |w.im| ∨ w.re ≤ -ε) →
        1 + 1 / (32 * 2 ^ (6 * 2 ^ s)) ≤ ‖F.eval w‖ := by
  obtain ⟨H, hH1, hH2, hH3, hH4⟩ := exists_separator hε hε1 hs
  set A : ℝ := 2 ^ (6 * 2 ^ s) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ one_le_two
  set α : ℝ := 1 / (32 * A) with hα
  have hα0 : 0 < α := by positivity
  set H₀ := H.eval 0 with hH₀
  have hH0 : 49 / 50 ≤ ‖H₀‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - H₀)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at h1
    linarith
  have hH0' : H₀ ≠ 0 := norm_pos_iff.1 (by linarith)
  set F : ℂ[X] := C (1 + 2 * (α : ℂ)) - C (2 * (α : ℂ) / H₀) * H with hF
  have hFe : ∀ w, F.eval w = 1 + 2 * (α : ℂ) * (1 - H.eval w / H₀) := fun w => by
    rw [hF]; simp only [eval_sub, eval_mul, eval_C]; ring
  have hre : ∀ w, ∀ q : ℝ, ‖H.eval w‖ ≤ q * (49 / 50) → 1 + 2 * α * (1 - q) ≤ ‖F.eval w‖ := by
    intro w q hq
    have h1 : ‖H.eval w / H₀‖ ≤ q := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      have hq0 : 0 ≤ q := by linarith [norm_nonneg (H.eval w)]
      nlinarith
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hFe, show 1 + 2 * (α : ℂ) * (1 - H.eval w / H₀) =
      1 + ((2 * α : ℝ) : ℂ) * (1 - H.eval w / H₀) by push_cast; ring, Complex.add_re,
      Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
    have h2 := (Complex.re_le_norm (H.eval w / H₀)).trans h1
    gcongr
  refine ⟨F, ?_, ?_, fun w hw => ?_, fun w hw hwε => ?_⟩
  · refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
    exact (natDegree_C_mul_le _ _).trans hH1
  · rw [coeff_zero_eq_eval_zero, hFe, ← hH₀, div_self hH0']; ring
  · refine le_trans ?_ (hre w (3 * A) (by linarith [hH2 w hw]))
    have : α * A = 1 / 32 := by rw [hα]; field_simp
    nlinarith
  · refine le_trans ?_ (hre w (3 / 10) ((hH4 w hw fun b hb => ?_).trans (by norm_num)))
    · linarith
    · rcases hwε with h | h
      · have h1 := Complex.abs_im_le_norm (w - b)
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
        linarith
      · have h1 := Complex.abs_re_le_norm (w - b)
        rw [Complex.sub_re, Complex.ofReal_re] at h1
        linarith [neg_le_abs (w.re - b)]

/-- Numerical relations between the parameters. -/
lemma parameters {s : ℕ} (hs : 8192 ≤ s) :
    2 * (6 * 2 ^ s) ≤ 16 ^ s ∧ 10 + 4 * s + 6 * 2 ^ s ≤ 16 ^ s ∧
      s * (6 * 2 ^ s + 7) ≤ 16 ^ s := by
  have h1 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
  have h2 : 16 ^ s = (2 ^ s) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h2]
  generalize 2 ^ s = t at h1 ⊢
  have h3 : 8192 ≤ t := by omega
  have h4 : t * t * 100 ≤ t ^ 4 := by
    calc t * t * 100 ≤ t * t * (t * t) := by gcongr; nlinarith
      _ = t ^ 4 := by ring
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc s * (6 * t + 7) ≤ t * (7 * t) := by gcongr <;> omega
    _ ≤ _ := by nlinarith

/-- **One factor.** -/
theorem exists_factor {s : ℕ} (hs : 8192 ≤ s) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ Real.exp (-(16 : ℝ) ^ s)) {m : ℕ} (hm : 16 ^ s ≤ m) (hm2 : m < 2 * 16 ^ s) :
    ∃ ζ : Fin m → ℂ, (∀ i, ‖ζ i‖ = 1) ∧ ∀ w ∈ largeSet (2048 / s),
      1 < (1 - c) ^ m * ‖∏ i, (w - ζ i)‖ := by
  obtain ⟨p1, p2, p3⟩ := parameters hs
  have hsR : (8192 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  set ε : ℝ := 2048 / s with hε
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := by rw [hε, div_le_iff₀ hs0]; linarith
  set N := 6 * 2 ^ s with hN
  set M := 16 ^ s with hM
  have hMR : ((M : ℕ) : ℝ) = (16 : ℝ) ^ s := by rw [hM]; push_cast; rfl
  rw [← hMR] at hc1
  obtain ⟨F, hF1, hF0, hF2, hF3⟩ := exists_perturbation hε0 (by linarith) (s := s)
    (by rw [hε]; field_simp; exact le_rfl)
  rw [← hN] at hF1 hF3
  set A : ℝ := 2 ^ N with hA
  have hA0 : 0 < A := by positivity
  have hA1 : 1 ≤ A := one_le_pow₀ one_le_two
  set α : ℝ := 1 / (32 * A) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hNm : N < m := by have := Nat.one_le_two_pow (n := s); omega
  have hne : ∀ w, ‖w‖ ≤ 1 → F.eval w ≠ 0 := fun w hw => norm_pos_iff.1 (by linarith [hF2 w hw])
  obtain ⟨ζ, hζ, hζe⟩ := exists_circle_zeros hF1 hF0 hne hNm
  refine ⟨ζ, hζ, fun w hw => ?_⟩
  rw [← hζe]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  -- the factor `(1 - c) ^ m`
  have hmc : 2 * (m * c) ≤ α / 8 := by
    have h1 : (m : ℝ) ≤ 2 * M := by exact_mod_cast hm2.le
    have h2 : 2 ^ 10 * (M * A) ≤ Real.exp M := by
      have e1 : (2 : ℝ) ^ 10 * (M * A) = 2 ^ (10 + 4 * s + N) := by
        rw [hMR, hA, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, pow_add, pow_add]; ring
      rw [e1]
      calc (2 : ℝ) ^ (10 + 4 * s + N) ≤ 2 ^ M := pow_le_pow_right₀ one_le_two p2
        _ ≤ Real.exp 1 ^ M := by gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
        _ = Real.exp M := by rw [← Real.exp_nat_mul, mul_one]
    have h3 : 2 ^ 10 * (M * A) * c ≤ 1 := by
      calc 2 ^ 10 * (M * A) * c ≤ Real.exp M * Real.exp (-M) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    have h4 : 2 * (m * c) ≤ 4 * (M * c) := by nlinarith
    refine h4.trans ?_
    rw [hα, div_div, le_div_iff₀ (by positivity)]
    linarith
  have hc2 : c ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have hpow : 1 - α / 16 ≤ (1 - c) ^ m := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -c by linarith) m
    rw [← sub_eq_add_neg] at this
    linarith
  -- the decay of the reflected term
  have hmN : (M : ℝ) / 2 ≤ ((m - N : ℕ) : ℝ) := by
    rw [Nat.cast_sub hNm.le]
    have h1 : 2 * (N : ℝ) ≤ M := by exact_mod_cast p1
    have h2 : (M : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hεM : (N : ℝ) + 7 ≤ ε * (M / 2) := by
    have h1 : (s : ℝ) * (N + 7) ≤ M := by exact_mod_cast p3
    rw [hε, div_mul_eq_mul_div, le_div_iff₀ hs0]
    linarith
  rcases hw with ⟨hw1, hw2⟩ | hw1
  · have hw1' : ‖w‖ ≤ 1 := by linarith
    have h1 := norm_mirror_ge (m := m) hF1 hne hw1'
    have h2 : ‖w‖ ^ (m - N) ≤ α / 4 := by
      calc ‖w‖ ^ (m - N) ≤ Real.exp (-ε) ^ (m - N) := by
            gcongr
            linarith [Real.add_one_le_exp (-ε)]
        _ = Real.exp (-(((m - N : ℕ) : ℝ) * ε)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-((N + 7 : ℕ) : ℝ)) := by
            rw [Real.exp_le_exp]; push_cast; nlinarith
        _ ≤ ((2 : ℝ) ^ (N + 7))⁻¹ := by
            rw [Real.exp_neg]
            gcongr
            rw [← mul_one ((N + 7 : ℕ) : ℝ), Real.exp_nat_mul]
            gcongr
            linarith [Real.add_one_le_exp (1 : ℝ)]
        _ = α / 4 := by rw [hα, hA, pow_add]; field_simp; norm_num
    have h3 := hF3 w hw1' hw2
    have h4 : (1 + α) * (1 - α / 4) ≤ ‖(mirror F N m).eval w‖ :=
      le_trans (by gcongr; linarith) h1
    calc (1 : ℝ) < (1 - α / 16) * ((1 + α) * (1 - α / 4)) := by nlinarith [mul_pos hα0 hα0]
      _ ≤ _ := mul_le_mul hpow h4 (by nlinarith) (by linarith)
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have hv : ‖(conj w)⁻¹‖ = ‖w‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
    have hv1 : ‖(conj w)⁻¹‖ ≤ 1 := by rw [hv]; exact inv_le_one_of_one_le₀ (by linarith)
    have h1 := norm_mirror_ge (m := m) hF1 hne hv1
    have h2 : 4 ≤ ‖w‖ ^ (m - N) := by
      calc (4 : ℝ) ≤ 1 + ((m - N : ℕ) : ℝ) * ε := by
            have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
            nlinarith
        _ ≤ (1 + ε) ^ (m - N) := one_add_mul_le_pow (by linarith) _
        _ ≤ _ := by gcongr
    have h3 : 4 ≤ ‖w‖ ^ m := h2.trans (pow_le_pow_right₀ (by linarith) (Nat.sub_le m N))
    have h4 : 3 / 4 * (3 / 4) ≤ ‖(mirror F N m).eval (conj w)⁻¹‖ := by
      refine le_trans ?_ h1
      gcongr
      · exact hF2 _ hv1
      · rw [hv, inv_pow]
        linarith [inv_anti₀ (by norm_num) h2]
    rw [mirror_symm hF1 hNm.le hw0, norm_mul, norm_pow, Complex.norm_conj]
    calc (1 : ℝ) < (1 - 1 / 32) * (4 * (3 / 4 * (3 / 4))) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by gcongr) (by norm_num) (by linarith)

/-- **All large degrees.** -/
theorem exists_circle_points {s : ℕ} (hs : 8192 ≤ s) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ Real.exp (-(16 : ℝ) ^ s)) (n : ℕ) (hn : 16 ^ s ≤ n) :
    ∃ ζ : Fin n → ℂ, (∀ i, ‖ζ i‖ = 1) ∧ ∀ w ∈ largeSet (2048 / s),
      1 < (1 - c) ^ n * ‖∏ i, (w - ζ i)‖ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h2 : n < 2 * 16 ^ s
    · exact exists_factor hs hc hc1 hn h2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hM : 0 < 16 ^ s := by positivity
      obtain ⟨ζ₁, h3, h4⟩ := exists_factor hs hc hc1 le_rfl (by omega : 16 ^ s < 2 * 16 ^ s)
      obtain ⟨ζ₂, h5, h6⟩ := ih k (by omega) (by omega)
      refine ⟨Fin.append ζ₁ ζ₂, fun i => ?_, fun w hw => ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact h3 i
        · rw [Fin.append_right]; exact h5 i
      · rw [Fin.prod_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        rw [norm_mul, pow_add, mul_mul_mul_comm]
        exact one_lt_mul_of_lt_of_le (h4 w hw) (h6 w hw).le

lemma volume_box (a b x y : ℝ) :
    volume (Icc a b ×ℂ Icc x y) = ENNReal.ofReal (b - a) * ENNReal.ofReal (y - x) := by
  have h1 := Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet (s := Icc a b ×ˢ Icc x y))
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc] at h1
  exact h1

/-- The complement of the large set is small. -/
lemma volume_compl_largeSet {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    volume (largeSet ε)ᶜ ≤ ENNReal.ofReal (40 * ε) := by
  have hπ := Real.pi_pos
  have hsub : (largeSet ε)ᶜ ⊆ (ball 0 (1 + ε) \ closedBall 0 (1 - 3 * ε)) ∪
      (Icc (-ε) (1 + ε) ×ℂ Icc (-ε) ε) := by
    intro w hw
    simp only [largeSet, mem_compl_iff, mem_ofPred_eq, not_or, not_and, not_le] at hw
    obtain ⟨h1, h2⟩ := hw
    by_cases h3 : ‖w‖ ≤ 1 - 3 * ε
    · obtain ⟨h4, h5⟩ := h1 h3
      rw [abs_lt] at h4
      refine Or.inr ⟨⟨h5.le, ?_⟩, h4.1.le, h4.2.le⟩
      exact (Complex.re_le_norm w).trans h2.le
    · exact Or.inl ⟨mem_ball_zero_iff.2 h2, fun h => h3 (mem_closedBall_zero_iff.1 h)⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [measure_sdiff ((closedBall_subset_ball (by linarith))) measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne, volume_ball_ofReal _ (by linarith),
    volume_closedBall_ofReal _ (by linarith), ← ENNReal.ofReal_sub _ (by positivity),
    volume_box, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (sub_nonneg.2 (by gcongr <;> linarith)) (by nlinarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [Real.pi_le_four, mul_pos hε hε, mul_nonneg hε.le (sub_nonneg.2 Real.pi_le_four)]

/-- The first parameter `s` in the construction. -/
def firstStep : ℕ := 8192

/-- The constant in the upper bound. -/
def circleConst : ℝ := 983040 + Real.pi * Real.log (2 + 16 ^ firstStep)

/-- **The upper bound for zeros on a circle.** -/
theorem circle_upper_bound {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1 - c) ∧ volume {w : ℂ | ‖∏ i, (w - z i)‖ ≤ 1} ≤
      ENNReal.ofReal (circleConst / Real.log (2 + min (n : ℝ) (Real.log (1 / c)))) := by
  set Y := min (n : ℝ) (Real.log (1 / c)) with hY
  have hR : 0 < 1 - c := by linarith
  have hY0 : 0 < Y := lt_min (by exact_mod_cast hn) (Real.log_pos (by rw [lt_div_iff₀ hc]; linarith))
  have hL : 0 < Real.log (2 + Y) := Real.log_pos (by linarith)
  have hC0 : 0 ≤ Real.pi * Real.log (2 + 16 ^ firstStep) :=
    mul_nonneg Real.pi_pos.le (Real.log_nonneg (by
      linarith [pow_pos (show (0 : ℝ) < 16 by norm_num) firstStep]))
  by_cases hbig : (16 : ℝ) ^ firstStep ≤ Y
  · obtain ⟨s, hs1, hs2⟩ := exists_nat_pow_near ((one_le_pow₀ (by norm_num)).trans hbig)
      (show (1 : ℝ) < 16 by norm_num)
    have hs : firstStep ≤ s := by
      by_contra h
      exact absurd (hbig.trans_lt hs2) (not_lt.2 (pow_le_pow_right₀ (by norm_num) (by omega)))
    replace hs : 8192 ≤ s := hs
    have hsR : (8192 : ℝ) ≤ s := by exact_mod_cast hs
    have hs0 : (0 : ℝ) < s := by linarith
    have hcs : c ≤ Real.exp (-(16 : ℝ) ^ s) := by
      have h1 := hs1.trans (min_le_right _ _)
      rw [one_div, Real.log_inv] at h1
      rw [← Real.log_le_iff_le_exp hc]; linarith
    have hns : 16 ^ s ≤ n := by exact_mod_cast hs1.trans (min_le_left _ _)
    obtain ⟨ζ, hζ, hbad⟩ := exists_circle_points hs hc hcs n hns
    refine ⟨fun i => ((1 - c : ℝ) : ℂ) * ζ i, fun i => ?_, ?_⟩
    · rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have hsub : {w : ℂ | ‖∏ i, (w - ((1 - c : ℝ) : ℂ) * ζ i)‖ ≤ 1} ⊆
        (fun w : ℂ => (1 - c)⁻¹ • w) ⁻¹' (largeSet (2048 / s))ᶜ := by
      intro w hw hin
      have h1 := hbad _ hin
      simp only [Complex.real_smul, Complex.ofReal_inv] at h1
      refine absurd h1 (not_lt.2 (le_trans (le_of_eq ?_) hw))
      have hR' : ((1 - c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      rw [norm_prod, norm_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      nth_rewrite 1 [← Real.norm_of_nonneg hR.le]
      rw [← Complex.norm_real, ← norm_mul, mul_sub, mul_inv_cancel_left₀ hR']
    refine (measure_mono hsub).trans ?_
    rw [Measure.addHaar_preimage_smul _ (inv_ne_zero hR.ne'), Complex.finrank_real_complex, inv_pow,
      inv_inv, abs_of_pos (by positivity)]
    calc ENNReal.ofReal ((1 - c) ^ 2) * volume (largeSet (2048 / s))ᶜ
        ≤ 1 * ENNReal.ofReal (40 * (2048 / s)) := by
          gcongr
          · exact ENNReal.ofReal_le_one.2 (pow_le_one₀ hR.le (by linarith))
          · exact volume_compl_largeSet (by positivity) (by rw [div_le_iff₀ hs0]; linarith)
      _ ≤ _ := by
          rw [one_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.log (2 + Y) ≤ 12 * s := by
            have h2 : 2 + Y ≤ 16 ^ (s + 2) := by
              have : (1 : ℝ) ≤ 16 ^ (s + 1) := one_le_pow₀ (by norm_num)
              rw [pow_succ _ (s + 1)]; linarith
            have h3 := Real.log_le_log (by linarith) h2
            rw [Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h3
            push_cast at h3
            nlinarith [Real.log_two_lt_d9]
          rw [mul_div_assoc', div_le_div_iff₀ hs0 hL, circleConst]
          nlinarith
  · refine ⟨fun _ => ((1 - c : ℝ) : ℂ), fun _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg hR.le], ?_⟩
    have hsub : {w : ℂ | ‖∏ _i : Fin n, (w - ((1 - c : ℝ) : ℂ))‖ ≤ 1} ⊆
        closedBall ((1 - c : ℝ) : ℂ) 1 := fun w hw => by
      rw [mem_ofPred_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow,
        pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at hw
      rwa [mem_closedBall, dist_eq_norm]
    refine (measure_mono hsub).trans ?_
    rw [volume_closedBall_ofReal _ zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_pow, mul_one, le_div_iff₀ hL, circleConst]
    have h1 : Real.log (2 + Y) ≤ Real.log (2 + 16 ^ firstStep) :=
      Real.log_le_log (by linarith) (by linarith [not_le.1 hbig])
    nlinarith [Real.pi_pos]

end

end ErdosContinuumLemniscateArea
