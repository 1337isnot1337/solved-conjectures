import Conjectures.CoveringIndexConvexBodies.Bodies
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Powers of the disc

Lemmas 6 and 8 and Proposition 7 of the written proof. The disc is first treated as the unit disc
in `ℂ`; the final statements are about the unit disc of `EuclideanSpace ℝ (Fin 2)`.
-/

open Set MeasureTheory Metric
open scoped Pointwise Real ENNReal

namespace CoveringIndexConvexBodies

section Ball

variable {V : Type*} [NormedAddCommGroup V]

lemma mem_translate_ball [NormedSpace ℝ V] {l : ℝ} (hl : 0 < l) {c x : V} :
    x ∈ (c +ᵥ l • closedBall (0 : V) 1 : Set V) ↔ ‖x - c‖ ≤ l := by
  rw [mem_translate]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    nlinarith
  · intro h
    refine ⟨l⁻¹ • (x - c), ?_, by simp [smul_smul, hl.ne']⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hl.le,
      inv_mul_le_iff₀ hl]
    linarith

/-- Lemma 8, in the following form: if every unit vector has inner product at least `√3 / 2`
(angle at most `π / 6`) with some member of the finite set `S` of unit vectors, then
`1 + |S|` balls of radius `1 / 2` cover the unit ball. -/
theorem covNum_closedBall_le [InnerProductSpace ℝ V] (S : Finset V) (hS : ∀ u ∈ S, ‖u‖ = 1)
    (h : ∀ x : V, ‖x‖ = 1 → ∃ u ∈ S, √3 / 2 ≤ inner ℝ x u) :
    covNum (1 / 2) (closedBall (0 : V) 1) ≤ 1 + S.card := by
  classical
  refine covNum_le (t := insert 0 (S.image fun u => (√3 / 2) • u)) ?_ ?_
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    simp only [mem_iUnion, exists_prop, mem_translate_ball (show (0 : ℝ) < 1 / 2 by norm_num)]
    rcases le_total ‖x‖ (1 / 2) with h1 | h1
    · exact ⟨0, Finset.mem_insert_self _ _, by simpa using h1⟩
    have hx0 : 0 < ‖x‖ := by linarith
    obtain ⟨u, hu, h2⟩ := h (‖x‖⁻¹ • x) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne'])
    refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu), ?_⟩
    rw [inner_smul_left, RCLike.conj_to_real, le_inv_mul_iff₀ hx0] at h2
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h4 : 0 ≤ √3 := Real.sqrt_nonneg 3
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hS u hu, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := S) (f := fun u : V => (√3 / 2) • u)
    omega

end Ball

/-! ### Seven discs -/

lemma covNum_disc_le : covNum (1 / 2) (closedBall (0 : ℂ) 1) ≤ 7 := by
  classical
  refine (covNum_closedBall_le
    ((Finset.range 6).image fun j : ℕ => Complex.exp ((j * (π / 3) : ℝ) * Complex.I)) ?_ ?_).trans
    ?_
  · intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact Complex.norm_exp_ofReal_mul_I _
  · intro x hx
    let n : ℤ := round (x.arg / (π / 3))
    have hpi := Real.pi_pos
    have hn : |x.arg - n * (π / 3)| ≤ π / 6 := by
      have h1 : |x.arg / (π / 3) - n| ≤ 1 / 2 := abs_sub_round (x.arg / (π / 3))
      have h2 : x.arg - n * (π / 3) = (x.arg / (π / 3) - n) * (π / 3) := by field_simp
      rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 3)]
      nlinarith
    have h6 : 0 ≤ n % 6 := Int.emod_nonneg _ (by norm_num)
    have h6' : n % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2
      (show (n % 6).toNat < 6 by omega)), ?_⟩
    have hx' : x = Complex.exp ((x.arg : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x, hx]
      simp
    have hcast : (((n % 6).toNat : ℕ) : ℝ) = n - 6 * ((n / 6 : ℤ) : ℝ) := by
      have h7 : (((n % 6).toNat : ℕ) : ℤ) = n - 6 * (n / 6) := by
        rw [Int.toNat_of_nonneg h6]
        omega
      exact_mod_cast h7
    have hcos : inner ℝ x (Complex.exp ((((n % 6).toNat : ℕ) * (π / 3) : ℝ) * Complex.I)) =
        Real.cos (x.arg - n * (π / 3)) := by
      conv_lhs => rw [hx']
      rw [hcast, Complex.inner]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      rw [show ((n : ℝ) - 6 * ((n / 6 : ℤ) : ℝ)) * (π / 3) =
        n * (π / 3) - ((n / 6 : ℤ) : ℝ) * (2 * π) by ring, Real.cos_sub_int_mul_two_pi,
        Real.sin_sub_int_mul_two_pi, Real.cos_sub]
      ring
    rw [hcos, ← Real.cos_pi_div_six, ← Real.cos_abs (x.arg - _)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hn
  · have := Finset.card_image_le (s := Finset.range 6)
      (f := fun j : ℕ => Complex.exp ((j * (π / 3) : ℝ) * Complex.I))
    rw [Finset.card_range] at this
    omega

/-! ### The measure on the disc -/

private instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The map from the circle `ℝ / 2πℤ` to `ℂ`. -/
noncomputable def circ (θ : AddCircle (2 * π)) : ℂ := (AddCircle.toCircle θ : ℂ)

lemma circ_coe (x : ℝ) : circ x = Complex.exp (x * Complex.I) := by
  rw [circ, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 2
  have := Real.pi_pos
  push_cast
  field_simp

lemma continuous_circ : Continuous circ :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

lemma injective_circ : Function.Injective circ :=
  Circle.coe_injective.comp (AddCircle.injective_toCircle Real.two_pi_pos.ne')

/-- The measure `μ` in Lemma 6: mass one at the centre, and total mass `π / arcsin l` spread
uniformly over the unit circle. -/
noncomputable def discMeasure (l : ℝ) : Measure ℂ :=
  Measure.dirac 0 + ENNReal.ofReal (1 / (2 * Real.arcsin l)) • Measure.map circ volume

instance (l : ℝ) : IsFiniteMeasure (discMeasure l) := by
  unfold discMeasure
  have : IsFiniteMeasure (ENNReal.ofReal (1 / (2 * Real.arcsin l)) • Measure.map circ volume) :=
    ⟨by
      rw [Measure.smul_apply, Measure.map_apply continuous_circ.measurable .univ, preimage_univ,
        AddCircle.measure_univ, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  infer_instance

lemma discMeasure_apply (l : ℝ) {T : Set ℂ} (hT : MeasurableSet T) :
    discMeasure l T = T.indicator 1 0 +
      ENNReal.ofReal (1 / (2 * Real.arcsin l)) * volume (circ ⁻¹' T) := by
  rw [discMeasure, Measure.add_apply, Measure.dirac_apply' _ hT, Measure.smul_apply,
    Measure.map_apply continuous_circ.measurable hT, smul_eq_mul]

lemma discMeasure_disc {l : ℝ} (hl : 0 < l) :
    discMeasure l (closedBall 0 1) = ENNReal.ofReal (1 + π / Real.arcsin l) := by
  have hb : 0 < Real.arcsin l := Real.arcsin_pos.2 hl
  have h1 : circ ⁻¹' closedBall 0 1 = univ := by
    refine eq_univ_of_forall fun θ => ?_
    simp [circ]
  have hpi := Real.pi_pos
  rw [discMeasure_apply l isClosed_closedBall.measurableSet, h1, AddCircle.measure_univ,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
    indicator_of_mem (by simp), Pi.one_apply, ENNReal.ofReal_one]
  congr 2
  field_simp

/-- A disc of radius `l ≤ 1 / 2` has measure at most one. -/
lemma discMeasure_le_one {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (c : ℂ) :
    discMeasure l (c +ᵥ l • closedBall (0 : ℂ) 1) ≤ 1 := by
  have hb : 0 < Real.arcsin l := Real.arcsin_pos.2 hl
  have hset : (c +ᵥ l • closedBall (0 : ℂ) 1 : Set ℂ) = closedBall c l := by
    ext x
    rw [mem_translate_ball hl, mem_closedBall, dist_eq_norm]
  have hpi := Real.pi_pos
  rw [hset, discMeasure_apply l isClosed_closedBall.measurableSet]
  rcases le_or_gt ‖c‖ l with hc | hc
  · have h0 : volume (circ ⁻¹' closedBall c l) = 0 := by
      have hsub : circ ⁻¹' closedBall c l ⊆ circ ⁻¹' {2 * c} := by
        intro θ hθ
        rw [mem_preimage, mem_closedBall, dist_eq_norm] at hθ
        have h1 : ‖circ θ‖ = 1 := by simp [circ]
        rw [mem_preimage, mem_singleton_iff, ← sub_eq_zero, ← norm_eq_zero]
        have h2 := parallelogram_law_with_norm ℝ (circ θ - c) c
        rw [sub_add_cancel, h1, show circ θ - c - c = circ θ - 2 * c by ring] at h2
        have h3 := norm_nonneg (circ θ - c)
        have h4 := norm_nonneg c
        have h5 : ‖circ θ - 2 * c‖ * ‖circ θ - 2 * c‖ ≤ 0 := by nlinarith
        exact mul_self_eq_zero.1 (le_antisymm h5 (mul_self_nonneg _))
      have hss : (circ ⁻¹' {2 * c}).Subsingleton := subsingleton_singleton.preimage injective_circ
      refine measure_mono_null hsub ?_
      rcases hss.eq_empty_or_singleton with h | ⟨x, h⟩
      · rw [h, measure_empty]
      · rw [h, ← closedBall_zero, AddCircle.volume_closedBall]
        simp
    rw [h0, mul_zero, add_zero]
    exact indicator_le_self' (fun _ _ => zero_le) _
  · have h0 : (0 : ℂ) ∉ closedBall c l := by
      rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
      exact not_le.2 hc
    rw [indicator_of_notMem h0, zero_add]
    have hsub : circ ⁻¹' closedBall c l ⊆
        closedBall ((c.arg : ℝ) : AddCircle (2 * π)) (Real.arcsin l) := by
      intro θ hθ
      rw [mem_preimage, mem_closedBall, dist_eq_norm] at hθ
      rw [mem_closedBall, dist_eq_norm]
      obtain ⟨t, ht, hθt⟩ : ∃ t : ℝ, |t| ≤ π ∧ θ = ((c.arg + t : ℝ) : AddCircle (2 * π)) := by
        obtain ⟨t, ht, h⟩ := AddCircle.coe_image_Icc_eq (2 * π) (-π) ▸
          mem_univ (θ - ((c.arg : ℝ) : AddCircle (2 * π)))
        refine ⟨t, abs_le.2 ⟨ht.1, by linarith [ht.2]⟩, ?_⟩
        rw [AddCircle.coe_add, h, add_sub_cancel]
      have hnorm : ‖θ - ((c.arg : ℝ) : AddCircle (2 * π))‖ = |t| := by
        rw [hθt, AddCircle.coe_add, add_sub_cancel_left,
          (AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').2]
        rw [abs_of_pos Real.two_pi_pos]
        linarith
      rw [hnorm]
      have hsq : ‖circ θ - c‖ ^ 2 = 1 + ‖c‖ ^ 2 - 2 * ‖c‖ * Real.cos t := by
        have hc' : c = (‖c‖ : ℂ) * Complex.exp (c.arg * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I c).symm
        have h1 : circ θ - c = Complex.exp (c.arg * Complex.I) *
            (Complex.exp (t * Complex.I) - ‖c‖) := by
          conv_lhs => rw [hc', hθt, circ_coe]
          push_cast
          rw [add_mul, Complex.exp_add]
          ring
        rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm,
          Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [Real.sin_sq_add_cos_sq t]
      have hcos : Real.cos (Real.arcsin l) ≤ Real.cos |t| := by
        rw [Real.cos_arcsin, Real.cos_abs]
        have h1 : √(1 - l ^ 2) ^ 2 = 1 - l ^ 2 := Real.sq_sqrt (by nlinarith)
        have h2 : ‖circ θ - c‖ ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hθ 2
        have h3 : 0 < ‖c‖ := hl.trans hc
        have h4 := sq_nonneg (‖c‖ - √(1 - l ^ 2))
        have h5 : 2 * ‖c‖ * √(1 - l ^ 2) ≤ 2 * ‖c‖ * Real.cos t := by nlinarith
        exact le_of_mul_le_mul_left h5 (by positivity)
      by_contra hlt
      rw [not_le] at hlt
      exact absurd hcos (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi hb.le ht hlt))
    calc ENNReal.ofReal (1 / (2 * Real.arcsin l)) * volume (circ ⁻¹' closedBall c l)
        ≤ ENNReal.ofReal (1 / (2 * Real.arcsin l)) * ENNReal.ofReal (2 * Real.arcsin l) := by
          refine mul_le_mul_right ((measure_mono hsub).trans ?_) _
          rw [AddCircle.volume_closedBall]
          exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity),
            ENNReal.ofReal_one]

/-! ### Lemma 6 and Proposition 7 for the disc in `ℂ` -/

/-- The power `D ^ k` of the unit disc of `ℂ`. -/
def discPowC (k : ℕ) : Set (Fin k → ℂ) := univ.pi fun _ => closedBall 0 1

lemma isBody_discPowC (k : ℕ) : IsBody (discPowC k) := (isBody_closedBall 0).pi

lemma le_covNum_discPowC (k : ℕ) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) :
    (1 + π / Real.arcsin l) ^ k ≤ covNum l (discPowC k) := by
  obtain ⟨t, ht, hc⟩ := exists_cover_card ((isBody_discPowC k).exists_cover hl.ne')
  have hb : 0 < Real.arcsin l := Real.arcsin_pos.2 hl
  have hpi := Real.pi_pos
  have h1 := measure_le_card (Measure.pi fun _ : Fin k => discMeasure l) (a := 1) (fun c => ?_) ht
  · rw [discPowC, Measure.pi_pi] at h1
    simp only [discMeasure_disc hl, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_one] at h1
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _), hc] at h1
    exact h1
  · have h2 : (c +ᵥ l • discPowC k : Set (Fin k → ℂ)) ⊆
        univ.pi fun i => (c i +ᵥ l • closedBall (0 : ℂ) 1 : Set ℂ) := by
      intro x hx i _
      obtain ⟨y, hy, rfl⟩ := mem_translate.1 hx
      exact mem_translate.2 ⟨y i, hy i (mem_univ i), rfl⟩
    refine (measure_mono h2).trans ?_
    rw [Measure.pi_pi]
    exact Finset.prod_le_one fun i _ => discMeasure_le_one hl hl' (c i)

lemma three_div_le {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) : 3 / l ≤ π / Real.arcsin l := by
  have hb : 0 < Real.arcsin l := Real.arcsin_pos.2 hl
  have hpi := Real.pi_pos
  have h : Real.arcsin l ≤ l * (π / 3) := by
    rw [Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by nlinarith, by nlinarith⟩]
    have h1 := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, hpi.le⟩)
      (show π / 6 ∈ Icc 0 π from ⟨by positivity, by linarith⟩)
      (show 0 ≤ 1 - 2 * l by linarith) (show 0 ≤ 2 * l by linarith) (by ring)
    simp only [smul_eq_mul, Real.sin_zero, Real.sin_pi_div_six, mul_zero, zero_add] at h1
    rw [show 2 * l * (π / 6) = l * (π / 3) by ring] at h1
    linarith
  rw [div_le_div_iff₀ hl hb]
  nlinarith

lemma le_covNum_discPowC' {k : ℕ} (hk : 2 ≤ k) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) :
    2 * 7 ^ k * (1 - l) ≤ covNum l (discPowC k) := by
  refine le_trans ?_ (le_covNum_discPowC k hl hl')
  have h1 := three_div_le hl hl'
  have h2 : 6 ≤ 3 / l := (le_div_iff₀ hl).2 (by linarith)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h3 : (98 : ℝ) * (1 - l) ≤ (1 + 3 / l) ^ 2 := by
    have h4 : 3 / l * l = 3 := div_mul_cancel₀ _ hl.ne'
    generalize 3 / l = q at *
    have h5 : l = 3 / q := by field_simp; linarith
    have hq : 0 < q := by linarith
    have h6 : 98 * (1 - 3 / q) = (98 * q - 294) / q := by field_simp; ring
    rw [h5, h6, div_le_iff₀ hq]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2)) hq.le]
  calc 2 * 7 ^ (j + 2) * (1 - l) = 7 ^ j * (98 * (1 - l)) := by ring
    _ ≤ (1 + π / Real.arcsin l) ^ j * (1 + π / Real.arcsin l) ^ 2 := by
        refine mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) j)
          (h3.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)) (by linarith) ?_
        exact pow_nonneg (by linarith) j
    _ = _ := by rw [← pow_add]

lemma covNum_discPowC_le (k : ℕ) : covNum (1 / 2) (discPowC k) ≤ 7 ^ k :=
  (covNum_pi_le ((isBody_closedBall 0).exists_cover (by norm_num))).trans
    (Nat.pow_le_pow_left covNum_disc_le k)

lemma coin_discPowC_prod_cube {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    coin (discPowC k ×ˢ cube r) = 2 ^ (r + 1) * 7 ^ k := by
  apply le_antisymm
  · have h := coin_le_two_mul ((covNum_prod_cube_le r ((isBody_discPowC k).exists_cover
      (l := 1 / 2) (by norm_num))).trans (Nat.mul_le_mul_left _ (covNum_discPowC_le k)))
    push_cast at h
    exact h.trans_eq (by ring)
  · refine le_coin fun l hl hl' => ?_
    have h1 := le_covNum_prod_cube (K := discPowC k) r hl (by linarith)
      (((isBody_discPowC k).prod (isBody_cube r)).exists_cover hl.ne')
    have h2 : (2 : ℝ) ^ r * covNum l (discPowC k) ≤ covNum l (discPowC k ×ˢ cube r) := by
      exact_mod_cast h1
    refine le_trans ?_ h2
    calc (2 : ℝ) ^ (r + 1) * 7 ^ k * (1 - l) = 2 ^ r * (2 * 7 ^ k * (1 - l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_covNum_discPowC' hk hl hl') (by positivity)

/-! ### The statements for the disc in `ℝ²` -/

/-- The power `D ^ k` of the unit disc `D` of the Euclidean plane. -/
def discPow (k : ℕ) : Set (Fin k → Euc 2) := univ.pi fun _ => closedBall 0 1

lemma isBody_discPow (k : ℕ) : IsBody (discPow k) := (isBody_closedBall 0).pi

/-- The isometry between `ℂ ^ k` and `(ℝ²) ^ k`. -/
noncomputable def powEquiv (k : ℕ) : (Fin k → ℂ) ≃ₗ[ℝ] (Fin k → Euc 2) :=
  LinearEquiv.piCongrRight fun _ => Complex.orthonormalBasisOneI.repr.toLinearEquiv

lemma powEquiv_image (k : ℕ) : powEquiv k '' discPowC k = discPow k := by
  ext x
  rw [LinearEquiv.image_eq_preimage_symm]
  simp only [discPowC, discPow, mem_preimage, mem_univ_pi, mem_closedBall_zero_iff]
  refine forall_congr' fun i => ?_
  change ‖Complex.orthonormalBasisOneI.repr.symm (x i)‖ ≤ 1 ↔ _
  rw [LinearIsometryEquiv.norm_map]

/-- Lemma 6. -/
theorem le_covNum_discPow_prod_cube (k r : ℕ) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) :
    2 ^ r * (1 + π / Real.arcsin l) ^ k ≤ covNum l (discPow k ×ˢ cube r) := by
  have h1 := le_covNum_prod_cube (K := discPow k) r hl (by linarith)
    (((isBody_discPow k).prod (isBody_cube r)).exists_cover hl.ne')
  have h2 : (2 : ℝ) ^ r * covNum l (discPow k) ≤ covNum l (discPow k ×ˢ cube r) := by
    exact_mod_cast h1
  have h3 : covNum l (discPow k) = covNum l (discPowC k) := by
    rw [← powEquiv_image]
    exact covNum_affine_image (powEquiv k).toAffineEquiv
  rw [h3] at h2
  exact (mul_le_mul_of_nonneg_left (le_covNum_discPowC k hl hl') (by positivity)).trans h2

/-- Proposition 7, for products with a cube of any dimension `r`:
`coin (D ^ k × [-1, 1] ^ r) = 2 ^ (r + 1) * 7 ^ k` for `k ≥ 2`. -/
theorem coin_discPow_prod_cube {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    coin (discPow k ×ˢ cube r) = 2 ^ (r + 1) * 7 ^ k := by
  rw [← coin_discPowC_prod_cube hk r, ← powEquiv_image,
    ← coin_linear_image ((powEquiv k).prodCongr (LinearEquiv.refl ℝ (Fin r → ℝ)))]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y, hy, h⟩, h2⟩
    exact ⟨(y, x.2), ⟨hy, h2⟩, Prod.ext h rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.1, hy.1, rfl⟩, hy.2⟩

/-- Proposition 7 for `r = 0`: `coin (D ^ k) = 2 * 7 ^ k` for `k ≥ 2`. -/
theorem coin_discPow {k : ℕ} (hk : 2 ≤ k) : coin (discPow k) = 2 * 7 ^ k := by
  have h := coin_discPow_prod_cube hk 0
  rw [← coin_linear_image (LinearEquiv.prodUnique (R := ℝ) (M := Fin k → Euc 2)
    (M₂ := Fin 0 → ℝ))] at h
  rw [zero_add, pow_one] at h
  rw [← h]
  congr 1
  ext x
  constructor
  · exact fun hx => ⟨(x, 0), ⟨hx, fun i => i.elim0⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy.1

end CoveringIndexConvexBodies
