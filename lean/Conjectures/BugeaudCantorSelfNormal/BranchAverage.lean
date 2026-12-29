import Conjectures.BugeaudCantorSelfNormal.SquareLaw
import Conjectures.BugeaudCantorSelfNormal.Stop

/-!
# Averages of the numbers of branches

The number of words of length `n` realized on the `n`-th parameter interval has bounded second
moments, and its averages over `n` are bounded for almost every coding.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {m : ℕ}

/-- The choices of constants for a localized family. -/
structure Setup (p u : Fin m → ℝ) (r : ℝ) (β ξ β' ξ' : ℝ → ℝ) (A B D κ c C α : ℝ) (L : ℕ)
    (γ : ℝ) : Prop where
  weights : Weights p
  r_pos : 0 < r
  r_lt : r < 1
  maps : ∀ i, 0 ≤ u i ∧ r + u i ≤ 1
  family : Family β ξ β' ξ' A B D κ
  c_pos : 0 < c
  c_lt : c < 1
  C_nonneg : 0 ≤ C
  α_pos : 0 < α
  power : ∀ x h : ℝ, 0 ≤ h → ssLaw p r u (Icc x (x + h)) ≤ ENNReal.ofReal (C * h ^ α)
  gap : Gap L γ (β '' Icc 0 1)
  small : D * (1 + (A - 1)⁻¹) * c < γ
  contract : 16 * (C * (4 / r * (A⁻¹) ^ L) ^ α) ≤ 1
  meas_base : Measurable β
  meas_start : Measurable ξ

/-- The number of branches of order `n`. -/
noncomputable def cnt (r : ℝ) (u : Fin m → ℝ) (β ξ : ℝ → ℝ) (c : ℝ) (n : ℕ) (ω : Code m) : ℝ :=
  brn β ξ n (sIvl r u β c n ω)

namespace Setup

variable {p u : Fin m → ℝ} {r : ℝ} {β ξ β' ξ' : ℝ → ℝ} {A B D κ c C α : ℝ} {L : ℕ} {γ : ℝ}
  (S : Setup p u r β ξ β' ξ' A B D κ c C α L γ)
include S

lemma stopping (n : ℕ) : Stopping (stop r u β c n) :=
  stopping_stop S.r_pos S.r_lt S.maps S.family S.c_pos n

lemma stop_le (n h : ℕ) (ω : Code m) : stop r u β c n ω ≤ stop r u β c (n + h) ω :=
  stop_mono S.r_pos S.r_lt S.maps S.family S.c_pos n h ω

lemma stop_le' {n k : ℕ} (h : n ≤ k) (ω : Code m) : stop r u β c n ω ≤ stop r u β c k ω := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact S.stop_le n j ω

lemma det_sIvl (n : ℕ) : Determined (stop r u β c n) (sIvl r u β c n) :=
  determined_sIvl S.r_pos S.r_lt S.maps S.family S.c_pos n

lemma sIvl_sub (n : ℕ) (ω : Code m) : sIvl r u β c n ω ⊆ Icc 0 1 :=
  ivl_subset S.r_pos S.maps _ ω

lemma sIvl_nonempty (n : ℕ) (ω : Code m) : (sIvl r u β c n ω).Nonempty :=
  ⟨_, left_mem_ivl S.r_pos _ ω⟩

lemma det_cnt (n : ℕ) : Determined (stop r u β c n) (cnt r u β ξ c n) := by
  intro ω ω' h
  rw [cnt, cnt, S.det_sIvl n ω ω' h]

lemma measurable_cnt (n : ℕ) : Measurable (cnt r u β ξ c n) :=
  (S.det_cnt n).measurable (S.stopping n)

omit S in
lemma cnt_nonneg (n : ℕ) (ω : Code m) : 0 ≤ cnt r u β ξ c n ω := Nat.cast_nonneg _

lemma cnt_le (n : ℕ) (ω : Code m) : cnt r u β ξ c n ω ≤ ((⌊B⌋₊ : ℝ) + 1) ^ n := by
  unfold cnt; exact_mod_cast S.family.brn_le_pow (S.sIvl_sub n ω) n

lemma abs_cnt_le (n : ℕ) (ω : Code m) : |cnt r u β ξ c n ω| ≤ ((⌊B⌋₊ : ℝ) + 1) ^ n := by
  rw [abs_of_nonneg (cnt_nonneg n ω)]; exact S.cnt_le n ω

/-- The number of the words of order `n` on the interval of `ω` whose entry points lie in the
later interval. -/
noncomputable def _root_.BugeaudCantorSelfNormal.surv (r : ℝ) (u : Fin m → ℝ) (β ξ : ℝ → ℝ) (c : ℝ)
    (n h : ℕ) (ω ω' : Code m) : ℝ :=
  (entering β ξ n (sIvl r u β c n ω) (sIvl r u β c (n + h) ω')).ncard

lemma surv_le (n h : ℕ) (ω ω' : Code m) : surv r u β ξ c n h ω ω' ≤ cnt r u β ξ c n ω := by
  unfold cnt surv; exact_mod_cast S.family.entering_ncard_le (S.sIvl_sub n ω) n _

lemma measurableSet_hit (n h : ℕ) (e : ℝ) (ω : Code m) :
    MeasurableSet {ω' | e ∈ sIvl r u β c (n + h) (splice ω (stop r u β c n ω) ω')} := by
  have h1 : MeasurableSet {z | e ∈ sIvl r u β c (n + h) z} := by
    have h2 : Determined (stop r u β c (n + h)) fun z => e ∈ sIvl r u β c (n + h) z := by
      intro z z' hz
      change (e ∈ sIvl r u β c (n + h) z') = (e ∈ sIvl r u β c (n + h) z)
      rw [S.det_sIvl (n + h) z z' hz]
    exact (h2.measurable (S.stopping (n + h))).setOf
  exact measurable_tail (S.stopping n) ω h1

lemma surv_eq (n h : ℕ) (ω ω' : Code m) :
    surv r u β ξ c n h ω ω' = ∑ w ∈ (S.family.image_finite (S.sIvl_sub n ω) n).toFinset,
      {z | entry β ξ n (sIvl r u β c n ω) w ∈ sIvl r u β c (n + h) z}.indicator 1 ω' := by
  classical
  simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, surv, ← ncard_coe_finset]
  congr 2
  ext w; simp [entering]

/-- The conditional expectation of the number of surviving entry points. -/
lemma integral_surv : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (h : ℕ) (ω : Code m),
    Measurable (fun ω' => surv r u β ξ c n h ω (splice ω (stop r u β c n ω) ω')) ∧
    ∫ ω', surv r u β ξ c n h ω (splice ω (stop r u β c n ω) ω') ∂(codeLaw p)
      ≤ C * (4 / r * (A⁻¹) ^ h) ^ α * cnt r u β ξ c n ω := by
  have hP := S.weights.isProbabilityMeasure_code
  obtain ⟨n₀, hn₀⟩ := hit_prob S.r_pos S.r_lt S.maps S.family S.c_pos S.c_lt S.power
  refine ⟨n₀, fun n hn h ω => ?_⟩
  set W := (S.family.image_finite (S.sIvl_sub n ω) n).toFinset with hW
  have e1 : ∀ ω', surv r u β ξ c n h ω (splice ω (stop r u β c n ω) ω')
      = ∑ w ∈ W, {ω' | entry β ξ n (sIvl r u β c n ω) w ∈ sIvl r u β c (n + h)
        (splice ω (stop r u β c n ω) ω')}.indicator 1 ω' := fun ω' => S.surv_eq n h ω _
  have hm := fun e => S.measurableSet_hit n h e ω
  simp only [e1]
  have hA : 0 < A := by linarith [S.family.one_lt]
  have hr := S.r_pos
  refine ⟨Finset.measurable_sum _ fun w _ => measurable_one.indicator (hm _), ?_⟩
  have hi : ∀ w ∈ W, Integrable ({ω' | entry β ξ n (sIvl r u β c n ω) w ∈ sIvl r u β c (n + h)
      (splice ω (stop r u β c n ω) ω')}.indicator (1 : Code m → ℝ)) (codeLaw p) := fun w _ =>
    (integrable_const (1 : ℝ)).indicator (hm _)
  rw [integral_finsetSum _ hi]
  have hC := S.C_nonneg
  have h2 : (W.card : ℝ) = cnt r u β ξ c n ω := by
    rw [cnt, brn, ncard_eq_toFinset_card _ (S.family.image_finite (S.sIvl_sub n ω) n)]
  calc _ ≤ ∑ _w ∈ W, C * (4 / r * (A⁻¹) ^ h) ^ α := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [integral_indicator_one (hm _), measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hn₀ n hn h ω _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, h2, mul_comm]

lemma cnt_later_le (n h : ℕ) (ω : Code m) :
    (brn β ξ n (sIvl r u β c (n + h) ω) : ℝ) ≤ 1 + surv r u β ξ c n h ω ω := by
  have h1 := S.family.brn_le_entering (S.sIvl_sub n ω)
    (sIvl_mono S.r_pos S.r_lt S.maps S.family S.c_pos n h ω) n
  unfold surv; exact_mod_cast h1

/-- Variation of the orbit points on a later interval. -/
lemma osc_le (n h : ℕ) (ω : Code m) {y s : ℝ} (hy : y ∈ sIvl r u β c (n + h) ω)
    (hs : s ∈ sIvl r u β c (n + h) ω) (hw : word β ξ n y = word β ξ n s) :
    |orb β ξ n y - orb β ξ n s| ≤ D * (1 + (A - 1)⁻¹) * c * (A⁻¹) ^ h := by
  have F := S.family
  have hA := F.one_lt
  have hD := F.D_nonneg
  have hy' := S.sIvl_sub _ ω hy
  have h1 := F.orb_lip hy' (S.sIvl_sub _ ω hs) n hw
  have h2 := length_le S.r_pos S.r_lt S.maps F S.c_pos (n + h) ω hy
  set l := r ^ stop r u β c (n + h) ω
  have hl0 : 0 < l := pow_pos S.r_pos _
  have h3 : |y - s| ≤ l := abs_le.2 ⟨by linarith [hy.1, hs.2], by linarith [hy.2, hs.1]⟩
  have hb := (F.base y hy').1
  have hb0 : 0 < β y := by linarith
  have h4 : β y ^ n * l ≤ c * (A⁻¹) ^ h := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h2
    rw [pow_add]
    calc _ ≤ β y ^ n * l * β y ^ h := by gcongr
      _ = _ := by ring
  have hG : 0 ≤ (A - 1)⁻¹ := inv_nonneg.2 (by linarith)
  calc _ ≤ β y ^ n * (D * (1 + (A - 1)⁻¹) * l) := h1.trans (by gcongr)
    _ = D * (1 + (A - 1)⁻¹) * (β y ^ n * l) := by ring
    _ ≤ D * (1 + (A - 1)⁻¹) * (c * (A⁻¹) ^ h) := by gcongr
    _ = _ := by ring

/-- The pointwise branching inequality. -/
lemma cnt_add_le {n : ℕ} (hn : 1 ≤ n) (ω : Code m) :
    cnt r u β ξ c (n + L) ω ≤ 2 * (1 + surv r u β ξ c n L ω ω) := by
  have hA := S.family.one_lt
  have hA1 : (A⁻¹) ^ L ≤ 1 := pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hA).le
  have hG : 0 ≤ (A - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 := S.family.brn_add_le (S.sIvl_sub (n + L) ω) hn S.gap fun y hy s hs hw =>
    ((S.osc_le n L ω hy hs hw).trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg
      S.family.D_nonneg (by linarith)) S.c_pos.le) hA1)).trans_lt S.small
  have h2 := S.cnt_later_le (ξ := ξ) n L ω
  have h3 : cnt r u β ξ c (n + L) ω ≤ 2 * brn β ξ n (sIvl r u β c (n + L) ω) := by
    unfold cnt; exact_mod_cast h1
  linarith

/-- First and second conditional moments. -/
lemma cond_moments : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ω : Code m,
    cavg p (stop r u β c n) (cnt r u β ξ c (n + L)) ω ≤ 2 + cnt r u β ξ c n ω / 4 ∧
    cavg p (stop r u β c n) (fun ω => cnt r u β ξ c (n + L) ω ^ 2) ω
      ≤ 8 + cnt r u β ξ c n ω ^ 2 / 2 := by
  have hP := S.weights.isProbabilityMeasure_code
  obtain ⟨n₀, hn₀⟩ := S.integral_surv
  refine ⟨max n₀ 1, fun n hn ω => ?_⟩
  obtain ⟨hZm, hZ⟩ := hn₀ n ((le_max_left _ _).trans hn) L ω
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  set K := cnt r u β ξ c n ω with hK
  have hK0 : 0 ≤ K := cnt_nonneg n ω
  set Z : Code m → ℝ := fun ω' => surv r u β ξ c n L ω (splice ω (stop r u β c n ω) ω') with hZdef
  have hZ0 : ∀ ω', 0 ≤ Z ω' := fun ω' => Nat.cast_nonneg _
  have hZK : ∀ ω', Z ω' ≤ K := fun ω' => S.surv_le n L ω _
  have hZi : Integrable Z (codeLaw p) := Integrable.of_bound hZm.aestronglyMeasurable K
    (ae_of_all _ fun ω' => by rw [Real.norm_of_nonneg (hZ0 _)]; exact hZK _)
  have hq : ∫ ω', Z ω' ∂(codeLaw p) ≤ K / 16 := by
    refine hZ.trans ?_
    have := mul_le_mul_of_nonneg_right S.contract hK0
    linarith
  have key : ∀ ω', cnt r u β ξ c (n + L) (splice ω (stop r u β c n ω) ω') ≤ 2 * (1 + Z ω') := by
    intro ω'
    have h1 := S.cnt_add_le hn1 (splice ω (stop r u β c n ω) ω')
    have h2 : sIvl r u β c n (splice ω (stop r u β c n ω) ω') = sIvl r u β c n ω :=
      (S.det_sIvl n).splice ω ω'
    simp only [surv, h2] at h1
    exact h1
  have hKm : Measurable fun ω' => cnt r u β ξ c (n + L) (splice ω (stop r u β c n ω) ω') :=
    (S.measurable_cnt (n + L)).comp (measurable_tail (S.stopping n) ω)
  have hK2 : ∀ ω', 0 ≤ cnt r u β ξ c (n + L) (splice ω (stop r u β c n ω) ω') := fun _ =>
    cnt_nonneg _ _
  constructor
  · unfold cavg
    have h1 : ∫ ω', cnt r u β ξ c (n + L) (splice ω (stop r u β c n ω) ω') ∂(codeLaw p)
        ≤ ∫ ω', 2 * (1 + Z ω') ∂(codeLaw p) :=
      integral_mono_of_nonneg (ae_of_all _ hK2) (((integrable_const 1).add hZi).const_mul 2)
        (ae_of_all _ key)
    rw [integral_const_mul, integral_add (integrable_const 1) hZi] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    linarith
  · unfold cavg
    have h1 : ∫ ω', cnt r u β ξ c (n + L) (splice ω (stop r u β c n ω) ω') ^ 2 ∂(codeLaw p)
        ≤ ∫ ω', 8 * (1 + K * Z ω') ∂(codeLaw p) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω' => sq_nonneg _)
        (((integrable_const 1).add (hZi.const_mul K)).const_mul 8) (ae_of_all _ fun ω' => ?_)
      have h2 := pow_le_pow_left₀ (hK2 ω') (key ω') 2
      have h3 := mul_le_mul_of_nonneg_right (hZK ω') (hZ0 ω')
      simp only
      nlinarith [sq_nonneg (1 - Z ω')]
    rw [integral_const_mul, integral_add (integrable_const 1) (hZi.const_mul K),
      integral_const_mul] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    have h4 := mul_le_mul_of_nonneg_left hq hK0
    nlinarith

/-- **Bounded second moments.** -/
lemma second_moment : ∃ M : ℝ, ∀ n, ∫ ω, cnt r u β ξ c n ω ^ 2 ∂(codeLaw p) ≤ M := by
  have hP := S.weights.isProbabilityMeasure_code
  obtain ⟨n₀, hn₀⟩ := S.cond_moments
  have hint : ∀ n, Integrable (fun ω => cnt r u β ξ c n ω ^ 2) (codeLaw p) := fun n =>
    Integrable.of_bound ((S.measurable_cnt n).pow_const 2).aestronglyMeasurable
      ((((⌊B⌋₊ : ℝ) + 1) ^ n) ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (cnt_nonneg n ω) (S.cnt_le n ω) 2)
  set I : ℕ → ℝ := fun n => ∫ ω, cnt r u β ξ c n ω ^ 2 ∂(codeLaw p) with hI
  have hI0 : ∀ n, 0 ≤ I n := fun n => integral_nonneg fun ω => sq_nonneg _
  refine ⟨16 + ∑ n ∈ Finset.range (n₀ + L + 1), I n, fun n => ?_⟩
  have hs : 0 ≤ ∑ n ∈ Finset.range (n₀ + L + 1), I n := Finset.sum_nonneg fun n _ => hI0 n
  change I n ≤ _
  -- a positive delay is needed for the recursion
  have hL : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    have h1 := S.contract
    have h2 := S.power 0 1 zero_le_one
    have h3 : ssLaw p r u (Icc 0 (0 + 1)) = 1 := by
      rw [ssLaw_apply _ _ _ measurableSet_Icc]
      convert measure_univ (μ := codeLaw p)
      refine eq_univ_of_forall fun ω => ?_
      rw [zero_add]; exact code_mem S.r_pos S.r_lt u S.maps ω
    rw [h3, Real.one_rpow, mul_one, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff S.C_nonneg] at h2
    rw [hL0, pow_zero, mul_one] at h1
    have h4 : 1 ≤ (4 / r) ^ α := Real.one_le_rpow (by
      rw [one_le_div S.r_pos]; linarith [S.r_lt]) S.α_pos.le
    nlinarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n (n₀ + L + 1) with h | h
    · have := Finset.single_le_sum (fun n _ => hI0 n) (Finset.mem_range.2 h)
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + L := ⟨n - L, by omega⟩
      have h1 := integral_cavg S.weights (S.stopping k)
        (F := fun ω => cnt r u β ξ c (k + L) ω ^ 2) ((S.measurable_cnt _).pow_const 2)
        (C := (((⌊B⌋₊ : ℝ) + 1) ^ (k + L)) ^ 2) fun ω => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (cnt_nonneg _ ω) (S.cnt_le _ ω) 2
      have h2 : ∫ ω, cavg p (stop r u β c k) (fun ω => cnt r u β ξ c (k + L) ω ^ 2) ω ∂(codeLaw p)
          ≤ ∫ ω, (8 + cnt r u β ξ c k ω ^ 2 / 2) ∂(codeLaw p) :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun ω' => sq_nonneg _)
          ((integrable_const 8).add ((hint k).div_const 2))
          (ae_of_all _ fun ω => (hn₀ k (by omega) ω).2)
      rw [h1, integral_add (integrable_const 8) ((hint k).div_const 2), integral_div] at h2
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
      have h3 := ih k (by omega)
      change I (k + L) ≤ 8 + I k / 2 at h2
      linarith

/-- **Averages of the numbers of branches are bounded** for almost every coding. -/
theorem ae_bounded_cnt :
    ∀ᵐ ω ∂(codeLaw p), ∃ M : ℝ, ∀ N, avg (fun n => cnt r u β ξ c n ω) N ≤ M := by
  have hP := S.weights.isProbabilityMeasure_code
  obtain ⟨n₀, hn₀⟩ := S.cond_moments
  obtain ⟨M, hM⟩ := S.second_moment
  set E : ℕ → Code m → ℝ := fun n ω =>
    cnt r u β ξ c (n + L) ω - cavg p (stop r u β c n) (cnt r u β ξ c (n + L)) ω with hE
  have hKm := fun n => S.measurable_cnt n
  have hKb := fun n => S.abs_cnt_le n
  have hdet : ∀ n, Determined (stop r u β c (n + L)) (E n) := by
    intro n ω ω' h
    simp only [hE]
    rw [S.det_cnt (n + L) ω ω' h, ((determined_cavg (S.stopping n) _).mono
      (S.stop_le n L)) ω ω' h]
  have hEb : ∀ n, ∀ ω, |E n ω| ≤ ((⌊B⌋₊ : ℝ) + 1) ^ (n + L) + ((⌊B⌋₊ : ℝ) + 1) ^ (n + L) :=
    fun n ω => (abs_sub _ _).trans (add_le_add (hKb _ ω)
      (abs_cavg_le S.weights (hKb _) ω))
  have h1 := ae_tendsto_avg_squares (P := codeLaw p) (D := E)
    (fun n => (hdet n).measurable (S.stopping _)) (fun n => ⟨_, hEb n⟩) (M := M)
    (fun n => (integral_sub_cavg_sq_le S.weights (S.stopping n) (hKm _) (hKb _)).trans (hM _)) L
    (fun k n hkn => integral_mul_sub_cavg S.weights (S.stopping n)
      ((hdet k).mono (S.stop_le' hkn)) (hEb k) (hKm _) (hKb _))
  filter_upwards [h1] with ω hω
  refine bounded_avg (fun n => cnt_nonneg n ω) (n₀ := n₀) (L := L) (D := fun n => E n ω)
    (fun n hn => ?_) hω
  have := (hn₀ n hn ω).1
  simp only [hE]; linarith

end Setup

end BugeaudCantorSelfNormal
