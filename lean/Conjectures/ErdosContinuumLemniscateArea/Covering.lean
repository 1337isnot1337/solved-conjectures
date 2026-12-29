import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Averages over enlarged disjoint discs

A discrete form of the maximal theorem in `L²`. If the discs `B (x i) (r i)` are disjoint, then the
averages of `f` over the discs `B (x i) (N r i)` are square summable with weights `(r i)²`. The
file also has the bound for the part of a function above a height, from a weak fourth-power bound.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {ι : Type*} {x : ι → ℂ} {r a : ι → ℝ}

lemma volume_ball_ofReal (z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (ball z ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [Complex.volume_ball, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hρ]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm

lemma volume_closedBall_ofReal (z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (closedBall z ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [Complex.volume_closedBall, ← Complex.volume_ball, volume_ball_ofReal z hρ]

/-- The weak estimate at one height. -/
lemma weak_step (s : Finset ι) (hr : ∀ i ∈ s, 0 < r i) {N : ℝ} (hN : 1 ≤ N)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => ball (x i) (r i)) {f : ℂ → ℝ≥0∞}
    (hf : Measurable f) {t : ℝ} (ht : 0 < t)
    (h : ∀ i ∈ s, ENNReal.ofReal (t * r i ^ 2) ≤ ∫⁻ z in ball (x i) (N * r i), f z) :
    ENNReal.ofReal t * ∑ i ∈ s, ENNReal.ofReal (r i ^ 2) ≤ ENNReal.ofReal (50 * N ^ 2) *
      ∫⁻ z, {z | ENNReal.ofReal (t / (2 * Real.pi * N ^ 2)) < f z}.indicator f z := by
  classical
  have hN0 : 0 < N := by linarith
  have hπ := Real.pi_pos
  set θ := t / (2 * Real.pi * N ^ 2) with hθ
  set F := {z | ENNReal.ofReal θ < f z}.indicator f with hF
  have hFm : Measurable F := hf.indicator (measurableSet_lt measurable_const hf)
  -- the large part carries at least one half of the integral
  have half : ∀ i ∈ s, ENNReal.ofReal (t * r i ^ 2 / 2) ≤ ∫⁻ z in ball (x i) (N * r i), F z := by
    intro i hi
    have hri := hr i hi
    have h1 : ∀ z, f z ≤ F z + ENNReal.ofReal θ := fun z => by
      by_cases hz : ENNReal.ofReal θ < f z
      · rw [hF, indicator_of_mem (show z ∈ {z | ENNReal.ofReal θ < f z} from hz)]
        exact le_self_add
      · rw [hF, indicator_of_notMem (show z ∉ {z | ENNReal.ofReal θ < f z} from hz), zero_add]
        exact not_lt.1 hz
    have h2 : ENNReal.ofReal (t * r i ^ 2 / 2) + ENNReal.ofReal (t * r i ^ 2 / 2) ≤
        (∫⁻ z in ball (x i) (N * r i), F z) + ENNReal.ofReal (t * r i ^ 2 / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      refine (h i hi).trans ((lintegral_mono h1).trans (le_of_eq ?_))
      rw [lintegral_add_right _ measurable_const, setLIntegral_const,
        volume_ball_ofReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [hθ]; field_simp
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2
  obtain ⟨M, hM⟩ := (s.image fun i => N * r i).exists_le
  obtain ⟨u, hus, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (s : Set ι) x (fun i => N * r i) M (fun i hi => hM _ (Finset.mem_image_of_mem _ hi)) 5
    (by norm_num)
  have hufin : u.Finite := s.finite_toSet.subset hus
  lift u to Finset ι using hufin
  have hus' : ∀ i ∈ u, i ∈ s := fun i hi => hus hi
  have hsum : ENNReal.ofReal Real.pi * ∑ i ∈ s, ENNReal.ofReal (r i ^ 2) ≤
      ∑ i ∈ u, ENNReal.ofReal (Real.pi * (5 * (N * r i)) ^ 2) := by
    calc ENNReal.ofReal Real.pi * ∑ i ∈ s, ENNReal.ofReal (r i ^ 2)
        = ∑ i ∈ s, volume (ball (x i) (r i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [volume_ball_ofReal _ (hr i hi).le, ENNReal.ofReal_mul hπ.le]
      _ = volume (⋃ i ∈ s, ball (x i) (r i)) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
      _ ≤ volume (⋃ i ∈ u, closedBall (x i) (5 * (N * r i))) := by
          refine measure_mono (iUnion₂_subset fun i hi => ?_)
          obtain ⟨b, hb, hsub⟩ := hcov i hi
          refine subset_biUnion_of_mem (u := fun i => closedBall (x i) (5 * (N * r i))) hb |>.trans'
            (Subset.trans ?_ hsub)
          exact ball_subset_closedBall.trans (closedBall_subset_closedBall
            (le_mul_of_one_le_left (hr i hi).le hN))
      _ ≤ ∑ i ∈ u, volume (closedBall (x i) (5 * (N * r i))) := measure_biUnion_finset_le _ _
      _ = _ := Finset.sum_congr rfl fun i hi => volume_closedBall_ofReal _ (by
          have := hr i (hus' i hi); positivity)
  have hdu : (u : Set ι).PairwiseDisjoint fun i => ball (x i) (N * r i) :=
    hud.mono fun i => ball_subset_closedBall
  have hint : ∑ i ∈ u, ∫⁻ z in ball (x i) (N * r i), F z ≤ ∫⁻ z, F z := by
    rw [← lintegral_biUnion_finset hdu fun _ _ => measurableSet_ball]
    exact setLIntegral_le_lintegral _ _
  have h3 : ENNReal.ofReal Real.pi * (ENNReal.ofReal t * ∑ i ∈ s, ENNReal.ofReal (r i ^ 2)) ≤
      ENNReal.ofReal Real.pi * (ENNReal.ofReal (50 * N ^ 2) * ∫⁻ z, F z) := by
    calc ENNReal.ofReal Real.pi * (ENNReal.ofReal t * ∑ i ∈ s, ENNReal.ofReal (r i ^ 2))
        = ENNReal.ofReal t * (ENNReal.ofReal Real.pi * ∑ i ∈ s, ENNReal.ofReal (r i ^ 2)) := by
          ring
      _ ≤ ENNReal.ofReal t * ∑ i ∈ u, ENNReal.ofReal (Real.pi * (5 * (N * r i)) ^ 2) := by gcongr
      _ = ENNReal.ofReal (Real.pi * (50 * N ^ 2)) *
            ∑ i ∈ u, ENNReal.ofReal (t * r i ^ 2 / 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (Real.pi * (50 * N ^ 2)) * ∫⁻ z, F z := by
          gcongr
          exact (Finset.sum_le_sum fun i hi => half i (hus' i hi)).trans hint
      _ = _ := by rw [ENNReal.ofReal_mul hπ.le, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hπ).ne' ENNReal.ofReal_ne_top).1 h3

lemma lintegral_layer {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ t in Ioi (0 : ℝ), (Iio b).indicator (fun t => ENNReal.ofReal (2 * t)) t =
      ENNReal.ofReal (b ^ 2) := by
  rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun t : ℝ => 2 * t)
      ((continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => by have := ht.1; positivity)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_const_mul, integral_id]
  ring

lemma volume_heights {θ : ℝ} (hθ : 0 < θ) (y : ℝ≥0∞) :
    volume (Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal (t * θ) < y}) ≤ ENNReal.ofReal (1 / θ) * y := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · rw [ENNReal.mul_top (by simpa using hθ)]; exact le_top
  · have hsub : Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal (t * θ) < y} ⊆ Ioo 0 (1 / θ * y.toReal) := by
      rintro t ⟨h0, ht⟩
      refine ⟨h0, ?_⟩
      have h1 : t * θ < y.toReal := (ENNReal.ofReal_lt_iff_lt_toReal
        (mul_nonneg (le_of_lt h0) hθ.le) hy).1 ht
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hθ]; exact h1
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hy]

/-- **Square summability of averages over enlarged disjoint discs.** -/
theorem sum_averages_le (s : Finset ι) (hr : ∀ i ∈ s, 0 < r i) (ha : ∀ i ∈ s, 0 ≤ a i) {N : ℝ}
    (hN : 1 ≤ N) (hdisj : (s : Set ι).PairwiseDisjoint fun i => ball (x i) (r i)) {f : ℂ → ℝ≥0∞}
    (hf : Measurable f)
    (h : ∀ i ∈ s, ENNReal.ofReal (a i * r i ^ 2) ≤ ∫⁻ z in ball (x i) (N * r i), f z) :
    ∑ i ∈ s, ENNReal.ofReal ((a i * r i) ^ 2) ≤
      ENNReal.ofReal (200 * Real.pi * N ^ 4) * ∫⁻ z, f z ^ 2 := by
  classical
  have hN0 : 0 < N := by linarith
  set θ := 1 / (2 * Real.pi * N ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  let Φ : ℝ → ℂ → ℝ≥0∞ := fun t z => {z | ENNReal.ofReal (t * θ) < f z}.indicator f z
  have hset : MeasurableSet {p : ℝ × ℂ | ENNReal.ofReal (p.1 * θ) < f p.2} :=
    measurableSet_lt (measurable_fst.mul_const θ).ennreal_ofReal (hf.comp measurable_snd)
  have hΦ : Measurable (Function.uncurry Φ) := by
    have e : Function.uncurry Φ =
        {p : ℝ × ℂ | ENNReal.ofReal (p.1 * θ) < f p.2}.indicator fun p => f p.2 := by
      funext p; rfl
    rw [e]; exact (hf.comp measurable_snd).indicator hset
  have hlayer' : ∀ i, Measurable ((Iio (a i)).indicator fun t => ENNReal.ofReal (2 * t)) :=
    fun i => Measurable.indicator (by fun_prop) measurableSet_Iio
  have hlayer : ∀ i, Measurable fun t =>
      ENNReal.ofReal (r i ^ 2) * (Iio (a i)).indicator (fun t => ENNReal.ofReal (2 * t)) t :=
    fun i => measurable_const.mul (hlayer' i)
  have hΦi : Measurable fun t => ∫⁻ z, Φ t z := hΦ.lintegral_prod_right'
  calc ∑ i ∈ s, ENNReal.ofReal ((a i * r i) ^ 2)
      = ∑ i ∈ s, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (r i ^ 2) *
          (Iio (a i)).indicator (fun t => ENNReal.ofReal (2 * t)) t := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [lintegral_const_mul _ (hlayer' i), lintegral_layer (ha i hi), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = ∫⁻ t in Ioi (0 : ℝ), ∑ i ∈ s, ENNReal.ofReal (r i ^ 2) *
          (Iio (a i)).indicator (fun t => ENNReal.ofReal (2 * t)) t :=
        (lintegral_finsetSum _ fun i _ => hlayer i).symm
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (100 * N ^ 2) * ∫⁻ z, Φ t z := by
        refine setLIntegral_mono (measurable_const.mul hΦi) fun t ht => ?_
        have ht0 : 0 < t := ht
        have h1 := weak_step (s.filter fun i => t < a i)
          (fun i hi => hr i (Finset.mem_filter.1 hi).1) hN
          (hdisj.subset fun i hi => (Finset.mem_filter.1 hi).1) hf ht0 fun i hi => by
            obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
            exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans (h i hi1)
        have e1 : ∑ i ∈ s, ENNReal.ofReal (r i ^ 2) *
            (Iio (a i)).indicator (fun t => ENNReal.ofReal (2 * t)) t = 2 * (ENNReal.ofReal t *
            ∑ i ∈ s.filter fun i => t < a i, ENNReal.ofReal (r i ^ 2)) := by
          rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : t < a i
          · rw [indicator_of_mem (show t ∈ Iio (a i) from hi), ite_eq_left hi,
              ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
            ring
          · rw [indicator_of_notMem (show t ∉ Iio (a i) from hi), ite_eq_right hi]; simp
        rw [e1]
        refine (mul_le_mul_right h1 2).trans (le_of_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul two_pos.le]
        have e2 : t / (2 * Real.pi * N ^ 2) = t * θ := by rw [hθ]; ring
        rw [e2]
        congr 2; ring
    _ = ENNReal.ofReal (100 * N ^ 2) * ∫⁻ z, ∫⁻ t in Ioi (0 : ℝ), Φ t z := by
        rw [lintegral_const_mul _ hΦi, lintegral_lintegral_swap hΦ.aemeasurable]
    _ ≤ ENNReal.ofReal (100 * N ^ 2) * ∫⁻ z, ENNReal.ofReal (1 / θ) * f z ^ 2 := by
        gcongr with z
        have hms : MeasurableSet {t : ℝ | ENNReal.ofReal (t * θ) < f z} :=
          measurableSet_lt (measurable_id.mul_const θ).ennreal_ofReal measurable_const
        have e3 : ∀ t, Φ t z = {t : ℝ | ENNReal.ofReal (t * θ) < f z}.indicator (fun _ => f z) t :=
          fun t => rfl
        simp only [e3]
        rw [setLIntegral_indicator hms, setLIntegral_const, inter_comm]
        calc f z * volume (Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal (t * θ) < f z})
            ≤ f z * (ENNReal.ofReal (1 / θ) * f z) := by gcongr; exact volume_heights hθ0 _
          _ = _ := by ring
    _ = _ := by
        rw [lintegral_const_mul _ (hf.pow_const 2), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [hθ]; field_simp; ring

/-- The square integral of the part above a height, from a weak fourth-power bound. -/
theorem lintegral_excess_le {g : ℂ → ℝ} {C L₀ Λ : ℝ} (hg : Measurable g) (hC : 0 ≤ C)
    (hL₀ : 0 < L₀) (hΛ : L₀ ≤ Λ)
    (h : ∀ L, L₀ ≤ L → volume {z | L ≤ g z} ≤ ENNReal.ofReal (C / L ^ 4)) :
    ∫⁻ z, ENNReal.ofReal (g z - Λ) ^ 2 ≤ ENNReal.ofReal (8 * C / Λ ^ 2) := by
  have hΛ0 : 0 < Λ := by linarith
  have hS : ∀ k : ℕ, MeasurableSet {z | 2 ^ k * Λ ≤ g z} := fun k =>
    measurableSet_le measurable_const hg
  have hpt : ∀ z, ENNReal.ofReal (g z - Λ) ^ 2 ≤
      ∑' k : ℕ, {z | 2 ^ k * Λ ≤ g z}.indicator
        (fun _ => ENNReal.ofReal ((2 ^ (k + 1) * Λ) ^ 2)) z := by
    intro z
    by_cases hz : g z ≤ Λ
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; simp
    · push Not at hz
      obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := g z / Λ) (y := 2)
        ((one_le_div₀ hΛ0).2 hz.le) (by norm_num)
      rw [le_div_iff₀ hΛ0] at hk1
      rw [div_lt_iff₀ hΛ0] at hk2
      refine le_trans ?_ (ENNReal.le_tsum k)
      rw [indicator_of_mem (show z ∈ {z | 2 ^ k * Λ ≤ g z} from hk1),
        ← ENNReal.ofReal_pow (by linarith)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  calc ∫⁻ z, ENNReal.ofReal (g z - Λ) ^ 2
      ≤ ∫⁻ z, ∑' k : ℕ, {z | 2 ^ k * Λ ≤ g z}.indicator
          (fun _ => ENNReal.ofReal ((2 ^ (k + 1) * Λ) ^ 2)) z := lintegral_mono hpt
    _ = ∑' k : ℕ, ENNReal.ofReal ((2 ^ (k + 1) * Λ) ^ 2) * volume {z | 2 ^ k * Λ ≤ g z} := by
        rw [lintegral_tsum fun k => (measurable_const.indicator (hS k)).aemeasurable]
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator (hS k), setLIntegral_const]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * C / Λ ^ 2 * (1 / 2) ^ k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        refine (mul_le_mul_right (h (2 ^ k * Λ) (by nlinarith)) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (2 ^ (k + 1) * Λ) ^ 2 * (C / (2 ^ k * Λ) ^ 4) =
            4 * C / Λ ^ 2 * (1 / (2 ^ k * 2 ^ k)) := by
          rw [pow_succ]; field_simp; ring
        rw [e, one_div_pow]
        gcongr
        nlinarith
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
        congr 1; ring

end

end ErdosContinuumLemniscateArea
