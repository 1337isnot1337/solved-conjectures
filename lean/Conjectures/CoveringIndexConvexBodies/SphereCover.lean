import Conjectures.CoveringIndexConvexBodies.Cap
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.MeasureTheory.Integral.Average

/-!
# Covering the sphere by caps

Lemmas 9 and 10 of the written proof: an upper bound for the least number of closed caps of
angular radius `π / 6` that cover the sphere, and estimates for the size of a cap.
-/

open Set MeasureTheory Metric Module
open scoped Real

namespace CoveringIndexConvexBodies

/-! ### Lemma 9 -/

lemma sphMeasure_cap_eq {k : ℕ} (u : sphere (0 : Euc (k + 2)) 1) {θ : ℝ} (h0 : 0 ≤ θ)
    (hπ : θ ≤ π) :
    sphMeasure (k + 2) (cap (u : Euc (k + 2)) θ) = ENNReal.ofReal (capSize (k + 2) θ) := by
  rw [← sphMeasure_cap (mem_sphere_zero_iff_norm.1 u.2) h0 hπ, ofReal_measureReal]

lemma capSize_nonneg (k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0 ≤ capSize (k + 2) θ := by
  rw [← sphMeasure_cap (k := k) (u := EuclideanSpace.single 0 1) (by simp) h0 hπ]
  exact measureReal_nonneg

lemma capSize_le_one (k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : capSize (k + 2) θ ≤ 1 := by
  rw [← sphMeasure_cap (k := k) (u := EuclideanSpace.single 0 1) (by simp) h0 hπ]
  exact measureReal_le_one

/-- One step of the covering: some cap contains at least the average part of `A`. -/
lemma exists_cap (k : ℕ) {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ π) {A : Set (sphere (0 : Euc (k + 2)) 1)}
    (hA : MeasurableSet A) : ∃ u : sphere (0 : Euc (k + 2)) 1,
      (sphMeasure (k + 2)).real (A \ cap (u : Euc (k + 2)) φ) ≤
        (1 - capSize (k + 2) φ) * (sphMeasure (k + 2)).real A := by
  let σ := sphMeasure (k + 2)
  let R : Set (sphere (0 : Euc (k + 2)) 1 × sphere (0 : Euc (k + 2)) 1) :=
    {p | p.2 ∈ A ∧ InnerProductGeometry.angle (p.2 : Euc (k + 2)) p.1 ≤ φ}
  have hR : MeasurableSet R := by
    have h : Measurable fun p : sphere (0 : Euc (k + 2)) 1 × sphere (0 : Euc (k + 2)) 1 =>
        InnerProductGeometry.angle (p.2 : Euc (k + 2)) p.1 := by
      unfold InnerProductGeometry.angle
      fun_prop
    exact (measurable_snd hA).inter (measurableSet_le h measurable_const)
  have h1 : ∫⁻ u, σ (A ∩ cap (u : Euc (k + 2)) φ) ∂σ =
      ENNReal.ofReal (capSize (k + 2) φ) * σ A := by
    calc ∫⁻ u, σ (A ∩ cap (u : Euc (k + 2)) φ) ∂σ = (σ.prod σ) R := (Measure.prod_apply hR).symm
      _ = ∫⁻ x, σ ((fun u => (u, x)) ⁻¹' R) ∂σ := Measure.prod_apply_symm hR
      _ = ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (capSize (k + 2) φ)) x ∂σ := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ A
          · rw [indicator_of_mem hx, ← sphMeasure_cap_eq x h0 hπ]
            congr 1
            ext u
            simp only [R, cap, mem_preimage, mem_ofPred_eq, hx, true_and,
              InnerProductGeometry.angle_comm]
          · rw [indicator_of_notMem hx]
            convert measure_empty (μ := σ)
            exact eq_empty_of_forall_notMem fun u hu => hx hu.1
      _ = _ := by rw [lintegral_indicator_const hA]
  obtain ⟨u, hu⟩ := exists_lintegral_le (μ := σ)
    (f := fun u => σ (A ∩ cap (u : Euc (k + 2)) φ)) (by
      rw [h1]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  rw [h1] at hu
  refine ⟨u, ?_⟩
  have h2 : capSize (k + 2) φ * σ.real A ≤ σ.real (A ∩ cap (u : Euc (k + 2)) φ) := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) hu
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (capSize_nonneg k h0 hπ)] at this
  have h3 := measureReal_inter_add_sdiff (μ := σ) (s := A) (measurableSet_cap (u : Euc (k + 2)) φ)
  linarith

/-- `N` caps of radius `φ` that leave at most the part `(1 - Ω(φ)) ^ N` of the sphere. -/
lemma exists_caps (k : ℕ) {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ π) (N : ℕ) :
    ∃ S : Finset (sphere (0 : Euc (k + 2)) 1), S.card ≤ N ∧
      MeasurableSet {x : sphere (0 : Euc (k + 2)) 1 | ∀ u ∈ S, x ∉ cap (u : Euc (k + 2)) φ} ∧
      (sphMeasure (k + 2)).real {x | ∀ u ∈ S, x ∉ cap (u : Euc (k + 2)) φ} ≤
        (1 - capSize (k + 2) φ) ^ N := by
  classical
  have h1 := capSize_le_one k h0 hπ
  induction N with
  | zero => exact ⟨∅, by simp⟩
  | succ N ih =>
    obtain ⟨S, hc, hm, hS⟩ := ih
    obtain ⟨u, hu⟩ := exists_cap k h0 hπ hm
    have h2 : {x : sphere (0 : Euc (k + 2)) 1 | ∀ v ∈ insert u S, x ∉ cap (v : Euc (k + 2)) φ} =
        {x | ∀ v ∈ S, x ∉ cap (v : Euc (k + 2)) φ} \ cap (u : Euc (k + 2)) φ := by
      ext x
      simp only [Finset.mem_insert, forall_eq_or_imp, mem_ofPred_eq, mem_sdiff]
      tauto
    refine ⟨insert u S, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
    · rw [h2]
      exact hm.diff (measurableSet_cap _ _)
    · rw [h2, pow_succ']
      exact hu.trans (mul_le_mul_of_nonneg_left hS (by linarith))

/-- A maximal family of disjoint caps of radius `η` in `A`. -/
lemma exists_packing (k : ℕ) {η : ℝ} (h0 : 0 < η) (hπ : η ≤ π)
    (A : Set (sphere (0 : Euc (k + 2)) 1)) :
    ∃ F : Finset (sphere (0 : Euc (k + 2)) 1),
      F.card * capSize (k + 2) η ≤ (sphMeasure (k + 2)).real A ∧
      ∀ x : sphere (0 : Euc (k + 2)) 1, cap (x : Euc (k + 2)) η ⊆ A →
        ∃ u ∈ F, InnerProductGeometry.angle (x : Euc (k + 2)) u ≤ 2 * η := by
  classical
  have hpos : 0 < capSize (k + 2) η :=
    div_pos (integral_sin_pos _ h0 hπ) (integral_sin_pos _ Real.pi_pos le_rfl)
  let P : Finset (sphere (0 : Euc (k + 2)) 1) → Prop := fun F =>
    (∀ u ∈ F, cap (u : Euc (k + 2)) η ⊆ A) ∧
      (F : Set (sphere (0 : Euc (k + 2)) 1)).PairwiseDisjoint fun u => cap (u : Euc (k + 2)) η
  have hcard : ∀ F, P F → F.card * capSize (k + 2) η ≤ (sphMeasure (k + 2)).real A := by
    intro F hF
    calc F.card * capSize (k + 2) η
        = ∑ u ∈ F, (sphMeasure (k + 2)).real (cap (u : Euc (k + 2)) η) := by
          rw [Finset.sum_congr rfl fun u _ =>
            sphMeasure_cap (mem_sphere_zero_iff_norm.1 u.2) h0.le hπ]
          simp
      _ = (sphMeasure (k + 2)).real (⋃ u ∈ F, cap (u : Euc (k + 2)) η) :=
          (measureReal_biUnion_finset hF.2 fun u _ => measurableSet_cap _ _).symm
      _ ≤ _ := measureReal_mono (iUnion₂_subset hF.1)
  have hne : {n | ∃ F, P F ∧ F.card = n}.Nonempty :=
    ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hbdd : BddAbove {n | ∃ F, P F ∧ F.card = n} := by
    refine ⟨⌊1 / capSize (k + 2) η⌋₊, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hpos]
    exact (hcard F hF).trans measureReal_le_one
  obtain ⟨F, hF, hFc⟩ := Nat.sSup_mem hne hbdd
  refine ⟨F, hcard F hF, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hmem : ∀ u : sphere (0 : Euc (k + 2)) 1, u ∈ cap (u : Euc (k + 2)) η := by
    intro u
    change InnerProductGeometry.angle (u : Euc (k + 2)) u ≤ η
    rw [InnerProductGeometry.angle_self (fun h => by
      have := mem_sphere_zero_iff_norm.1 u.2
      rw [h, norm_zero] at this
      exact zero_ne_one this)]
    exact h0.le
  have hdisj : ∀ u ∈ F, Disjoint (cap (x : Euc (k + 2)) η) (cap (u : Euc (k + 2)) η) := by
    intro u hu
    refine Set.disjoint_left.2 fun y hy hy' => absurd (hcon u hu) (not_lt.2 ?_)
    have h1 := InnerProductGeometry.angle_le_angle_add_angle (x : Euc (k + 2)) y u
    have h2 : InnerProductGeometry.angle (y : Euc (k + 2)) x ≤ η := hy
    have h3 : InnerProductGeometry.angle (y : Euc (k + 2)) u ≤ η := hy'
    rw [InnerProductGeometry.angle_comm] at h2
    linarith
  have hxF : x ∉ F := fun h => Set.disjoint_left.1 (hdisj x h) (hmem x) (hmem x)
  have hP : P (insert x F) := by
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hx
      · exact hF.1 u hu
    · rw [Finset.coe_insert]
      exact hF.2.insert fun u hu _ => hdisj u hu
  have := le_csSup hbdd ⟨insert x F, hP, rfl⟩
  rw [Finset.card_insert_of_notMem hxF] at this
  omega

lemma capSize_mono (k : ℕ) {η φ : ℝ} (h0 : 0 ≤ η) (h : η ≤ φ) (hπ : φ ≤ π) :
    capSize (k + 2) η ≤ capSize (k + 2) φ := by
  have hu : ‖(EuclideanSpace.single 0 1 : Euc (k + 2))‖ = 1 := by simp
  rw [← sphMeasure_cap hu h0 (h.trans hπ), ← sphMeasure_cap hu (h0.trans h) hπ]
  exact measureReal_mono fun x hx => le_trans hx h

/-- Lemma 9. For `0 < η`, `2 η ≤ π / 6` and `φ = π / 6 - η` the sphere in `ℝ ^ d`, `d ≥ 2`, is
covered by at most `1 + (1 + ln (Ω(φ) / Ω(η))) / Ω(φ)` closed caps of angular radius `π / 6`. -/
theorem exists_sphere_cover {d : ℕ} (hd : 2 ≤ d) {η φ : ℝ} (h0 : 0 < η) (h1 : 2 * η ≤ π / 6)
    (hφ : φ = π / 6 - η) :
    ∃ S : Finset (sphere (0 : Euc d) 1),
      (∀ x : sphere (0 : Euc d) 1, ∃ u ∈ S,
        InnerProductGeometry.angle (x : Euc d) u ≤ π / 6) ∧
      (S.card : ℝ) ≤ 1 + 1 / capSize d φ * (1 + Real.log (capSize d φ / capSize d η)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := by linarith
  have hφπ : φ ≤ π := by linarith
  have p1 : 0 < capSize (k + 2) η :=
    div_pos (integral_sin_pos _ h0 (by linarith)) (integral_sin_pos _ Real.pi_pos le_rfl)
  have p2 : 0 < capSize (k + 2) φ :=
    div_pos (integral_sin_pos _ hφ0 hφπ) (integral_sin_pos _ Real.pi_pos le_rfl)
  have hmono := capSize_mono k h0.le (show η ≤ φ by linarith) hφπ
  set a := capSize (k + 2) φ
  set b := capSize (k + 2) η
  have hlog : 0 ≤ Real.log (a / b) := Real.log_nonneg ((one_le_div p1).2 hmono)
  let N := ⌈1 / a * Real.log (a / b)⌉₊
  obtain ⟨S, hSc, -, hS⟩ := exists_caps k hφ0.le hφπ N
  obtain ⟨F, hFc, hF⟩ := exists_packing k h0 (by linarith)
    {x | ∀ u ∈ S, x ∉ cap (u : Euc (k + 2)) φ}
  refine ⟨S ∪ F, fun x => ?_, ?_⟩
  · by_cases hx : cap (x : Euc (k + 2)) η ⊆ {x | ∀ u ∈ S, x ∉ cap (u : Euc (k + 2)) φ}
    · obtain ⟨u, hu, h2⟩ := hF x hx
      exact ⟨u, Finset.mem_union_right _ hu, h2.trans h1⟩
    · obtain ⟨y, hy, hy'⟩ := not_subset.1 hx
      simp only [mem_ofPred_eq, not_forall, not_not] at hy'
      obtain ⟨u, hu, hyu⟩ := hy'
      refine ⟨u, Finset.mem_union_left _ hu, ?_⟩
      have h2 := InnerProductGeometry.angle_le_angle_add_angle (x : Euc (k + 2)) y u
      have h3 : InnerProductGeometry.angle (y : Euc (k + 2)) x ≤ η := hy
      have h4 : InnerProductGeometry.angle (y : Euc (k + 2)) u ≤ φ := hyu
      rw [InnerProductGeometry.angle_comm] at h3
      linarith
  · have h2 : (1 - a) ^ N ≤ b / a := by
      calc (1 - a) ^ N ≤ Real.exp (-a) ^ N := by
            refine pow_le_pow_left₀ ?_ (Real.one_sub_le_exp_neg a) N
            linarith [show a ≤ 1 from capSize_le_one k hφ0.le hφπ]
        _ = Real.exp (-(a * N)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (a / b)) := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            have h3 : 1 / a * Real.log (a / b) ≤ N := Nat.le_ceil _
            calc Real.log (a / b) = a * (1 / a * Real.log (a / b)) := by field_simp
              _ ≤ a * N := mul_le_mul_of_nonneg_left h3 p2.le
        _ = b / a := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have h3 : (F.card : ℝ) ≤ 1 / a := by
      have h4 := hFc.trans (hS.trans h2)
      rw [show b / a = 1 / a * b by ring] at h4
      exact le_of_mul_le_mul_right h4 p1
    have h5 : (N : ℝ) ≤ 1 / a * Real.log (a / b) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h6 : ((S ∪ F).card : ℝ) ≤ S.card + F.card := by exact_mod_cast Finset.card_union_le _ _
    have h7 : (S.card : ℝ) ≤ N := by exact_mod_cast hSc
    linarith

/-! ### Lemma 10 -/

lemma wallis_mul (n : ℕ) :
    (∫ t in 0..π, Real.sin t ^ n) * ∫ t in 0..π, Real.sin t ^ (n + 1) = 2 * π / (n + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have h := integral_sin_pow (a := 0) (b := π) n
    simp only [Real.sin_zero, Real.sin_pi, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, sub_self, zero_div, zero_add] at h
    rw [show n + 1 + 1 = n + 2 from rfl, h]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    calc (∫ t in 0..π, Real.sin t ^ (n + 1)) * ((n + 1) / (n + 2) * ∫ t in 0..π, Real.sin t ^ n)
        = (n + 1) / (n + 2) * ((∫ t in 0..π, Real.sin t ^ n) *
            ∫ t in 0..π, Real.sin t ^ (n + 1)) := by ring
      _ = _ := by
          rw [ih]
          push_cast
          field_simp
          ring

lemma wallis_le {k : ℕ} (hk : 1 ≤ k) : ∫ t in 0..π, Real.sin t ^ k ≤ √(2 * π / k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := wallis_mul n
  have h2 := integral_sin_pow_succ_le n
  have h3 := integral_sin_pow_pos (n + 1)
  push_cast
  rw [← h1, sq]
  exact mul_le_mul_of_nonneg_right h2 h3.le

/-- Lemma 10, first inequality. -/
theorem le_capSize {d : ℕ} (hd : 3 ≤ d) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    Real.sin φ ^ (d - 1) / √(2 * π * (d + 1)) ≤ capSize d φ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have h2 : Real.sin φ ^ (k + 1) / (k + 1) ≤ ∫ t in 0..φ, Real.sin t ^ k := by
    have h3 : ∫ t in 0..φ, Real.sin t ^ k * Real.cos t = Real.sin φ ^ (k + 1) / (k + 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => Real.sin t ^ (k + 1) / (k + 1))]
      · simp
      · intro t _
        have := ((Real.hasDerivAt_sin t).pow (k + 1)).div_const ((k : ℝ) + 1)
        convert this using 1
        push_cast
        have : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      · exact (by fun_prop : Continuous fun t => Real.sin t ^ k * Real.cos t).intervalIntegrable _ _
    rw [← h3]
    refine intervalIntegral.integral_mono_on h0
      ((by fun_prop : Continuous fun t => Real.sin t ^ k * Real.cos t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => Real.sin t ^ k).intervalIntegrable _ _) fun t ht => ?_
    exact mul_le_of_le_one_right
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])) _)
      (Real.cos_le_one t)
  have h4 := wallis_le hk
  have h5 := integral_sin_pow_pos k
  rw [capSize, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) h2) h2 h5 h4)
  rw [div_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- Lemma 10, second inequality. -/
theorem capSize_div_le {d : ℕ} (hd : 2 ≤ d) {η φ : ℝ} (h0 : 0 < η) (h : η ≤ φ) (h1 : φ ≤ π / 2) :
    capSize d φ / capSize d η ≤ (φ / η) ^ (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hpi := Real.pi_pos
  have h2 := integral_sin_pos k h0 (show η ≤ π by linarith)
  have h3 := integral_sin_pow_pos k
  rw [capSize, capSize, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
    div_div_div_cancel_right₀ h3.ne', div_le_iff₀ h2]
  set c := φ / η
  have hc : 1 ≤ c := (one_le_div h0).2 h
  have hc0 : 0 < c := by linarith
  have hcη : c * η = φ := div_mul_cancel₀ _ h0.ne'
  have h4 : ∫ t in 0..η, Real.sin (c * t) ^ k = c⁻¹ * ∫ t in 0..φ, Real.sin t ^ k := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := η)
      (fun t => Real.sin t ^ k) hc0.ne'
    rwa [mul_zero, hcη, smul_eq_mul] at this
  have h5 : ∫ t in 0..η, Real.sin (c * t) ^ k ≤ ∫ t in 0..η, c ^ k * Real.sin t ^ k := by
    refine intervalIntegral.integral_mono_on h0.le
      ((by fun_prop : Continuous fun t => Real.sin (c * t) ^ k).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => c ^ k * Real.sin t ^ k).intervalIntegrable _ _)
      fun t ht => ?_
    have h6 : c * t ≤ φ := hcη ▸ mul_le_mul_of_nonneg_left ht.2 hc0.le
    have h7 : 0 ≤ c * t := mul_nonneg hc0.le ht.1
    rw [← mul_pow]
    refine pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi h7 (by linarith)) ?_ k
    have h8 := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, hpi.le⟩)
      (show c * t ∈ Icc 0 π from ⟨h7, by linarith⟩)
      (show 0 ≤ 1 - c⁻¹ from sub_nonneg.2 (inv_le_one_of_one_le₀ hc)) (inv_nonneg.2 hc0.le)
      (by ring)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h8
    rwa [inv_mul_cancel_left₀ hc0.ne', inv_mul_le_iff₀ hc0] at h8
  rw [intervalIntegral.integral_const_mul, h4, inv_mul_le_iff₀ hc0] at h5
  exact h5.trans_eq (by ring)

end CoveringIndexConvexBodies
