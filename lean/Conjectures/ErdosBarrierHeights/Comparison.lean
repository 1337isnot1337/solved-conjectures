module

public import Conjectures.ErdosBarrierHeights.PrimePowers
public import Conjectures.ErdosBarrierHeights.Defs
public import Conjectures.ErdosBarrierHeights.ModelJoint
public import Conjectures.PomeranceSarkozySourceFluctuations
public import Conjectures.PomeranceSarkozyGrowingModelGaussian

/-!
# Comparison of the arithmetic heights with the Poisson model

The Poisson comparison, the omitted-prime bound and the crossing count come from the
Pomerance–Sárközy formalization. This file adds the events for `Ω` and the distant shifts.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory ProbabilityTheory PomeranceSarkozy
open scoped Topology NNReal ENNReal ArithmeticFunction.Omega ArithmeticFunction.omega

theorem unique_max_of_box {D c k h n : ℕ} {y : ↥(Finset.Icc 1 D) → ℕ} {f : ℕ → ℝ}
    (hy : y ∈ box (Finset.Icc 1 D) c k h) (hk : 1 ≤ k) (hD : D < n)
    (hlo : ∀ i : ↥(Finset.Icc 1 D), (y i : ℝ) ≤ f (n - i))
    (hhi : ∀ i : ↥(Finset.Icc 1 D), f (n - i) ≤ y i + c)
    (hoff : ∀ j : ℕ, D < j → j < n → f (n - j) ≤ j) :
    IsUniqueMaximizer f n h ∧ (k : ℝ) ≤ f (n - h) - h ∧ f (n - h) - h ≤ k + c := by
  obtain ⟨⟨hh, he⟩, ho⟩ := hy
  have h1 := Finset.mem_Icc.1 hh
  have l1 := hlo ⟨h, hh⟩
  have l2 := hhi ⟨h, hh⟩
  rw [he] at l1 l2
  push_cast at l1 l2
  refine ⟨⟨h1.1, by omega, fun j j1 j2 j3 => ?_⟩, by linarith, by linarith⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hj : j ≤ D
  · have hjm : j ∈ Finset.Icc 1 D := Finset.mem_Icc.2 ⟨j1, hj⟩
    have h2 := ho ⟨j, hjm⟩ j3
    have h3 := hhi ⟨j, hjm⟩
    have h4 : (y ⟨j, hjm⟩ : ℝ) + c < k + j := by exact_mod_cast h2
    simp only at h3
    linarith
  · have := hoff j (by omega) j2
    linarith

theorem omega_eq_distinct (m : ℕ) : ω m = distinctPrimeCount m := by
  rw [ArithmeticFunction.cardDistinctFactors_apply]; rfl

open Classical in
/-- A union bound over shifts for the window sample. -/
theorem window_shift_le {X : ℕ} (hX : (X : ℝ) / 2 ≤ psLength X) (hX0 : 0 < X) (S : Finset ℕ)
    (Q : ℕ → ℕ → Prop) (B : ℕ → ℝ)
    (hB : ∀ h ∈ S, (((Finset.Icc 1 X).filter (Q h)).card : ℝ) ≤ X * B h) :
    (sourceWindowSample X : Measure ℕ).real {n | ∃ h ∈ S, h < n ∧ Q h (n - h)} ≤
      2 * ∑ h ∈ S, B h := by
  have hX0' : (0 : ℝ) < X := by exact_mod_cast hX0
  have hl : (0 : ℝ) < psLength X := by linarith
  rw [sourceWindowSample_real]
  change _ / (psLength X : ℝ) ≤ _
  rw [div_le_iff₀ hl]
  have h1 : ((Finset.Icc ⌈√(X : ℝ)⌉₊ X).filter fun n => n ∈ {n | ∃ h ∈ S, h < n ∧ Q h (n - h)}) ⊆
      S.biUnion fun h => (Finset.Icc ⌈√(X : ℝ)⌉₊ X).filter fun n => h < n ∧ Q h (n - h) := by
    intro n hn
    simp only [Finset.mem_filter, mem_ofPred_eq, Finset.mem_biUnion] at hn ⊢
    obtain ⟨h0, h, hS, h2⟩ := hn
    exact ⟨h, hS, h0, h2⟩
  have h2 : (((Finset.Icc ⌈√(X : ℝ)⌉₊ X).filter
      fun n => n ∈ {n | ∃ h ∈ S, h < n ∧ Q h (n - h)}).card : ℝ) ≤
      ∑ h ∈ S, (((Finset.Icc 1 X).filter (Q h)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun h _ => shift_card_le _ X h (Q h)))
  have h3 := h2.trans (Finset.sum_le_sum hB)
  rw [← Finset.mul_sum] at h3
  have h4 : 0 ≤ ∑ h ∈ S, B h := by
    refine Finset.sum_nonneg fun h hh => ?_
    have := (Nat.cast_nonneg _).trans (hB h hh)
    exact nonneg_of_mul_nonneg_right this hX0'
  refine le_trans (by convert h3) ?_
  linarith [mul_le_mul_of_nonneg_left hX h4]

/-- With probability tending to one, `Ω - ω` is at most the band width at all near shifts. -/
theorem excess_event_tendsto :
    Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real
      {n | ∃ h ∈ psOffsets X, h < n ∧ ω (n - h) + psBandWidth X < Ω (n - h)}) atTop (𝓝 0) := by
  set θ : ℝ := (2 : ℝ) ^ (-(1 / 8) : ℝ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hlog : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hlim : Tendsto (fun X => 20 * Real.exp (14 * powerTail) *
      Real.exp (Real.log (psL X) * (1 + Real.log θ * Real.log (psL X)))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_log_atTop.comp psL_tendsto
    have h2 : Tendsto (fun X => 1 + Real.log θ * Real.log (psL X)) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (h1.const_mul_atTop_of_neg hlog)
    simpa using (Real.tendsto_exp_atBot.comp (h1.atTop_mul_atBot₀ h2)).const_mul
      (20 * Real.exp (14 * powerTail))
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [psLength_half_le, eventually_gt_atTop 0, psL_tendsto.eventually_gt_atTop 0]
    with X hX hX0 hL
  refine (window_shift_le hX hX0 (psOffsets X) (fun _ m => ω m + psBandWidth X < Ω m)
    (fun _ => θ ^ psBandWidth X * Real.exp (14 * powerTail)) (fun h _ => by
      have h0 := excess_card_le X (psBandWidth X)
        (P := fun m => ω m + psBandWidth X < Ω m) fun _ h => h
      rw [mul_assoc] at h0
      convert h0)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : ((psOffsets X).card : ℝ) ≤ 10 * psL X := by
    simp only [psOffsets, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have h2 : θ ^ psBandWidth X ≤ Real.exp (Real.log θ * Real.log (psL X) ^ 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ0]
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonpos_left (Nat.le_ceil _) hlog.le
  calc 2 * (((psOffsets X).card : ℝ) * (θ ^ psBandWidth X * Real.exp (14 * powerTail)))
      ≤ 2 * ((10 * psL X) * (Real.exp (Real.log θ * Real.log (psL X) ^ 2) *
          Real.exp (14 * powerTail))) := by gcongr
    _ = 20 * Real.exp (14 * powerTail) * (Real.exp (Real.log (psL X)) *
          Real.exp (Real.log θ * Real.log (psL X) ^ 2)) := by rw [Real.exp_log hL]; ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem primesLE_sum_le : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
    ∑ p ∈ Nat.primesLE X, (p : ℝ)⁻¹ ≤ psL X + C := by
  obtain ⟨B, hB⟩ := primeReciprocalSum_logLog_bounded
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with X hX
  have h1 := (abs_le.1 (hB X (by exact_mod_cast hX))).2
  have h2 : ∑ p ∈ Nat.primesLE X, (p : ℝ)⁻¹ = primeReciprocalSum X := by
    unfold primeReciprocalSum
    rw [Nat.floor_natCast]
    refine Finset.sum_congr ?_ fun p _ => (one_div _).symm
    ext p
    simp [Nat.mem_primesLE]
  rw [h2]
  unfold psL
  linarith

/-- With probability tending to one, `Ω(n - h) ≤ h` at all distant shifts. -/
theorem distant_event_tendsto :
    Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real
      {n | ∃ h ∈ Finset.Ioc (psH X) X, h < n ∧ h < Ω (n - h)}) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := primesLE_sum_le
  set K := Real.exp (14 * powerTail) with hK
  have hlim : Tendsto (fun X => 6 * K * Real.exp (3 / 2 * C) * Real.exp (-(11 / 6) * psL X)) atTop
      (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (psL_tendsto.const_mul_atTop_of_neg (show (-(11 / 6) : ℝ) < 0 by norm_num))).const_mul
      (6 * K * Real.exp (3 / 2 * C))
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [psLength_half_le, eventually_gt_atTop 0, hC] with X hX hX0 hCX
  set M := K * Real.exp (3 / 2 * ∑ p ∈ Nat.primesLE X, (p : ℝ)⁻¹) with hM
  refine (window_shift_le hX hX0 (Finset.Ioc (psH X) X) (fun h m => h < Ω m)
    (fun h => (2 / 3) ^ h * M) (fun h _ => by
      have h0 := cardFactors_card_le X h (P := fun m => h < Ω m) fun _ h => h
      rw [mul_assoc] at h0
      convert h0)).trans ?_
  rw [← Finset.sum_mul]
  have h1 : ∑ h ∈ Finset.Ioc (psH X) X, (2 / 3 : ℝ) ^ h ≤ 3 * (2 / 3) ^ (psH X + 1) := by
    have hs : Summable fun n : ℕ => (2 / 3 : ℝ) ^ (psH X + 1) * (2 / 3) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h2 := hs.sum_le_tsum ((Finset.Ioc (psH X) X).image fun h => h - (psH X + 1))
      fun n _ => by positivity
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), Finset.sum_image] at h2
    · refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq (by norm_num; ring)))
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_Ioc] at hh
      rw [← pow_add]; congr 1; omega
    · intro h hh j hj hhj
      simp only [Finset.coe_Ioc, mem_Ioc] at hh hj hhj
      omega
  have h3 : (2 / 3 : ℝ) ^ (psH X + 1) ≤ Real.exp (-(10 / 3) * psL X) := by
    have h4 : (10 * psL X : ℝ) ≤ (psH X + 1 : ℕ) := by
      push_cast; exact (Nat.lt_floor_add_one _).le
    have h5 : Real.log (2 / 3) ≤ -(1 / 3) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
      linarith
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.2
    have h6 : (0 : ℝ) ≤ (psH X + 1 : ℕ) := by positivity
    nlinarith
  have h7 : M ≤ K * Real.exp (3 / 2 * (psL X + C)) := by rw [hM]; gcongr
  have hM0 : 0 ≤ M := by positivity
  calc 2 * ((∑ h ∈ Finset.Ioc (psH X) X, (2 / 3 : ℝ) ^ h) * M)
      ≤ 2 * ((3 * Real.exp (-(10 / 3) * psL X)) * (K * Real.exp (3 / 2 * (psL X + C)))) := by
        have := h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
        gcongr
    _ = 6 * K * (Real.exp (-(10 / 3) * psL X) * Real.exp (3 / 2 * (psL X + C))) := by ring
    _ = 6 * K * (Real.exp (3 / 2 * C) * Real.exp (-(11 / 6) * psL X)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = _ := by ring

end ErdosBarrierHeights
