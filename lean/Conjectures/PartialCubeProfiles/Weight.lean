import Conjectures.PartialCubeProfiles.Tilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The tilted weights along a path -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

lemma chain_step (w g : Site d → ℝ) (N : ℕ) :
    ∫ ω, (∏ j ∈ Finset.range (N + 1), w (pos ω j)) * g (pos ω (N + 1)) ∂(W d) =
      ∫ ω, (∏ j ∈ Finset.range N, w (pos ω j)) * (w (pos ω N) * avg fun e => g (pos ω N + vec e)) ∂(W d) := by
  have h1 : Dep (d := d) (N + 1) fun ω => ∏ j ∈ Finset.range (N + 1), w (pos ω j) :=
    Dep.prod (f := fun j ω => w (pos ω j)) fun j hj => (dep_pos (Finset.mem_range.1 hj).le).comp w
  have h : Dep (d := d) (N + 1) fun ω => (∏ j ∈ Finset.range (N + 1), w (pos ω j)) * g (pos ω (N + 1)) :=
    h1.comp2 ((dep_pos le_rfl).comp g) (· * ·)
  rw [integral_splice h.integrable N]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  have h2 : ∀ ω', (∏ j ∈ Finset.range (N + 1), w (pos (splice N ω ω') j)) * g (pos (splice N ω ω') (N + 1)) =
      (∏ j ∈ Finset.range (N + 1), w (pos ω j)) * g (pos ω N + vec (ω' 0)) := fun ω' => by
    rw [pos_splice_add N 1]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [pos_splice_le (by have := Finset.mem_range.1 hj; omega)]
    · simp [pos]
  simp only [h2]
  rw [integral_const_mul, integral_first fun e => g (pos ω N + vec e), Finset.prod_range_succ, mul_assoc]

/-- Exact weights have constant mean. -/
lemma chain_eq {w g : Site d → ℝ} (h : ∀ y, w y * avg (fun e => g (y + vec e)) = g y) (N : ℕ) :
    ∫ ω, (∏ j ∈ Finset.range N, w (pos ω j)) * g (pos ω N) ∂(W d) = g 0 := by
  induction N with
  | zero => simp [pos]
  | succ N ih => rw [chain_step]; simpa only [h] using ih

/-- Subharmonic weights have nonincreasing mean. -/
lemma chain_le {w g : Site d → ℝ} (hw : ∀ y, 0 ≤ w y) (h : ∀ y, w y * avg (fun e => g (y + vec e)) ≤ g y) (N : ℕ) :
    ∫ ω, (∏ j ∈ Finset.range N, w (pos ω j)) * g (pos ω N) ∂(W d) ≤ g 0 := by
  induction N with
  | zero => simp [pos]
  | succ N ih =>
    rw [chain_step]
    have hd : ∀ f : Site d → ℝ, Dep (d := d) N fun ω => (∏ j ∈ Finset.range N, w (pos ω j)) * f (pos ω N) := fun f =>
      (Dep.prod (f := fun j ω => w (pos ω j)) fun j hj => (dep_pos (Finset.mem_range.1 hj).le).comp w).comp2
        ((dep_pos le_rfl).comp f) (· * ·)
    refine (integral_mono (hd fun y => w y * avg fun e => g (y + vec e)).integrable (hd g).integrable fun ω => ?_).trans ih
    exact mul_le_mul_of_nonneg_left (h _) (Finset.prod_nonneg fun _ _ => hw _)

lemma exp_cmp {u : ℝ} (h : |u| ≤ 1 / 2) : 1 ≤ (1 - u) * Real.exp (u + 2 * u ^ 2) := by
  have h1 := abs_le.1 h
  have h2 : 0 < 1 - u := by linarith
  have h3 : u / (1 - u) ≤ u + 2 * u ^ 2 := by
    rw [div_le_iff₀ h2]; nlinarith [_root_.sq_nonneg u]
  have h4 := Real.add_one_le_exp (u / (1 - u))
  have h5 : u / (1 - u) + 1 = (1 - u)⁻¹ := by field_simp; ring
  rw [h5] at h4
  calc 1 = (1 - u) * (1 - u)⁻¹ := (mul_inv_cancel₀ h2.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans (Real.exp_le_exp.2 h3)) h2.le

namespace TD

variable (T : TD d)

/-- The weight is controlled by the potential. -/
lemma weight : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ x : Site d,
    T.F k x ≤ T.A k x * Real.exp (T.κ ((k : ℝ)⁻¹ • emb x) / (2 * d * k ^ 2) + C / k ^ 3) := by
  have hd := d_pos (d := d)
  obtain ⟨C₁, hC1, hav⟩ := avg_taylor T.smooth T.cpt
  obtain ⟨M, hM0, hM⟩ := T.κ_bdd
  set L'' := (T.L' + T.L) / 2 with hL''
  have l1 : T.L' < L'' := by rw [hL'']; linarith [T.hLL]
  have l2 : L'' < T.L := by rw [hL'']; linarith [T.hLL]
  have l0 : 0 < L'' := T.hL'.trans l1
  have hK : IsCompact {x : Eu d | ∀ i, |x i| ≤ L''} := by
    refine (isCompact_closedBall (0 : Eu d) (d * L'')).of_isClosed_subset ?_ fun x hx => by
      simpa using norm_le_of_coord l0.le hx
    rw [ofPred_forall]; exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn ⟨0, fun i => by simpa using l0.le⟩ T.f_smooth.continuous.continuousOn
  have hc0 := T.f_pos (x := x₀) fun i => (hx₀ i).trans_lt l2
  set c₀ := T.f x₀
  set C₂ := C₁ / c₀
  have hC2 : 0 ≤ C₂ := by positivity
  set M' := M / (2 * d) + C₂
  have hM' : 0 ≤ M' := by positivity
  refine ⟨C₂ + 2 * M' ^ 2, by positivity, ?_⟩
  have hη0 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hη1 : Tendsto (fun k : ℕ => M' * (k : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by simpa using (hη0.pow 2).const_mul M'
  filter_upwards [hη1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop 0] with k h1 hk x
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hx : (k : ℝ)⁻¹ • emb x ∈ bxD d T.L
  swap
  · rw [F, ite_eq_right hx]; exact mul_nonneg (avg_nonneg fun e => T.F_nonneg _ _) (Real.exp_pos _).le
  set y := (k : ℝ)⁻¹ • emb x with hy
  set η := (k : ℝ)⁻¹ with hη
  have hηp : 0 < η := by positivity
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hfy := T.f_pos hx
  have hF : T.F k x = T.f y := by rw [F, ite_eq_left hx]
  have hA : T.A k x = avg (fun e => T.g (y + (η * sgn e) • ev e.1)) + T.ε * (Real.cos (T.a * η) * psi T.a y) := by
    rw [A]; simp only [T.F_nbr hk hx]
    rw [← psi_avg, ← avg_mul_left, ← avg_add]; rfl
  have hcos := Real.one_sub_sq_div_two_le_cos (x := T.a * η)
  have hψ := mul_pos T.hε (T.psi_pos hx)
  have hcos2 : T.ε * psi T.a y * (1 - (T.a * η) ^ 2 / 2) ≤ T.ε * (Real.cos (T.a * η) * psi T.a y) := by
    calc _ ≤ T.ε * psi T.a y * Real.cos (T.a * η) := mul_le_mul_of_nonneg_left hcos hψ.le
      _ = _ := by ring
  have hg : T.g y + η ^ 2 * lap T.g y / (2 * d) - T.f y * (C₂ * η ^ 3) ≤ avg fun e => T.g (y + (η * sgn e) • ev e.1) := by
    by_cases hyy : ∀ i, |y i| ≤ L''
    · have e1 := (abs_le.1 (hav η hηp y)).1
      have e2 : C₁ * η ^ 3 ≤ T.f y * (C₂ * η ^ 3) := by
        have : C₁ ≤ T.f y * C₂ := by
          have := hmin hyy
          calc C₁ = c₀ * C₂ := by simp only [C₂]; field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right this hC2
        calc _ ≤ T.f y * C₂ * η ^ 3 := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring
      linarith
    · have hn : y ∉ tsupport T.g := fun h => hyy fun i => ((T.supp h i).trans l1).le
      have h2 : ∀ i, pd i (pd i T.g) y = 0 := fun i =>
        image_eq_zero_of_notMem_tsupport fun h' => hn (tsupport_pd T.g i (tsupport_pd _ i h'))
      have h3 : lap T.g y = 0 := by simp [lap, h2]
      rw [h3, image_eq_zero_of_notMem_tsupport hn]
      have h4 := avg_nonneg (d := d) (g := fun e => T.g (y + (η * sgn e) • ev e.1)) fun e => T.nonneg _
      have h5 : 0 ≤ T.f y * (C₂ * η ^ 3) := by positivity
      simp only [mul_zero, zero_div, add_zero, zero_sub]; linarith
  set t := T.κ y * η ^ 2 / (2 * d) with ht
  have hft : T.f y * t = -(η ^ 2 * lap T.g y / (2 * d)) + T.ε * psi T.a y * ((T.a * η) ^ 2 / 2) := by
    have e1 : T.f y * t = T.κ y * T.f y * η ^ 2 / (2 * d) := by rw [ht]; ring
    rw [e1, T.κ_eq hx, T.f_lap]; field_simp; ring
  set u := t + C₂ * η ^ 3 with hu
  have hAu : T.f y * (1 - u) ≤ T.A k x := by
    have e1 : T.f y = T.g y + T.ε * psi T.a y := rfl
    have e2 : T.f y * (1 - u) = T.f y - T.f y * t - T.f y * (C₂ * η ^ 3) := by rw [hu]; ring
    rw [e2, hft, hA]; nlinarith
  have hη32 : η ^ 3 ≤ η ^ 2 := pow_le_pow_of_le_one hηp.le hη1 (by norm_num)
  have hum : |u| ≤ M' * η ^ 2 := by
    have e1 : |t| ≤ M / (2 * d) * η ^ 2 := by
      rw [ht, abs_div, abs_mul, abs_of_pos (pow_pos hηp 2), abs_of_pos (show (0 : ℝ) < 2 * d by positivity), div_mul_eq_mul_div]
      gcongr; exact hM y
    have e2 : |C₂ * η ^ 3| ≤ C₂ * η ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hη32 hC2
    calc |u| ≤ |t| + |C₂ * η ^ 3| := abs_add_le _ _
      _ ≤ _ := by simp only [M']; linarith
  have h5 := exp_cmp (hum.trans h1)
  have hu2 : 2 * u ^ 2 ≤ 2 * M' ^ 2 * η ^ 3 := by
    have e1 : u ^ 2 ≤ (M' * η ^ 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hum 2
    have e2 : η ^ 4 ≤ η ^ 3 := pow_le_pow_of_le_one hηp.le hη1 (by norm_num)
    calc _ ≤ 2 * (M' * η ^ 2) ^ 2 := by linarith
      _ = 2 * M' ^ 2 * η ^ 4 := by ring
      _ ≤ _ := by gcongr
  have e3 : T.κ y / (2 * d * k ^ 2) + (C₂ + 2 * M' ^ 2) / k ^ 3 = t + C₂ * η ^ 3 + 2 * M' ^ 2 * η ^ 3 := by
    rw [ht, hη]; field_simp; ring
  rw [hF, e3]
  calc T.f y ≤ T.f y * ((1 - u) * Real.exp (u + 2 * u ^ 2)) := le_mul_of_one_le_right hfy.le h5
    _ = T.f y * (1 - u) * Real.exp (u + 2 * u ^ 2) := by ring
    _ ≤ T.A k x * Real.exp (u + 2 * u ^ 2) := mul_le_mul_of_nonneg_right hAu (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rw [hu]; rw [hu] at hu2; linarith))
        (avg_nonneg fun e => T.F_nonneg _ _)

end TD

end PartialCubeProfiles
