import Conjectures.PythagoreanAverages.PretProgression

/-!
# Pythagorean averages: means of phases along arithmetic progressions

A phase that is not pretentious has mean zero along every arithmetic progression.  A pretentious
phase is nearly constant in mean square on suitable windows of the progressions `K! n + 1`.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology
open scoped ComplexConjugate

/-- **Daboussi–Delange criterion**, from the theorem on correlations: a phase that is not
pretentious has mean zero along every arithmetic progression. -/
theorem mean_progression (hFKM : FKMTheorem) {ξ : Phase} (hξ : ξ ∉ pretSet) {a : ℕ} (ha : 0 < a)
    (b : ℕ) : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, phaseFun ξ (a * n + b))
      atTop (𝓝 0) := by
  have h := hFKM 0 (fun _ => phaseHom ξ) (phaseHom 1) (fun _ => norm_phaseHom_le ξ)
    (norm_phaseHom_le 1) ((pretentious_phaseHom ξ).not.mpr hξ) (fun _ => (1, 0)) (by simp)
    (fun j hj => absurd (Fin.fin_one_eq_zero j) hj) 1 0 1 (by
      rintro ⟨r, hr⟩
      have := mul_self_nonneg r
      norm_num at hr; omega) a b b ha {x | 0 ≤ x.1 ∧ 0 ≤ x.2}
    (convex_Ici (0 : ℝ × ℝ))
    (fun x hx => hx) (fun x hx k _ => ⟨mul_nonneg (Nat.cast_nonneg _) hx.1,
      mul_nonneg (Nat.cast_nonneg _) hx.2⟩)
  refine h.congr fun N => ?_
  have h1 : ∀ x ∈ box N, Set.indicator {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2} (fun _ => (1 : ℂ))
      (((a * x.1 + b : ℕ) : ℝ), ((a * x.2 + b : ℕ) : ℝ)) *
      (∏ j : Fin 1, evenExt (phaseHom ξ) (1 * (a * x.1 + b : ℕ) + 0 * (a * x.2 + b : ℕ))) *
      evenExt (phaseHom 1) (1 * ((a * x.1 + b : ℕ) : ℤ) ^ 2 +
        0 * ((a * x.1 + b : ℕ) : ℤ) * ((a * x.2 + b : ℕ) : ℤ) +
        1 * ((a * x.2 + b : ℕ) : ℤ) ^ 2) = phaseFun ξ (a * x.1 + b) := by
    intro x hx
    have hx' := mem_box.mp hx
    have hpos : 0 < a * x.1 + b := Nat.add_pos_left (Nat.mul_pos ha hx'.1.1) _
    have hmem : (((a * x.1 + b : ℕ) : ℝ), ((a * x.2 + b : ℕ) : ℝ)) ∈
        {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2} := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
    rw [Set.indicator_of_mem hmem, one_mul]
    have h2 : evenExt (phaseHom 1) (1 * ((a * x.1 + b : ℕ) : ℤ) ^ 2 +
        0 * ((a * x.1 + b : ℕ) : ℤ) * ((a * x.2 + b : ℕ) : ℤ) +
        1 * ((a * x.2 + b : ℕ) : ℤ) ^ 2) = 1 := by
      unfold evenExt
      have h3 : (0 : ℤ) < ((a * x.1 + b : ℕ) : ℤ) := by exact_mod_cast hpos
      rw [phaseHom_pos _ (Int.natAbs_pos.mpr (by nlinarith [sq_nonneg ((a * x.2 + b : ℕ) : ℤ)]))]
      rfl
    rw [h2, mul_one, Fin.prod_univ_one]
    unfold evenExt
    rw [one_mul, zero_mul, add_zero, Int.natAbs_natCast, phaseHom_pos _ hpos]; rfl
  rw [sum_congr rfl h1, box, sum_product]
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [← mul_sum]
  rcases eq_or_ne (N : ℂ) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- Sums over a window are differences of initial sums. -/
theorem sum_window {E : Type*} [AddCommGroup E] (φ : ℕ → E) (k j : ℕ) :
    ∑ n ∈ window k j, φ n = ∑ n ∈ Icc 1 ((k + 1) * j), φ n - ∑ n ∈ Icc 1 (k * j), φ n := by
  have h1 : Icc 1 ((k + 1) * j) = Icc 1 (k * j) ∪ window k j := by
    ext n; simp only [window, mem_Icc, mem_union, mem_Ioc, add_mul, one_mul]; omega
  rw [h1, sum_union (disjoint_left.mpr fun n hn hn' => by
    have := (mem_Icc.mp hn).2; have := (mem_Ioc.mp hn').1; omega), add_sub_cancel_left]

/-- Cesàro decay implies decay on windows. -/
theorem tendsto_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℕ → E}
    (h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ Icc 1 N, φ n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun j : ℕ => (j : ℝ)⁻¹ • ∑ n ∈ window k j, φ n) atTop (𝓝 0) := by
  have key : ∀ l : ℕ, Tendsto (fun j : ℕ => (j : ℝ)⁻¹ • ∑ n ∈ Icc 1 (l * j), φ n) atTop (𝓝 0) := by
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    have h1 := (h.comp (tendsto_id.const_mul_atTop' hl)).const_smul (l : ℝ)
    rw [smul_zero] at h1
    refine h1.congr fun j => ?_
    have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
    simp only [Function.comp, id]
    rw [smul_smul]; push_cast; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hl', one_mul]
  have h2 := (key (k + 1)).sub (key k)
  rw [sub_zero] at h2
  refine h2.congr fun j => ?_
  rw [sum_window, smul_sub]

theorem cpow_eq_exp {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * Complex.I) = Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.natCast_log]
  congr 1; push_cast; ring

theorem cpow_window_le (t : ℝ) {Q k j n : ℕ} (hQ : 0 < Q) (hk : 0 < k) (hn : n ∈ window k j) :
    ‖((Q * n + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) -
      ((Q * (k * j) : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ 2 * |t| / k := by
  have hn' := mem_Ioc.mp hn
  have hj : 0 < j := by omega
  have ha : 0 < Q * (k * j) := by positivity
  rw [cpow_eq_exp (Nat.succ_pos _), cpow_eq_exp ha]
  refine (norm_exp_sub_exp_le _ _).trans ?_
  rw [← mul_sub, abs_mul, mul_comm 2, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
  have ha' : (0 : ℝ) < (Q * (k * j) : ℕ) := by exact_mod_cast ha
  have hle : Q * (k * j) ≤ Q * n + 1 := by
    have : Q * (k * j) ≤ Q * n := Nat.mul_le_mul_left _ hn'.1.le
    omega
  have hb' : (0 : ℝ) < (Q * n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha' (by exact_mod_cast hle))),
    ← Real.log_div hb'.ne' ha'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hb' ha')).trans ?_
  rw [div_sub_one ha'.ne', div_le_div_iff₀ ha' (by exact_mod_cast hk)]
  have h1 : (n : ℝ) ≤ k * j + j := by exact_mod_cast hn'.2
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  have h2 : (Q : ℝ) * n ≤ Q * (k * j + j) := by gcongr
  have h3 : (1 : ℝ) ≤ Q * j := by nlinarith
  have h4 : (Q : ℝ) * n + 1 - Q * (k * j) ≤ 2 * (Q * j) := by linarith
  calc _ ≤ 2 * ((Q : ℝ) * j) * k := by gcongr
    _ = _ := by ring

/-- A pretentious phase is nearly constant in mean square on windows of `K! n + 1`. -/
theorem pret_window {ξ : Phase} (hξ : ξ ∈ pretSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ᶠ j in atTop, ∃ z : ℂ, ‖z‖ = 1 ∧
      ∑ n ∈ window K j, ‖phaseFun ξ (K.factorial * n + 1) - z‖ ^ 2 ≤ ε * j := by
  obtain ⟨k₀, hk₀, χ, t, hs⟩ := hξ
  have hk₀' : 0 < k₀ := Nat.pos_of_ne_zero hk₀.out
  obtain ⟨M₀, hM₀⟩ := eventually_window (abs_twistAng_le ξ χ t) (summable_twistAng hs)
    (show 0 < ε / 4 by positivity)
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (16 * |t| ^ 2 / ε)
  refine ⟨max (max 1 k₀) (max M₀ K₁), fun K hK => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hkK : k₀ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hMK : M₀ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hK₁K : K₁ ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  filter_upwards [hM₀ K hMK K.factorial (Nat.factorial_pos K) K, eventually_ge_atTop 1] with j
    ⟨z, hz, hb⟩ hj
  have hw : ‖((K.factorial * (K * j) : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 :=
    norm_natCast_cpow_I (by have := Nat.factorial_pos K; positivity) t
  refine ⟨((K.factorial * (K * j) : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) * z, by
    rw [norm_mul, hw, hz, one_mul], ?_⟩
  have hpt : ∀ n ∈ window K j, ‖phaseFun ξ (K.factorial * n + 1) -
      ((K.factorial * (K * j) : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) * z‖ ^ 2 ≤
      2 * ‖Complex.exp (((∑ p ∈ primesIn K (topVal K.factorial K j),
        twistAng ξ χ t p * expo K.factorial p n : ℝ) : ℂ) * Complex.I) - z‖ ^ 2 + ε / 2 := by
    intro n hn
    have h1 := norm_sub_sq_le (phaseFun ξ (K.factorial * n + 1))
      (((K.factorial * n + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) * z)
      (((K.factorial * (K * j) : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) * z)
    have h2 := cpow_window_le t (Nat.factorial_pos K) hK1 hn
    rw [← sub_mul, norm_mul, hz, mul_one] at h1
    rw [phaseFun_progression ξ hk₀' χ t hkK dvd_rfl hn, ← mul_sub, norm_mul,
      norm_natCast_cpow_I (Nat.succ_pos _), one_mul] at h1
    rw [phaseFun_progression ξ hk₀' χ t hkK dvd_rfl hn]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have h4 : 2 * (2 * |t| / K) ^ 2 ≤ ε / 2 := by
      have h5 : 16 * |t| ^ 2 / ε ≤ K := hK₁.trans (by exact_mod_cast hK₁K)
      rw [div_le_iff₀ hε] at h5
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h6 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_window, nsmul_eq_mul]
  linarith

end PythagoreanAverages

end
