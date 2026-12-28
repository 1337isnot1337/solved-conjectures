import Conjectures.DurenTauberianCoefficients.Piece

/-!
# Theorem 1

The dyadic pieces are added, and the coefficient is recovered from the thin ring.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

theorem ser_koebe : Ser (fun n => (n : ℂ)) koebe := fun _ hz =>
  hasSum_coe_mul_geometric_of_norm_lt_one (mem_ball_zero_iff.1 hz)

theorem koebe_differentiableOn : DifferentiableOn ℂ koebe (ball 0 1) := fun _ hz =>
  (hasDerivAt_koebe hz).differentiableAt.differentiableWithinAt

theorem coef_koebe (n : ℕ) : coef koebe n = n := (congrFun ser_koebe.eq_coef n).symm

variable {f : ℂ → ℂ} {lam : ℂ} {δ : ℝ}

private theorem scale_le {x σ e : ℝ} (hx : 1 / 2 ≤ x) (h0 : σ ≤ 1 / 2) (hσ : 0 < σ)
    (he : e = 2 ∨ e = 3 / 2) : x ^ (σ - e) ≤ 2 * x⁻¹ := by
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (σ - e) = x ^ (σ - e + 1) * x⁻¹ := by
    rw [Real.rpow_add_one hx0.ne', mul_assoc, mul_inv_cancel₀ hx0.ne', mul_one]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hneg : σ - e + 1 ≤ 0 := by rcases he with rfl | rfl <;> linarith
  have hge : -1 ≤ σ - e + 1 := by rcases he with rfl | rfl <;> linarith
  calc x ^ (σ - e + 1) ≤ (1 / 2 : ℝ) ^ (σ - e + 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx hneg
    _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hge
    _ = 2 := by rw [Real.rpow_neg_one]; norm_num

/-- One dyadic piece, with the powers collected. -/
private theorem piece_bound (hf : IsS f) (hl : lam ≠ 0) (hδ : 0 < δ) (h : RadialRate f lam δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (s : ℝ), 4 ≤ n → 0 < s → s ≤ 1 → 1 / 2 ≤ n * s →
      ∫⁻ z in piece n s, ‖deriv f z - lam * deriv koebe z‖ₑ ≤
        ENNReal.ofReal (K * (n : ℝ) ^ (1 - min δ 1 / 2) * (n * s)⁻¹) := by
  obtain ⟨C, hC, hT⟩ := transform_package hf hl hδ h
  have hpi := Real.pi_pos
  set K₁ := 162 * C * (2 * Real.pi * 8) with hK₁
  set K₂ := 324 * (4 * Real.pi * Real.exp C * Real.sqrt C * Real.sqrt 8) with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨2 * K₁ + 2 * K₂, by positivity, fun n s hn hs0 hs1 hns => ?_⟩
  set σ := min δ 1 / 2 with hσ
  have hσ0 : 0 < σ := by have := lt_min hδ one_pos; positivity
  have hσ1 : σ ≤ 1 / 2 := by have := min_le_right δ 1; linarith
  have hd : min δ 1 = 2 * σ := by rw [hσ]; ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨g, Λ, hg, hg0, hE, hτ, hΛ, hrep⟩ := hT (1 - s) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hE hτ
  have hsd : s ^ min δ 1 ≤ 1 := Real.rpow_le_one hs0.le hs1 (le_min hδ.le zero_le_one)
  refine (lintegral_piece_le hs0 hs1 hn hg hg0 hE (C₀ := C) (by nlinarith) hΛ hτ hrep).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hx0 : 0 < (n : ℝ) * s := by positivity
  have p1 : (n : ℝ) ^ (1 - σ) * (n * s) ^ (σ - 2) = s ^ σ / (s * (n * s)) := by
    rw [Real.rpow_sub hx0, Real.mul_rpow hn0.le hs0.le, Real.rpow_sub hn0, Real.rpow_one,
      Real.rpow_ofNat]
    have : (n : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    field_simp
  have p2 : (n : ℝ) ^ (1 - σ) * (n * s) ^ (σ - 3 / 2) = s ^ σ / (s * Real.sqrt (n * s)) := by
    have q : (n * s) ^ (3 / 2 : ℝ) = (n * s) * Real.sqrt (n * s) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
    rw [Real.rpow_sub hx0, Real.mul_rpow hn0.le hs0.le, Real.rpow_sub hn0, Real.rpow_one, q]
    have : (n : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    have : Real.sqrt (n * s) ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
    field_simp
  have q1 : Real.sqrt (C * s ^ min δ 1) = Real.sqrt C * s ^ σ := by
    rw [Real.sqrt_mul hC.le, hd, two_mul, Real.rpow_add hs0,
      Real.sqrt_mul_self (Real.rpow_nonneg hs0.le _)]
  have q2 : Real.sqrt (8 / (n * s)) = Real.sqrt 8 / Real.sqrt (n * s) :=
    Real.sqrt_div (by norm_num) _
  have hnσ : 0 < (n : ℝ) ^ (1 - σ) := Real.rpow_pos_of_pos hn0 _
  calc _ = K₁ * ((n : ℝ) ^ (1 - σ) * (n * s) ^ (σ - 2)) +
        K₂ * ((n : ℝ) ^ (1 - σ) * (n * s) ^ (σ - 3 / 2)) := by
        rw [p1, p2, q1, q2, hK₁, hK₂]
        have : Real.sqrt (n * s) ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
        field_simp
    _ ≤ K₁ * ((n : ℝ) ^ (1 - σ) * (2 * (n * s)⁻¹)) + K₂ * ((n : ℝ) ^ (1 - σ) * (2 * (n * s)⁻¹)) := by
        gcongr
        · exact scale_le hns hσ1 hσ0 (Or.inl rfl)
        · exact scale_le hns hσ1 hσ0 (Or.inr rfl)
    _ = _ := by ring

/-- The dyadic pieces cover the ring. -/
private theorem cover {n J : ℕ} (hn : 4 ≤ n) (hJ : n ≤ 2 ^ J) :
    thinRing n ⊆ ⋃ j ∈ Finset.range (J + 1), piece n ((1 / 2 : ℝ) ^ j) := by
  classical
  intro z hz
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 1 / (n : ℝ) < ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this
    linarith [hz.2]
  have h2 : ‖1 - z‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) z
    have h3 : 0 < 1 / (n : ℝ) := by positivity
    rw [norm_one] at this
    linarith [hz.2]
  have hex : (1 / 2 : ℝ) ^ J < ‖1 - z‖ := by
    refine lt_of_le_of_lt ?_ h1
    rw [one_div_pow]
    exact one_div_le_one_div_of_le hn0 (by exact_mod_cast hJ)
  have hE : ∃ j : ℕ, (1 / 2 : ℝ) ^ j < ‖1 - z‖ := ⟨J, hex⟩
  simp only [mem_iUnion]
  refine ⟨Nat.find hE, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.find_min' hE hex)), hz,
    Nat.find_spec hE, ?_⟩
  rcases hj : Nat.find hE with _ | j
  · simpa using h2
  · have := not_lt.1 (Nat.find_min hE (by omega : j < Nat.find hE))
    rw [pow_succ]
    linarith

private theorem lintegral_biUnion_finset_le (t : Finset ℕ) (S : ℕ → Set ℂ) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z in ⋃ j ∈ t, S j, F z ≤ ∑ j ∈ t, ∫⁻ z in S j, F z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- The coefficient bound with an unspecified constant. -/
theorem exists_coef_bound (hf : IsS f) (hl : lam ≠ 0) (hδ : 0 < δ) (h : RadialRate f lam δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 4 ≤ n →
      ‖coef f n - lam * n‖ ≤ K * (n : ℝ) ^ (1 - min δ 1 / 2) := by
  obtain ⟨K, hK, hp⟩ := piece_bound hf hl hδ h
  refine ⟨Real.exp 4 * (K * 4), by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set M := (n : ℝ) ^ (1 - min δ 1 / 2) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hn0 _
  set J := Nat.log 2 n + 1 with hJ
  have hJ1 : n ≤ 2 ^ J := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hJ2 : 2 ^ J ≤ 2 * n := by
    rw [hJ, pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    omega
  have hJ2' : (2 : ℝ) ^ J ≤ 2 * n := by exact_mod_cast hJ2
  have hint : ∫⁻ z in thinRing n, ‖deriv f z - lam * deriv koebe z‖ₑ ≤
      ENNReal.ofReal (K * M * 4) := by
    refine (lintegral_mono_set (cover hn hJ1)).trans ?_
    refine (lintegral_biUnion_finset_le _ _ _).trans ?_
    have hb : ∀ j ∈ Finset.range (J + 1),
        ∫⁻ z in piece n ((1 / 2 : ℝ) ^ j), ‖deriv f z - lam * deriv koebe z‖ₑ ≤
          ENNReal.ofReal (K * M * ((n * (1 / 2 : ℝ) ^ j)⁻¹)) := fun j hj => by
      refine hp n _ hn (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) ?_
      have h1 : (2 : ℝ) ^ j ≤ 2 * n :=
        (pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.1 hj; omega)).trans hJ2'
      rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : ∀ j ∈ Finset.range (J + 1), ((n : ℝ) * (1 / 2 : ℝ) ^ j)⁻¹ = (n : ℝ)⁻¹ * 2 ^ j := by
      intro j _
      rw [mul_inv, one_div, inv_pow, inv_inv]
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, geom_sum_eq (by norm_num), pow_succ,
      inv_mul_le_iff₀ hn0]
    linarith
  have hdf := deriv_differentiableOn hf.hol
  have hdk := deriv_differentiableOn koebe_differentiableOn
  have hdiff : DifferentiableOn ℂ (fun z => deriv f z - lam * deriv koebe z) (ball 0 1) :=
    hdf.sub (hdk.const_mul lam)
  have hc : coef (fun z => deriv f z - lam * deriv koebe z) (n - 1) =
      n * (coef f n - lam * n) := by
    have hs : Ser (fun m => coef (deriv f) m + -lam * coef (deriv koebe) m)
        (fun z => deriv f z - lam * deriv koebe z) := by
      have := (ser_coef hdf).add ((ser_coef hdk).const_mul (-lam))
      intro z hz
      have h3 := this z hz
      convert h3 using 1
      ring
    rw [← congrFun hs.eq_coef (n - 1), coef_deriv, coef_deriv,
      Nat.sub_add_cancel (by omega), coef_koebe]
    have : ((n - 1 : ℕ) : ℂ) + 1 = n := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
    rw [this]; ring
  have hfin := (coef_le_ring hdiff hn).trans hint
  rw [hc, ENNReal.ofReal_le_ofReal_iff (by positivity), norm_mul, Complex.norm_natCast] at hfin
  have h4 : ‖coef f n - lam * n‖ * Real.exp (-4) ≤ K * M * 4 := by
    calc _ = (n : ℝ) * ‖coef f n - lam * n‖ * (Real.exp (-4) / n) := by field_simp
      _ ≤ _ := hfin
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h4
  linarith

/-- **Theorem 1** (statement repeated in the main module). -/
theorem coefficient_rate (hf : IsS f) (hl : lam ≠ 0) (hδ : 0 < δ) (h : RadialRate f lam δ) :
    (fun n : ℕ => coef f n / n - lam) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(min δ 1 / 2)) := by
  obtain ⟨K, -, hb⟩ := exists_coef_bound hf hl hδ h
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [show coef f n / n - lam = (coef f n - lam * n) / n by field_simp, norm_div,
    Complex.norm_natCast, div_le_iff₀ hn0, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
    mul_assoc, ← Real.rpow_add_one hn0.ne']
  convert hb n hn using 3
  ring

end
end DurenTauberianCoefficients
