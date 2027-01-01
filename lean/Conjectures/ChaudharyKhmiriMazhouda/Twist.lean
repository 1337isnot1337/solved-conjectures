import Conjectures.ChaudharyKhmiriMazhouda.Completed

/-!
# The twisted function in the analytic class of the source

The class `S♯♭` is the class of Dirichlet series given by the axioms (i)–(iv) on page 109 of the
source. We state it as the structure `SFlat` and prove that `L(s + 8i, χ)` belongs to it with polar
order zero, one gamma factor, `λ₁ = 1/2` and `μ₁ = 1/2 + 4i`.
-/

namespace ChaudharyKhmiriMazhouda

open Complex Filter Topology DirichletCharacter ComplexConjugate

/-- Entire functions of finite order, by the growth of the modulus. -/
def FiniteOrder (G : ℂ → ℂ) : Prop :=
  ∃ (A : ℕ) (R : ℝ), ∀ z : ℂ, R ≤ ‖z‖ → ‖G z‖ ≤ Real.exp (‖z‖ ^ A)

/-- `(s - 1)^m F(s)` continues to an entire function of finite order. -/
def HasPolarOrderLE (F : ℂ → ℂ) (m : ℕ) : Prop :=
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ FiniteOrder G ∧ ∀ s, s ≠ 1 → G s = (s - 1) ^ m * F s

/-- The axioms (i)–(iv) of the class `S♯♭` for `F`, with polar order `m`, gamma factors
`Γ(lam j * s + mu j)`, and the completed function `ξ`. The completed function is an entire function
that is equal to the displayed product at every point that is not a pole of a factor. -/
structure SFlatData (F ξ : ℂ → ℂ) (m r : ℕ) (Q : ℝ) (lam : Fin r → ℝ) (mu : Fin r → ℂ) (w : ℂ) :
    Prop where
  /-- (i) the Dirichlet series -/
  series : ∃ a : ℕ → ℂ, ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ LSeries a s = F s
  /-- (ii) the continuation -/
  continuation : HasPolarOrderLE F m
  minimal : ∀ k, HasPolarOrderLE F k → m ≤ k
  /-- (iii) the completed function and its functional equation -/
  entire : Differentiable ℂ ξ
  completed : ∀ s : ℂ, s ≠ 1 → (∀ j, ∀ n : ℕ, lam j * s + mu j ≠ -n) →
    ξ s = s ^ m * (1 - s) ^ m * F s * (Q : ℂ) ^ s * ∏ j, Gamma (lam j * s + mu j)
  functional : ∀ s, ξ s = w * conj (ξ (1 - conj s))
  norm_w : ‖w‖ = 1
  Q_pos : 0 < Q
  lam_pos : ∀ j, 0 < lam j
  mu_re : ∀ j, -(1 / 4) < (mu j).re
  lam_mu : ∀ j, 0 < (lam j + 2 * mu j).re
  /-- (iv) the logarithmic derivative -/
  euler : ∃ c : ℕ → ℂ, c 1 = 0 ∧ ∀ s : ℂ, 1 < s.re →
    F s ≠ 0 ∧ LSeriesSummable c s ∧ deriv F s / F s = -LSeries c s

/-- `F` belongs to the class `S♯♭`, with completed function `ξ`. -/
def SFlat (F ξ : ℂ → ℂ) : Prop :=
  ∃ (m r : ℕ) (Q : ℝ) (lam : Fin r → ℝ) (mu : Fin r → ℂ) (w : ℂ), SFlatData F ξ m r Q lam mu w

/-! ### Finite order -/

lemma norm_sin_le_exp (v : ℂ) : ‖sin v‖ ≤ Real.exp ‖v‖ := by
  have h1 : ∀ u : ℂ, ‖u‖ = ‖v‖ → ‖exp u‖ ≤ Real.exp ‖v‖ := fun u hu => by
    rw [norm_exp]; exact Real.exp_le_exp.2 ((re_le_norm u).trans hu.le)
  have h2 : ‖exp (-v * I) - exp (v * I)‖ ≤ 2 * Real.exp ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    linarith [h1 (-v * I) (by simp), h1 (v * I) (by simp)]
  rw [sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
  linarith

lemma norm_inv_Gamma_le {z : ℂ} (hz : z.re < 3 / 4) {y : ℝ} (hy : 4 - z.re ≤ y) :
    ‖(Gamma z)⁻¹‖ ≤ 8 * Real.exp (y ^ 2) * Real.exp (4 * ‖z‖) := by
  have h0 : 0 < (1 - z).re := by simp; linarith
  by_cases hG : Gamma z = 0
  · rw [hG]; simp; positivity
  have hG1 : Gamma (1 - z) ≠ 0 := Gamma_ne_zero_of_re_pos h0
  have h1 := Gamma_mul_Gamma_one_sub z
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : sin (Real.pi * z) ≠ 0 := by
    intro h; rw [h, div_zero] at h1; exact mul_ne_zero hG hG1 h1
  have h2 : (Gamma z)⁻¹ = Gamma (1 - z) * sin (Real.pi * z) / Real.pi := by
    rw [eq_div_iff hs] at h1
    generalize sin (Real.pi * z) = v at h1
    field_simp
    linear_combination -h1
  have hx : (1 : ℝ) / 4 ≤ 1 - z.re := by linarith
  have h3 : ‖Gamma (1 - z)‖ ≤ 8 * Real.exp (y ^ 2) := by
    refine (norm_Gamma_le h0).trans ?_
    have e : (1 - z).re = 1 - z.re := by simp
    rw [e]
    have h4 := Gamma_growth (x := 1 - z.re + 1) (y := y) (by linarith) (by linarith)
    rw [Real.Gamma_add_one (by linarith)] at h4
    have h5 : 0 < Real.Gamma (1 - z.re) := Real.Gamma_pos_of_pos (by linarith)
    have hy0 : 0 < y := by linarith
    have h6 : Real.exp (y * Real.log y) ≤ Real.exp (y ^ 2) := by
      apply Real.exp_le_exp.2
      rw [sq]; gcongr
      linarith [Real.log_le_sub_one_of_pos hy0]
    nlinarith
  have h4 : ‖sin (Real.pi * z)‖ ≤ Real.exp (4 * ‖z‖) := by
    refine (norm_sin_le_exp _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    gcongr; exact Real.pi_le_four
  rw [h2, norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans ?_
  gcongr

lemma exists_Lchi_growth : ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, ∀ r : ℝ, ‖w‖ ≤ r →
    ‖Lchi w‖ ≤ Real.exp (A * (r + 2) + 3 * (r + 6) ^ 2) := by
  obtain ⟨C, hC, hL⟩ := exists_Lchi_bound
  obtain ⟨A, hA, hb⟩ := exists_Lam_bound
  refine ⟨C + A, by positivity, fun w r hr => ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hr
  by_cases hw : 1 / 2 ≤ w.re
  · refine (hL w hw).trans ?_
    have h1 := Real.add_one_le_exp ((C + A) * (r + 2) + 3 * (r + 6) ^ 2)
    have h2 : C * ‖w‖ ≤ C * r := by gcongr
    have h3 : 0 ≤ A * r := by positivity
    nlinarith
  · have hw' : w.re < 1 / 2 := not_le.1 hw
    have hz : ((w + 1) / 2).re = (w.re + 1) / 2 := by simp
    have habs := (abs_le.1 ((abs_re_le_norm w).trans hr)).1
    have h1 : Lchi w = Lam w * (((Real.pi / 3 : ℝ) : ℂ) ^ ((w + 1) / 2) *
        (Gamma ((w + 1) / 2))⁻¹) := by
      have h3 : (3 : ℂ) ^ ((w + 1) / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
      have h4 : (Real.pi : ℂ) ^ (-(w + 1) / 2) = ((Real.pi : ℂ) ^ ((w + 1) / 2))⁻¹ := by
        rw [← cpow_neg]; ring_nf
      have h5 : ((Real.pi / 3 : ℝ) : ℂ) ^ ((w + 1) / 2) =
          (Real.pi : ℂ) ^ ((w + 1) / 2) / (3 : ℂ) ^ ((w + 1) / 2) := by
        have h6 : ((Real.pi / 3 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) = Real.pi := by push_cast; field_simp
        rw [eq_div_iff h3, ← h6, mul_cpow_ofReal_nonneg (by positivity) (by norm_num)]
        norm_num
      rw [Lchi, LFunction_eq_completed_div_gammaFactor chi w (Or.inr (by norm_num)),
        chi_odd.gammaFactor_def, Gammaℝ_def, Lam, h4, h5]
      field_simp
    have h2 : ‖Lam w‖ ≤ Real.exp (A * (r + 1) + A + (r + 6) ^ 2) := by
      rw [← Lam_one_sub]
      have h3 : ‖1 - w‖ ≤ r + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      refine (hb (1 - w) (by simp; linarith) (r + 1) h3).trans (Real.exp_le_exp.2 ?_)
      have h4 := Real.log_le_sub_one_of_pos (show 0 < r + 1 + 4 by linarith)
      have h5 : (r + 1 + 4) * Real.log (r + 1 + 4) ≤ (r + 1 + 4) * (r + 1 + 4 - 1) := by gcongr
      nlinarith
    have h3 : ‖((Real.pi / 3 : ℝ) : ℂ) ^ ((w + 1) / 2)‖ ≤ 2 := by
      have h4 := Real.pi_gt_three
      have h5 := Real.pi_le_four
      have h6 : (1 : ℝ) ≤ Real.pi / 3 := by linarith
      rw [norm_cpow_eq_rpow_re_of_pos (by positivity), hz]
      refine (Real.rpow_le_rpow_of_exponent_le h6 (show (w.re + 1) / 2 ≤ 1 by linarith)).trans ?_
      rw [Real.rpow_one]; linarith
    have h4 : ‖(Gamma ((w + 1) / 2))⁻¹‖ ≤ 8 * Real.exp ((r + 6) ^ 2) * Real.exp (2 * (r + 1)) := by
      refine (norm_inv_Gamma_le (y := r + 6) (by rw [hz]; linarith)
        (by rw [hz]; linarith)).trans ?_
      have h5 : ‖(w + 1) / 2‖ ≤ (r + 1) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have h6 : 4 * ‖(w + 1) / 2‖ ≤ 2 * (r + 1) := by linarith
      gcongr
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (1 : ℝ)
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := by gcongr; linarith
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1, norm_mul, norm_mul]
    calc _ ≤ Real.exp (A * (r + 1) + A + (r + 6) ^ 2) *
          (2 * (8 * Real.exp ((r + 6) ^ 2) * Real.exp (2 * (r + 1)))) := by gcongr
      _ = 16 * (Real.exp (A * (r + 1) + A + (r + 6) ^ 2) * Real.exp ((r + 6) ^ 2) *
          Real.exp (2 * (r + 1))) := by ring
      _ ≤ Real.exp 4 * (Real.exp (A * (r + 1) + A + (r + 6) ^ 2) * Real.exp ((r + 6) ^ 2) *
          Real.exp (2 * (r + 1))) := by gcongr
      _ = Real.exp (4 + (A * (r + 1) + A + (r + 6) ^ 2 + (r + 6) ^ 2 + 2 * (r + 1))) := by
        simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hC hr0])

/-- The finite L-function of the twist, `L(s + 8i, χ)`. -/
noncomputable def twistL (s : ℂ) : ℂ := Lchi (s + 8 * I)

lemma differentiable_twistL : Differentiable ℂ twistL :=
  differentiable_Lchi.comp (differentiable_id.add_const _)

lemma finiteOrder_twistL : FiniteOrder twistL := by
  obtain ⟨A, hA, hb⟩ := exists_Lchi_growth
  refine ⟨3, 100 * (A + 10), fun z hz => ?_⟩
  have h1 : ‖z + 8 * I‖ ≤ ‖z‖ + 8 := (norm_add_le _ _).trans (by simp)
  refine (hb _ _ h1).trans (Real.exp_le_exp.2 ?_)
  set x := ‖z‖
  have hx : 1000 ≤ x := by linarith
  have hxA : 100 * A ≤ x := by linarith
  have h2 : A * (x + 8 + 2) ≤ x / 100 * (x + 10) := by
    rw [add_assoc]; norm_num; gcongr; linarith
  have h3 : 1000 * x ^ 2 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
  nlinarith

/-! ### Membership -/

/-- The completed function of `twistL` in the normalization of axiom (iii). -/
noncomputable def xiFlat (s : ℂ) : ℂ :=
  ((3 / Real.pi : ℝ) : ℂ) ^ (-(1 + 8 * I) / 2) * shifted 8 s

lemma qbase_ne : ((3 / Real.pi : ℝ) : ℂ) ≠ 0 := by
  have : (3 / Real.pi : ℝ) ≠ 0 := by positivity
  exact_mod_cast this

lemma xiFlat_const_ne : ((3 / Real.pi : ℝ) : ℂ) ^ (-(1 + 8 * I) / 2) ≠ 0 := by
  simp only [ne_eq, cpow_eq_zero_iff, qbase_ne, false_and, not_false_iff]

lemma term_shift (f : ℕ → ℂ) (s : ℂ) :
    LSeries.term (fun n => f n * (n : ℂ) ^ (-(8 * I))) s = LSeries.term f (s + 8 * I) := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, cpow_add _ _ h0, cpow_neg]
  have : (n : ℂ) ^ (8 * I) ≠ 0 := by simp [cpow_eq_zero_iff, hn]
  have : (n : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, hn]
  field_simp

/-- The twist lies in the class `S♯♭`: polar order zero, one gamma factor, `λ₁ = 1/2` and
`μ₁ = 1/2 + 4i`. -/
theorem twist_mem_SFlat : ∃ w : ℂ, SFlatData twistL xiFlat 0 1 (Real.sqrt (3 / Real.pi))
    (fun _ => 1 / 2) (fun _ => 1 / 2 + 4 * I) w := by
  set c := ((3 / Real.pi : ℝ) : ℂ) ^ (-(1 + 8 * I) / 2) with hc
  have hc0 : c ≠ 0 := xiFlat_const_ne
  have hc1 : conj c ≠ 0 := (map_ne_zero _).2 hc0
  refine ⟨c / conj c, ⟨?_, ?_, fun k _ => Nat.zero_le k, ?_, ?_, ?_, ?_, ?_, fun _ => by norm_num,
    fun _ => by norm_num, fun _ => by norm_num, ?_⟩⟩
  · refine ⟨fun n => chi n * (n : ℂ) ^ (-(8 * I)), fun s hs => ?_⟩
    have hs' : 1 < (s + 8 * I).re := by simpa using hs
    rw [LSeriesSummable, LSeries, term_shift (fun n => chi n)]
    exact ⟨LSeriesSummable_of_one_lt_re chi hs', (LFunction_eq_LSeries chi hs').symm⟩
  · exact ⟨twistL, differentiable_twistL, finiteOrder_twistL, fun s _ => by simp⟩
  · exact (shifted_strip 8).diff.const_mul c
  · intro s _ hs
    have h1 : ∀ n : ℕ, s + 8 * I ≠ -(2 * n + 1) := by
      intro n hn
      refine hs 0 n ?_
      push_cast
      linear_combination (1 / 2) * hn
    have e : ((Real.sqrt (3 / Real.pi) : ℝ) : ℂ) ^ s = ((3 / Real.pi : ℝ) : ℂ) ^ (s / 2) := by
      have h2 : ((Real.sqrt (3 / Real.pi) : ℝ) : ℂ) ≠ 0 := by
        have : Real.sqrt (3 / Real.pi) ≠ 0 := by positivity
        exact_mod_cast this
      conv_rhs => rw [← Real.mul_self_sqrt (show 0 ≤ 3 / Real.pi by positivity), ofReal_mul,
        mul_cpow_ofReal_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ← cpow_add _ _ h2,
        add_halves]
    have e2 : ((3 / Real.pi : ℝ) : ℂ) ^ ((s + 8 * I + 1) / 2) * c =
        ((3 / Real.pi : ℝ) : ℂ) ^ (s / 2) := by
      rw [hc, ← cpow_add _ _ qbase_ne]; ring_nf
    have e3 : ((1 / 2 : ℝ) : ℂ) * s + (1 / 2 + 4 * I) = (s + 8 * I + 1) / 2 := by
      push_cast; ring
    have e4 : ((8 : ℝ) : ℂ) = 8 := by norm_num
    rw [xiFlat, shifted, e4, Lam_eq h1, Fin.prod_univ_one, e3, e, ← e2, twistL]
    ring
  · intro s
    have := (shifted_strip 8).symm s
    rw [one_mul] at this
    change c * shifted 8 s = c / conj c * conj (c * shifted 8 (1 - conj s))
    rw [map_mul, ← this]
    field_simp
  · rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.2 hc0)]
  · positivity
  · refine ⟨fun n => chi n * (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(8 * I)),
      by simp, fun s hs => ?_⟩
    have hs' : 1 < (s + 8 * I).re := by simpa using hs
    refine ⟨LFunction_ne_zero_of_one_le_re chi (Or.inl chi_ne_one) hs'.le, ?_, ?_⟩
    · rw [LSeriesSummable, term_shift (fun n => chi n * (ArithmeticFunction.vonMangoldt n : ℂ))]
      exact LSeriesSummable_twist_vonMangoldt chi hs'
    · have h1 : LSeries (fun n => chi n * (ArithmeticFunction.vonMangoldt n : ℂ)) (s + 8 * I) =
          _ := LSeries_twist_vonMangoldt_eq chi hs'
      rw [LSeries, term_shift (fun n => chi n * (ArithmeticFunction.vonMangoldt n : ℂ)),
        ← LSeries, h1, ← LFunction_eq_LSeries chi hs', ← deriv_LFunction_eq_deriv_LSeries chi hs']
      unfold twistL
      rw [deriv_comp_add_const, neg_div, neg_neg]

end ChaudharyKhmiriMazhouda
