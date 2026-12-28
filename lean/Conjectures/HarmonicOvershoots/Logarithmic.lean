import Conjectures.HarmonicOvershoots.EulerExpansion
import Conjectures.HarmonicOvershoots.Harmonic

/-!
# The logarithmic strengthening
-/

namespace HarmonicOvershoots

open Filter Topology

lemma w_gt : 0.39 < w := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (Real.exp 1)⁻¹ < 0.37 := by
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; linarith
  unfold w; linarith

lemma w_lt : w < 0.4 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : 0.35 < (Real.exp 1)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; norm_num; linarith
  unfold w; linarith

/-- The scale `log n / log log n`. -/
noncomputable def scaleY (n : ℕ) : ℝ := Real.log n / Real.log (Real.log n)

lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma eventually_log_le_sqrt :
    ∀ᶠ L : ℝ in atTop, 0 < Real.log L ∧ Real.log L ≤ L ^ (1 / 2 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound one_pos
  filter_upwards [h, eventually_gt_atTop 1] with L hL h1
  have h2 := Real.log_pos h1
  rw [one_mul, Real.norm_of_nonneg h2.le, Real.norm_of_nonneg (by positivity)] at hL
  exact ⟨h2, hL⟩

lemma sqrt_le_scaleY : ∀ᶠ n : ℕ in atTop, Real.log n ^ (1 / 2 : ℝ) ≤ scaleY n := by
  filter_upwards [tendsto_log_nat.eventually eventually_log_le_sqrt,
    tendsto_log_nat.eventually_gt_atTop 0] with n h hL
  unfold scaleY
  rw [le_div_iff₀ h.1]
  calc _ ≤ Real.log n ^ (1 / 2 : ℝ) * Real.log n ^ (1 / 2 : ℝ) := by gcongr; exact h.2
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

lemma tendsto_scaleY : Tendsto scaleY atTop atTop :=
  tendsto_atTop_mono' _ sqrt_le_scaleY
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_log_nat)

/-- A factorial bounded by `2 n` has index at most four times the scale. -/
lemma factorial_index_le : ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, (K.factorial : ℝ) ≤ 2 * n →
    (K : ℝ) ≤ 4 * scaleY n := by
  filter_upwards [sqrt_le_scaleY, tendsto_log_nat.eventually eventually_log_le_sqrt,
    tendsto_log_nat.eventually_gt_atTop 1, eventually_gt_atTop 2] with n h1 h2 hL hn K hK
  by_contra hcon
  rw [not_le] at hcon
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hLdef
  have hL0 : 0 < L := by linarith
  set R := L ^ (1 / 2 : ℝ) with hR
  have hR0 : 0 < R := by positivity
  have hKR : Real.exp 1 * R ≤ K := by
    have := Real.exp_one_lt_three
    nlinarith
  have hK0 : (0 : ℝ) < K := by have := Real.exp_pos 1; nlinarith
  have h3 := Real.pow_div_factorial_le_exp (K : ℝ) hK0.le K
  have hF : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  rw [div_le_iff₀ hF] at h3
  have h4 : (Real.exp 1 * R) ^ K ≤ (K : ℝ) ^ K := by gcongr
  have h5 : R ^ K ≤ K.factorial := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_one] at h4
    exact le_of_mul_le_mul_left (h4.trans h3) (Real.exp_pos _)
  have h6 : (n : ℝ) ^ 2 ≤ R ^ K := by
    have e1 : R ^ K = Real.exp (Real.log L * (1 / 2) * K) := by
      rw [hR, Real.rpow_def_of_pos hL0, ← Real.exp_nat_mul]; ring_nf
    have e2 : (n : ℝ) ^ 2 = Real.exp (2 * L) := by
      rw [two_mul, Real.exp_add, hLdef, Real.exp_log hn0]; ring
    rw [e1, e2]
    refine Real.exp_le_exp.2 ?_
    have h7 : 4 * L < K * Real.log L := by
      have : 4 * scaleY n = 4 * L / Real.log L := by unfold scaleY; ring
      rw [this, div_lt_iff₀ h2.1] at hcon
      exact hcon
    linarith
  nlinarith

/-- The estimate that turns the expansion of the reciprocal error into a second term with
leading number `w`. -/
lemma final_estimate {η κ M' a y R err : ℝ} (hη : 0 < η) (hκ2 : κ ≤ 2) (hκη : κ ≤ η) (hM' : 0 < M')
    (ha7 : 7 ≤ a) (hy : 0 < y) (haY : a ≤ 9 * y)
    (hR : |R - (a + 1 / (2 * a))| ≤ 4 / a ^ 3) (herr : |err| ≤ M' / y ^ (2 + η)) :
    |a * ((err + w) * R - w * a) - w / 2| ≤ (4 + 2 * M' * 9 ^ (2 + η)) * a ^ (-κ) := by
  have hw1 := w_gt
  have hw2 := w_lt
  have hw0 : 0 < w := by linarith
  have ha0 : 0 < a := by linarith
  have hRexp := abs_le.1 hR
  have ha3 : 4 / a ^ 3 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num) ha7 3
    norm_num at this
    linarith
  have hinv : 1 / (2 * a) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinv0 : 0 < 1 / (2 * a) := by positivity
  have hR0 : 0 < R := by linarith [hRexp.1]
  have hR2 : R ≤ 2 * a := by linarith [hRexp.2]
  have hident : a * ((err + w) * R - w * a) - w / 2 =
      a * w * (R - (a + 1 / (2 * a))) + a * err * R := by field_simp; ring
  have hZa : a ^ (2 + η) ≤ 9 ^ (2 + η) * y ^ (2 + η) := by
    rw [← Real.mul_rpow (by norm_num) hy.le]
    exact Real.rpow_le_rpow ha0.le haY (by linarith)
  have hZ0 : 0 < y ^ (2 + η) := by positivity
  have t1 : |a * w * (R - (a + 1 / (2 * a)))| ≤ 4 * a ^ (-κ) := by
    rw [abs_mul, abs_of_pos (mul_pos ha0 hw0)]
    calc a * w * |R - (a + 1 / (2 * a))| ≤ a * 1 * (4 / a ^ 3) := by
          gcongr; linarith
      _ = 4 * a ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg ha0.le, Real.rpow_two]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hκ2)) (by norm_num)
  have t2 : |a * err * R| ≤ 2 * M' * 9 ^ (2 + η) * a ^ (-κ) := by
    rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos hR0]
    calc a * |err| * R ≤ a * (M' / y ^ (2 + η)) * (2 * a) := by gcongr
      _ = 2 * M' * a ^ 2 / y ^ (2 + η) := by ring
      _ ≤ 2 * M' * a ^ 2 / (a ^ (2 + η) / 9 ^ (2 + η)) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; linarith
      _ = 2 * M' * 9 ^ (2 + η) * a ^ (-η) := by
          rw [Real.rpow_add ha0, Real.rpow_two, Real.rpow_neg ha0.le]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hκη)) (by positivity)
  rw [hident]
  exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq (by ring)))

/-- The scaled error of a multiple of a convergent with error `z`. -/
lemma scaled_multiple {g P Q P' Q' : ℤ} {z : ℝ} (hQ : 0 ≤ Q) (hQ' : 1 ≤ Q')
    (hPQ : |(Q : ℝ) * Real.exp 1 - P| = z) (e1 : P' = g * P) (e2 : Q' = g * Q) :
    1 ≤ (g : ℝ) ∧ (Q' : ℝ) = g * Q ∧
      (Q' : ℝ) * |Q' * Real.exp 1 - P'| = g ^ 2 * (Q * z) := by
  have hg : 1 ≤ g := by
    by_contra hg
    have : g * Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hQ
    omega
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have e3 : (Q' : ℝ) = g * Q := by exact_mod_cast e2
  have e4 : (P' : ℝ) = g * P := by exact_mod_cast e1
  refine ⟨hgr, e3, ?_⟩
  have e5 : (Q' : ℝ) * Real.exp 1 - P' = g * (Q * Real.exp 1 - P) := by rw [e3, e4]; ring
  rw [e5, abs_mul, hPQ, abs_of_pos (by linarith : (0 : ℝ) < g), e3]; ring

/-- An approximation with scaled error at most `0.451` and large denominator is a multiple of a
convergent of the first kind with large index. -/
lemma first_kind {N₀ : ℕ} (hN₀ : 5 ≤ N₀) {P Q : ℤ} (hQ : 1 ≤ Q)
    (hbig : 1 / (2 * ec N₀) < (Q : ℝ)) (h : (Q : ℝ) * |Q * Real.exp 1 - P| < 0.451) :
    ∃ (k : ℕ) (g : ℤ), N₀ < k + 3 ∧ P = g * PA (k + 3) ∧ Q = g * QA (k + 3) := by
  obtain ⟨N, g, hN1, hclass⟩ := classify hQ (h.trans (by norm_num))
  have habs1 : |((-1 : ℝ)) ^ N| = 1 := by simp
  obtain ⟨er1, er2, er3⟩ := errors N
  have er1' : |(QA N : ℝ) * Real.exp 1 - PA N| = ea N := by
    rw [er1, abs_mul, habs1, one_mul, abs_of_pos (ea_pos N)]
  have er2' : |(QB N : ℝ) * Real.exp 1 - PB N| = eb N := by
    rw [abs_sub_comm, er2, abs_mul, habs1, one_mul, abs_of_pos (eb_pos N)]
  have er3' : |(QC N : ℝ) * Real.exp 1 - PC N| = ec N := by
    rw [er3, abs_mul, habs1, one_mul, abs_of_pos (ec_pos N)]
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlarge : ∀ (P₁ Q₁ : ℤ) (z : ℝ), 0 ≤ Q₁ → 0 < z → ec N ≤ z →
      |(Q₁ : ℝ) * Real.exp 1 - P₁| = z → P = g * P₁ → Q = g * Q₁ → N₀ < N := by
    intro P₁ Q₁ z hQ₁ hz hcz hPQ e1 e2
    obtain ⟨hg, hqg, h1⟩ := scaled_multiple hQ₁ hQ hPQ e1 e2
    by_contra hNN
    have h2 : ec N₀ ≤ z := (ec_antitone (not_lt.1 hNN)).trans hcz
    have hc := ec_pos N₀
    have h3 : (Q : ℝ) * ec N₀ < 1 / 2 := by
      calc (Q : ℝ) * ec N₀ ≤ Q * z := by gcongr
        _ ≤ g * (Q * z) := le_mul_of_one_le_left (by positivity) hg
        _ = g ^ 2 * (Q₁ * z) := by rw [hqg]; ring
        _ < 1 / 2 := by rw [← h1]; linarith
    rw [div_lt_iff₀ (by positivity)] at hbig
    linarith
  have hno : ∀ (P₁ Q₁ : ℤ) (z : ℝ), 0 ≤ Q₁ → 0 < z → |(Q₁ : ℝ) * Real.exp 1 - P₁| = z →
      P = g * P₁ → Q = g * Q₁ → N₀ < N → ¬ (1 / 2 - 1 / (4 * (N : ℝ)) ≤ Q₁ * z) := by
    intro P₁ Q₁ z hQ₁ hz hPQ e1 e2 hNN h'
    obtain ⟨hg, -, h1⟩ := scaled_multiple hQ₁ hQ hPQ e1 e2
    have hNr : (6 : ℝ) ≤ N := by exact_mod_cast (by omega : 6 ≤ N)
    have h2 : 1 / (4 * (N : ℝ)) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : (0 : ℝ) ≤ Q₁ * z := by positivity
    have h4 : (Q₁ : ℝ) * z ≤ g ^ 2 * (Q₁ * z) := le_mul_of_one_le_left h3 (one_le_pow₀ hg)
    linarith
  obtain ⟨hA1, hB0, hC1⟩ := Q_nonneg N
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rcases hclass with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have hNN := hlarge _ _ _ (by omega) (ea_pos _) (by
      have := ea_eq (N' + 1); have := eb_pos (N' + 1); linarith) er1' e1 e2
    obtain ⟨k, rfl⟩ : ∃ k, N' = k + 2 := ⟨N' - 2, by omega⟩
    exact ⟨k, g, hNN, e1, e2⟩
  · exfalso
    have hNN := hlarge _ _ _ hB0 (eb_pos _) (ec_le_eb _) er2' e1 e2
    refine hno _ _ _ hB0 (eb_pos _) er2' e1 e2 hNN ?_
    have := QB_mul_eb_ge N'
    push_cast
    exact this
  · exfalso
    have hNN := hlarge _ _ _ (by omega) (ec_pos _) le_rfl er3' e1 e2
    refine hno _ _ _ (by omega) (ec_pos _) er3' e1 e2 hNN ?_
    have := QC_mul_ec_ge N'
    push_cast
    exact this

lemma eventually_scaleY_pow_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, scaleY n ^ (2 + η) ≤ (n : ℝ) ^ 2 := by
  have h := ((isLittleO_log_rpow_rpow_atTop (2 + η) (s := 2) two_pos).comp_tendsto
    tendsto_natCast_atTop_atTop).bound one_pos
  have hloglog := (Real.tendsto_log_atTop.comp tendsto_log_nat).eventually_ge_atTop 1
  filter_upwards [h, hloglog, tendsto_log_nat.eventually_gt_atTop 0] with n hn h1 hL
  simp only [Function.comp] at hn h1
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_two] at hn
  refine le_trans ?_ hn
  refine Real.rpow_le_rpow (div_nonneg hL.le (by linarith)) ?_ (by linarith)
  exact div_le_self hL.le h1

lemma tendsto_scaleY_pow {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => scaleY n ^ (2 + η)) atTop atTop :=
  (tendsto_rpow_atTop (by linarith)).comp tendsto_scaleY

/-- The leading number `w` cannot be approximated on the logarithmic scale by the scaled errors of
fractions with denominator `2 n - 1`. -/
theorem no_log_approximation {η M' : ℝ} (hη : 0 < η) (hM' : 0 < M') :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℤ, ¬ |((2 * (n : ℤ) - 1 : ℤ) : ℝ) *
      (P - Real.exp 1 * ((2 * (n : ℤ) - 1 : ℤ) : ℝ)) - w| ≤ M' / scaleY n ^ (2 + η) := by
  have hκ0 : 0 < min η 2 := lt_min hη two_pos
  obtain ⟨V₀, hV⟩ := no_second_term (θ := wQ) (β := wQ / 2)
    (by rw [coe_wQ]; exact transcendental_w) hκ0 (4 + 2 * M' * 9 ^ (2 + η))
  have hhalf : ((wQ / 2 : Qe) : ℝ) = w / 2 := by rw [← coe_wQ]; rfl
  rw [hhalf, coe_wQ] at hV
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge V₀
  set N₀ := max N₁ 5 with hN₀
  filter_upwards [eventually_ge_atTop 2, tendsto_scaleY.eventually_ge_atTop 3, factorial_index_le,
    (tendsto_scaleY_pow hη).eventually_ge_atTop (20 * M'),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / (2 * ec N₀))] with
    n hn hY3 hfac hY20 hnbig P herr
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set Q : ℤ := 2 * (n : ℤ) - 1 with hQdef
  have hQ1 : 1 ≤ Q := by omega
  have hQr : (Q : ℝ) = 2 * n - 1 := by rw [hQdef]; push_cast; ring
  have hQ0 : (0 : ℝ) < Q := by rw [hQr]; linarith
  have hY0 : 0 < scaleY n := by linarith
  have hZ0 : 0 < scaleY n ^ (2 + η) := by positivity
  have hρ : M' / scaleY n ^ (2 + η) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ hZ0 (by norm_num)]; linarith
  have herr' := abs_le.1 herr
  have hw1 := w_gt
  have hw2 := w_lt
  have hpos : 0 < P - Real.exp 1 * Q := by
    by_contra h
    have : (Q : ℝ) * (P - Real.exp 1 * Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hQ0.le (not_lt.1 h)
    linarith [herr'.1]
  have hscaled : (Q : ℝ) * |Q * Real.exp 1 - P| = Q * (P - Real.exp 1 * Q) := by
    rw [abs_sub_comm, mul_comm (Q : ℝ) (Real.exp 1), abs_of_pos hpos]
  obtain ⟨k, g, hk, e1, e2⟩ := first_kind (N₀ := N₀) (le_max_right _ _) hQ1
    (by rw [hQr]; linarith) (by rw [hscaled]; linarith [herr'.2])
  have hQA := (Q_nonneg (k + 3)).1
  have hQAr : (0 : ℝ) < QA (k + 3) := by exact_mod_cast hQA
  have hea := ea_pos (k + 3)
  have er : |(QA (k + 3) : ℝ) * Real.exp 1 - PA (k + 3)| = ea (k + 3) := by
    rw [(errors (k + 3)).1, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos hea]
  obtain ⟨hg, hqg, h1⟩ := scaled_multiple (by omega) hQ1 er e1 e2
  have hg2 : (g : ℝ) ^ 2 = (Q * (P - Real.exp 1 * Q)) *
      (1 / ((QA (k + 3) : ℝ) * ea (k + 3))) := by
    rw [← hscaled, h1]; field_simp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have haY : 2 * (k : ℝ) + 7 ≤ 9 * scaleY n := by
    have h2 := hfac (k + 2) (by
      have h3 : (((k + 2).factorial : ℤ) : ℝ) ≤ QA (k + 3) := by
        exact_mod_cast QA_growth (k + 2)
      have h4 : (QA (k + 3) : ℝ) ≤ Q := by
        rw [hqg]; exact le_mul_of_one_le_left hQAr.le hg
      rw [Int.cast_natCast] at h3
      linarith)
    push_cast at h2
    linarith
  have hca : ((2 * (k : ℤ) + 7 : ℤ) : ℝ) = 2 * (k : ℝ) + 7 := by push_cast; ring
  have hkV : V₀ ≤ 2 * (k : ℝ) + 7 := by
    have : N₁ ≤ k + 3 := (le_max_left N₁ 5).trans hk.le
    have : (N₁ : ℝ) ≤ k + 3 := by exact_mod_cast this
    linarith
  refine hV (g ^ 2) (2 * (k : ℤ) + 7) (by rw [hca]; exact hkV) ?_
  have hfin := final_estimate hη (min_le_right η 2) (min_le_left η 2) hM' (by linarith) hY0
    haY (reciprocal_expansion k) herr
  rw [sub_add_cancel, ← hg2] at hfin
  rw [hca, Int.cast_pow]
  exact hfin

/-- **The logarithmic strengthening.** For every `η > 0`,
`n² (log n / log log n) ^ (2 + η) min_{m ≥ n} |1/n + ⋯ + 1/m - 1|` tends to infinity. -/
theorem tendsto_log_mul_blockDist {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      (Real.log n / Real.log (Real.log n)) ^ (2 + η) * blockDist n) atTop atTop := by
  rw [tendsto_atTop]
  intro M₀
  set M := max M₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM'0 : 0 < 12 * M + 32 := by positivity
  filter_upwards [eventually_ge_atTop 2, tendsto_scaleY.eventually_ge_atTop 3,
    eventually_scaleY_pow_le hη, (tendsto_scaleY_pow hη).eventually_ge_atTop (4 * M),
    no_log_approximation hη hM'0] with n hn hY3 hYn hYM hno
  obtain ⟨m, hm, hd, -⟩ := exists_blockDist_eq n
  refine (le_max_left M₀ 1).trans ?_
  by_contra hcon
  rw [not_le, hd, ← hM] at hcon
  change (n : ℝ) ^ 2 * scaleY n ^ (2 + η) * _ < M at hcon
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key := second_term hn hm
  refine hno (2 * (m : ℤ) + 1) ?_
  have hcq : ((2 * (n : ℤ) - 1 : ℤ) : ℝ) = 2 * (n : ℝ) - 1 := by push_cast; ring
  have hcp : ((2 * (m : ℤ) + 1 : ℤ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  rw [hcq, hcp]
  set q : ℝ := 2 * (n : ℝ) - 1 with hq
  set E := |blockSum n m - 1| with hE
  set Z := scaleY n ^ (2 + η) with hZ
  have hY0 : 0 < scaleY n := by linarith
  have hZ0 : 0 < Z := by positivity
  have hE0 : 0 ≤ E := abs_nonneg _
  have hqn : (n : ℝ) ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hq2E : q ^ 2 * E ≤ 4 * M / Z := by
    rw [le_div_iff₀ hZ0]
    have : q ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    calc q ^ 2 * E * Z ≤ 4 * (n : ℝ) ^ 2 * E * Z := by gcongr
      _ = 4 * ((n : ℝ) ^ 2 * Z * E) := by ring
      _ ≤ _ := by linarith
  have hEsmall : E ≤ 1 / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : 4 * M / Z ≤ 1 := by rw [div_le_one hZ0]; linarith
    linarith
  refine (key hEsmall).trans ?_
  have h1 : 32 / q ^ 2 ≤ 32 / Z := by gcongr; exact hYn.trans (by gcongr)
  have h2 : (12 * M + 32) / Z = 3 * (4 * M / Z) + 32 / Z := by ring
  rw [h2]
  linarith

end HarmonicOvershoots
