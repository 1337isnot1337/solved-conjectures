import Conjectures.Erdos450DivisorWindows.Scale

/-!
# Inversion: the order (2) of the threshold

`threshold_order` derives (2) from the two-sided bound `c F(H) ≤ D_n(y) ≤ C F(H)` for
`log H ≥ ℓ₀`.  With `L = log(1/ε)` the threshold scale is `U(ε) = exp((L - (3/2) log L)/δ)`
(`logThresholdOrder_eq`), so `ε U^δ L^{3/2} = 1`.  For `b₀^δ ≥ C` every window length at least
`n e^{b₀ U}` has `D_n(y) ≤ ε` once `n ≥ e^{b₀ U}`; for `a^δ ≤ c δ^{3/2}/2` the length
`⌊n e^{a U}⌋` fails.  The least threshold `Y_ε(n)` (which exists by `Nat.find`) therefore
satisfies `a U ≤ log(Y/n) ≤ (b₀ + 1) U`.
-/

namespace Erdos450DivisorWindows

theorem Fl_anti {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) : Fl t ≤ Fl s := by
  have hs0 : 0 < s := by linarith
  have hls : 0 < Real.log s := Real.log_pos hs
  unfold Fl
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul (Real.rpow_le_rpow hs0.le hst fordDelta_pos.le)
    (Real.rpow_le_rpow hls.le (Real.log_le_log hs0 hst) (by norm_num)) (by positivity)
    (Real.rpow_nonneg (by linarith) _)

theorem log_le_half {L : ℝ} (hL : 0 < L) : Real.log L ≤ L / 2 := by
  set t := Real.sqrt L with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hL
  have htL : t ^ 2 = L := Real.sq_sqrt hL.le
  have h1 : Real.log L = 2 * Real.log t := by rw [← htL, Real.log_pow]; norm_num
  have h2 := Real.log_le_sub_one_of_pos ht0
  nlinarith [sq_nonneg (t - 2)]

/-- `X(ε) = (L - (3/2) log L)/δ` with `L = log(1/ε)`. -/
noncomputable def thrExp (ε : ℝ) : ℝ :=
  (Real.log (1 / ε) - 3 / 2 * Real.log (Real.log (1 / ε))) / fordDelta

theorem logThresholdOrder_eq {ε : ℝ} (hε : 0 < ε) (hL : 0 < Real.log (1 / ε)) :
    logThresholdOrder ε = Real.exp (thrExp ε) := by
  unfold logThresholdOrder thrExp
  have hδ := fordDelta_pos
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos hε, Real.rpow_def_of_pos hL, ← Real.exp_add]
  congr 1
  rw [one_div, Real.log_inv]
  field_simp
  ring

theorem thrExp_bounds {ε : ℝ} (h1 : 1 ≤ Real.log (1 / ε)) :
    Real.log (1 / ε) ≤ thrExp ε ∧ thrExp ε ≤ Real.log (1 / ε) / fordDelta := by
  set L := Real.log (1 / ε)
  have hδ := fordDelta_pos
  have hδ4 := fordDelta_lt_quarter
  have hl0 : 0 ≤ Real.log L := Real.log_nonneg h1
  have hl2 := log_le_half (show 0 < L by linarith)
  unfold thrExp
  constructor
  · rw [le_div_iff₀ hδ]; nlinarith
  · apply div_le_div_of_nonneg_right _ hδ.le; linarith

theorem eps_scale {ε : ℝ} (hε : 0 < ε) (h1 : 1 ≤ Real.log (1 / ε)) :
    ε * Real.exp (thrExp ε) ^ fordDelta * Real.log (1 / ε) ^ ((3 : ℝ) / 2) = 1 := by
  have hL : 0 < Real.log (1 / ε) := by linarith
  have hδ := fordDelta_pos
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.rpow_def_of_pos hL]
  have e : thrExp ε * fordDelta =
      Real.log (1 / ε) - 3 / 2 * Real.log (Real.log (1 / ε)) := by
    unfold thrExp; field_simp
  rw [e, mul_assoc, ← Real.exp_add]
  have e2 : Real.log (1 / ε) - 3 / 2 * Real.log (Real.log (1 / ε)) +
      Real.log (Real.log (1 / ε)) * (3 / 2) = Real.log (1 / ε) := by ring
  rw [e2, Real.exp_log (by positivity)]
  field_simp

theorem Fl_scale {ε s : ℝ} (hε : 0 < ε) (h1 : 1 ≤ Real.log (1 / ε)) (hs : 0 < s)
    (hpos : 0 < Real.log s + thrExp ε) :
    Fl (s * Real.exp (thrExp ε)) = ε * Real.log (1 / ε) ^ ((3 : ℝ) / 2) /
      (s ^ fordDelta * (Real.log s + thrExp ε) ^ ((3 : ℝ) / 2)) := by
  have hU := eps_scale hε h1
  have hL : 0 < Real.log (1 / ε) := by linarith
  have hUδ : 0 < Real.exp (thrExp ε) ^ fordDelta := Real.rpow_pos_of_pos (Real.exp_pos _) _
  unfold Fl
  rw [Real.mul_rpow hs.le (Real.exp_pos _).le, Real.log_mul hs.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  have hL32 : 0 < Real.log (1 / ε) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hL _
  have hP : 0 < (Real.log s + thrExp ε) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
  have hsδ : 0 < s ^ fordDelta := Real.rpow_pos_of_pos hs _
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [one_mul]
  calc s ^ fordDelta * (Real.log s + thrExp ε) ^ ((3 : ℝ) / 2)
      = s ^ fordDelta * (Real.log s + thrExp ε) ^ ((3 : ℝ) / 2) *
          (ε * Real.exp (thrExp ε) ^ fordDelta * Real.log (1 / ε) ^ ((3 : ℝ) / 2)) := by
        rw [hU, mul_one]
    _ = _ := by ring

/-- At scale `b₀ U` with `b₀ ≥ 1` and `b₀^δ ≥ C`: `C F(b₀ U) ≤ ε`. -/
theorem upper_scale {ε C b0 : ℝ} (hε : 0 < ε) (h1 : 1 ≤ Real.log (1 / ε)) (hb01 : 1 ≤ b0)
    (hb0C : C ≤ b0 ^ fordDelta) : C * Fl (b0 * Real.exp (thrExp ε)) ≤ ε := by
  obtain ⟨hXL, -⟩ := thrExp_bounds h1
  have hLpos : 0 < Real.log (1 / ε) := by linarith
  have hlb : 0 ≤ Real.log b0 := Real.log_nonneg hb01
  have hpos : 0 < Real.log b0 + thrExp ε := by linarith
  rw [Fl_scale hε h1 (by linarith) hpos]
  have hLX : Real.log (1 / ε) ^ ((3 : ℝ) / 2) ≤ (Real.log b0 + thrExp ε) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hLpos.le (by linarith) (by norm_num)
  have hL32 : 0 < Real.log (1 / ε) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hLpos _
  have hb0δ : 0 < b0 ^ fordDelta := Real.rpow_pos_of_pos (by linarith) _
  have hP : 0 < (Real.log b0 + thrExp ε) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc C * (ε * Real.log (1 / ε) ^ ((3 : ℝ) / 2))
      = ε * (C * Real.log (1 / ε) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ ε * (b0 ^ fordDelta * (Real.log b0 + thrExp ε) ^ ((3 : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        exact mul_le_mul hb0C hLX hL32.le hb0δ.le

/-- At scale `a U` with `a ≤ 1`, `a^δ ≤ c δ^{3/2}/2` and `a U > 1`: `ε < c F(a U)`. -/
theorem lower_scale {ε c a : ℝ} (hε : 0 < ε) (h1 : 1 ≤ Real.log (1 / ε)) (hc : 0 < c)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (haκ : a ^ fordDelta ≤ c * fordDelta ^ ((3 : ℝ) / 2) / 2)
    (hpos : 0 < Real.log a + thrExp ε) : ε < c * Fl (a * Real.exp (thrExp ε)) := by
  have hδ := fordDelta_pos
  obtain ⟨-, hXu⟩ := thrExp_bounds h1
  have hLpos : 0 < Real.log (1 / ε) := by linarith
  have hla : Real.log a ≤ 0 := Real.log_nonpos ha0.le ha1
  rw [Fl_scale hε h1 ha0 hpos]
  have hP : (Real.log a + thrExp ε) ^ ((3 : ℝ) / 2) ≤
      (Real.log (1 / ε) / fordDelta) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hpos.le (by linarith) (by norm_num)
  have hP' : (Real.log (1 / ε) / fordDelta) ^ ((3 : ℝ) / 2) =
      Real.log (1 / ε) ^ ((3 : ℝ) / 2) / fordDelta ^ ((3 : ℝ) / 2) :=
    Real.div_rpow hLpos.le hδ.le _
  have hL32 : 0 < Real.log (1 / ε) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hLpos _
  have hδ32 : 0 < fordDelta ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hδ _
  have haδ : 0 < a ^ fordDelta := Real.rpow_pos_of_pos ha0 _
  have hPpos : 0 < (Real.log a + thrExp ε) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
  have hkey : a ^ fordDelta * (Real.log a + thrExp ε) ^ ((3 : ℝ) / 2) ≤
      c / 2 * Real.log (1 / ε) ^ ((3 : ℝ) / 2) := by
    have e : c * fordDelta ^ ((3 : ℝ) / 2) / 2 *
        (Real.log (1 / ε) ^ ((3 : ℝ) / 2) / fordDelta ^ ((3 : ℝ) / 2)) =
          c / 2 * Real.log (1 / ε) ^ ((3 : ℝ) / 2) := by
      field_simp
    rw [← e, ← hP']
    exact mul_le_mul haκ hP hPpos.le (by positivity)
  rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
  have : 0 < c * (ε * Real.log (1 / ε) ^ ((3 : ℝ) / 2)) := by positivity
  nlinarith

/-- Long windows succeed. -/
theorem worst_le_of_long {c C ℓ0 ε V : ℝ}
    (hD : ∀ n y : ℕ, 0 < n → 0 < y → ℓ0 ≤ Real.log (windowScale n y) →
      c * densityOrder (windowScale n y) ≤ worstDensity n y ∧
      worstDensity n y ≤ C * densityOrder (windowScale n y))
    (hC : 0 < C) (hV : ℓ0 ≤ V) (hV1 : 1 < V) (hup : C * Fl V ≤ ε) {n y : ℕ} (hn : 0 < n)
    (hnV : Real.exp V ≤ n) (hy : (n : ℝ) * Real.exp V ≤ y) : worstDensity n y ≤ ε := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < y := by
    have : (0 : ℝ) < y := lt_of_lt_of_le (by positivity) hy
    exact_mod_cast this
  have hH : Real.exp V ≤ windowScale n y := by
    apply le_min hnV
    rw [le_div_iff₀ hnR]; linarith
  have hHpos : 0 < windowScale n y := lt_of_lt_of_le (Real.exp_pos _) hH
  have hlogH : V ≤ Real.log (windowScale n y) := by
    rw [Real.le_log_iff_exp_le hHpos]; exact hH
  have hD' := (hD n y hn hy0 (by linarith)).2
  rw [densityOrder_eq] at hD'
  calc worstDensity n y ≤ C * Fl (Real.log (windowScale n y)) := hD'
    _ ≤ C * Fl V := mul_le_mul_of_nonneg_left (Fl_anti hV1 hlogH) hC.le
    _ ≤ ε := hup

/-- The length `⌊n e^V⌋` fails. -/
theorem eps_lt_worst {c C ℓ0 ε V : ℝ}
    (hD : ∀ n y : ℕ, 0 < n → 0 < y → ℓ0 ≤ Real.log (windowScale n y) →
      c * densityOrder (windowScale n y) ≤ worstDensity n y ∧
      worstDensity n y ≤ C * densityOrder (windowScale n y))
    (hc : 0 < c) (hℓ0 : 1 < ℓ0) (hV : ℓ0 + 1 ≤ V) (hlow : ε < c * Fl V) {n : ℕ} (hn : 0 < n)
    (hnℓ : Real.exp ℓ0 ≤ n) : ε < worstDensity n ⌊(n : ℝ) * Real.exp V⌋₊ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hnV : 1 ≤ (n : ℝ) * Real.exp V := by nlinarith
  have hy1ge : (n : ℝ) * Real.exp V / 2 ≤ ⌊(n : ℝ) * Real.exp V⌋₊ := half_le_floor hnV
  have hy1le : (⌊(n : ℝ) * Real.exp V⌋₊ : ℝ) ≤ (n : ℝ) * Real.exp V :=
    Nat.floor_le (by positivity)
  have hy10 : 0 < ⌊(n : ℝ) * Real.exp V⌋₊ := Nat.floor_pos.2 hnV
  have hH1 : Real.exp ℓ0 ≤ windowScale n ⌊(n : ℝ) * Real.exp V⌋₊ := by
    apply le_min hnℓ
    rw [le_div_iff₀ hnR]
    have h1 : Real.exp (ℓ0 + 1) ≤ Real.exp V := Real.exp_le_exp.2 hV
    have h2 : Real.exp (ℓ0 + 1) = Real.exp ℓ0 * Real.exp 1 := Real.exp_add _ _
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : 0 < Real.exp ℓ0 := Real.exp_pos _
    have h5 : 2 * Real.exp ℓ0 ≤ Real.exp V := by nlinarith
    nlinarith
  have hH1pos : 0 < windowScale n ⌊(n : ℝ) * Real.exp V⌋₊ :=
    lt_of_lt_of_le (Real.exp_pos _) hH1
  have hlogH1 : ℓ0 ≤ Real.log (windowScale n ⌊(n : ℝ) * Real.exp V⌋₊) := by
    rw [Real.le_log_iff_exp_le hH1pos]; exact hH1
  have hlogH1' : Real.log (windowScale n ⌊(n : ℝ) * Real.exp V⌋₊) ≤ V := by
    rw [Real.log_le_iff_le_exp hH1pos]
    calc windowScale n ⌊(n : ℝ) * Real.exp V⌋₊ ≤ (⌊(n : ℝ) * Real.exp V⌋₊ : ℝ) / n :=
          min_le_right _ _
      _ ≤ Real.exp V := by rw [div_le_iff₀ hnR]; linarith
  have hD1 := (hD n _ hn hy10 hlogH1).1
  rw [densityOrder_eq] at hD1
  calc ε < c * Fl V := hlow
    _ ≤ c * Fl (Real.log (windowScale n ⌊(n : ℝ) * Real.exp V⌋₊)) :=
        mul_le_mul_of_nonneg_left (Fl_anti (by linarith) hlogH1') hc.le
    _ ≤ _ := hD1

/-- The least threshold exists and lies between `n e^{aU}` and `n e^{(b₀+1)U}`. -/
theorem threshold_core {c C ℓ0 ε a b0 U : ℝ}
    (hD : ∀ n y : ℕ, 0 < n → 0 < y → ℓ0 ≤ Real.log (windowScale n y) →
      c * densityOrder (windowScale n y) ≤ worstDensity n y ∧
      worstDensity n y ≤ C * densityOrder (windowScale n y))
    (hc : 0 < c) (hC : 0 < C) (hℓ0 : 1 < ℓ0) (ha0 : 0 < a) (ha1 : a ≤ 1) (hb01 : 1 ≤ b0)
    (haU : ℓ0 + 1 ≤ a * U)
    (hup : C * Fl (b0 * U) ≤ ε) (hlow : ε < c * Fl (a * U)) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ Y : ℕ, IsWindowThreshold n ε Y ∧
        a * U ≤ Real.log ((Y : ℝ) / (n : ℝ)) ∧
        Real.log ((Y : ℝ) / (n : ℝ)) ≤ (b0 + 1) * U := by
  classical
  have hU0 : 0 < U := by
    by_contra h
    have : a * U ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le (le_of_not_gt h)
    linarith
  have hU1 : ℓ0 + 1 ≤ U := le_trans haU (by nlinarith)
  have hbU : ℓ0 + 1 ≤ b0 * U := le_trans hU1 (by nlinarith)
  refine ⟨⌈Real.exp (b0 * U)⌉₊ + 1, by omega, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnU : Real.exp (b0 * U) ≤ n := by
    have h1 := Nat.le_ceil (Real.exp (b0 * U))
    have h2 : (⌈Real.exp (b0 * U)⌉₊ : ℝ) ≤ n := by
      exact_mod_cast (show ⌈Real.exp (b0 * U)⌉₊ ≤ n by omega)
    linarith
  have hnℓ : Real.exp ℓ0 ≤ n := (Real.exp_le_exp.2 (by linarith)).trans hnU
  have ht0 : 0 < ⌈(n : ℝ) * Real.exp (b0 * U)⌉₊ ∧ ∀ y : ℕ, ⌈(n : ℝ) * Real.exp (b0 * U)⌉₊ ≤ y →
      worstDensity n y ≤ ε := by
    refine ⟨Nat.ceil_pos.2 (by positivity), fun y hy => ?_⟩
    exact worst_le_of_long hD hC (by linarith) (by linarith) hup hn0 hnU
      ((Nat.le_ceil _).trans (by exact_mod_cast hy))
  have hex : ∃ t : ℕ, 0 < t ∧ ∀ y : ℕ, t ≤ y → worstDensity n y ≤ ε := ⟨_, ht0⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun t ht => Nat.find_min' hex ht⟩, ?_, ?_⟩
  · have hfail := eps_lt_worst hD hc hℓ0 haU hlow hn0 hnℓ
    have hlt : ⌊(n : ℝ) * Real.exp (a * U)⌋₊ < Nat.find hex := by
      by_contra hc'
      have := (Nat.find_spec hex).2 _ (le_of_not_gt hc')
      linarith
    have hYR : (n : ℝ) * Real.exp (a * U) < (Nat.find hex : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((n : ℝ) * Real.exp (a * U))
      have h2 : ((⌊(n : ℝ) * Real.exp (a * U)⌋₊ + 1 : ℕ) : ℝ) ≤ (Nat.find hex : ℝ) := by
        exact_mod_cast hlt
      push_cast at h2
      linarith
    have hratio : Real.exp (a * U) < (Nat.find hex : ℝ) / n := by
      rw [lt_div_iff₀ hnR]; linarith
    rw [Real.le_log_iff_exp_le (lt_trans (Real.exp_pos _) hratio)]
    exact hratio.le
  · have hY0 : 0 < Nat.find hex := (Nat.find_spec hex).1
    have hYt : Nat.find hex ≤ ⌈(n : ℝ) * Real.exp (b0 * U)⌉₊ := Nat.find_min' hex ht0
    have hYR : (Nat.find hex : ℝ) < (n : ℝ) * Real.exp (b0 * U) + 1 := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * Real.exp (b0 * U) by positivity)
      have h2 : (Nat.find hex : ℝ) ≤ ⌈(n : ℝ) * Real.exp (b0 * U)⌉₊ := by exact_mod_cast hYt
      linarith
    have hYpos : (0 : ℝ) < (Nat.find hex : ℝ) / n := by
      have : (0 : ℝ) < Nat.find hex := by exact_mod_cast hY0
      positivity
    rw [Real.log_le_iff_le_exp hYpos]
    have h2U : 2 ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
    have hnE : 1 ≤ (n : ℝ) * Real.exp (b0 * U) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have : 1 ≤ Real.exp (b0 * U) := Real.one_le_exp (by positivity)
      nlinarith
    have hexp : Real.exp ((b0 + 1) * U) = Real.exp (b0 * U) * Real.exp U := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, div_le_iff₀ hnR]
    have : (n : ℝ) * Real.exp (b0 * U) * 2 ≤ (n : ℝ) * Real.exp (b0 * U) * Real.exp U :=
      mul_le_mul_of_nonneg_left h2U (by positivity)
    nlinarith

/-- **The order (2)**, derived from the two-sided bound. -/
theorem threshold_order {c C ℓ0 : ℝ} (hc : 0 < c) (hC : 0 < C) (hℓ0 : 1 < ℓ0)
    (hD : ∀ n y : ℕ, 0 < n → 0 < y → ℓ0 ≤ Real.log (windowScale n y) →
      c * densityOrder (windowScale n y) ≤ worstDensity n y ∧
      worstDensity n y ≤ C * densityOrder (windowScale n y)) :
    ∃ a b ε₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          ∃ Y : ℕ, IsWindowThreshold n ε Y ∧
            a * logThresholdOrder ε ≤ Real.log ((Y : ℝ) / (n : ℝ)) ∧
            Real.log ((Y : ℝ) / (n : ℝ)) ≤ b * logThresholdOrder ε := by
  have hδ := fordDelta_pos
  obtain ⟨b0, hb01, hb0C⟩ : ∃ b0 : ℝ, 1 ≤ b0 ∧ C ≤ b0 ^ fordDelta := by
    refine ⟨max 1 (C ^ (1 / fordDelta)), le_max_left _ _, ?_⟩
    calc C = (C ^ (1 / fordDelta)) ^ fordDelta := by
          rw [← Real.rpow_mul hC.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) (le_max_right _ _) hδ.le
  have hκ0 : 0 < c * fordDelta ^ ((3 : ℝ) / 2) / 2 := by
    have := Real.rpow_pos_of_pos hδ ((3 : ℝ) / 2); positivity
  obtain ⟨a, ha0, ha1, haκ⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      a ^ fordDelta ≤ c * fordDelta ^ ((3 : ℝ) / 2) / 2 := by
    refine ⟨min 1 ((c * fordDelta ^ ((3 : ℝ) / 2) / 2) ^ (1 / fordDelta)),
      lt_min one_pos (Real.rpow_pos_of_pos hκ0 _), min_le_left _ _, ?_⟩
    calc _ ≤ ((c * fordDelta ^ ((3 : ℝ) / 2) / 2) ^ (1 / fordDelta)) ^ fordDelta :=
          Real.rpow_le_rpow (le_of_lt (lt_min one_pos (Real.rpow_pos_of_pos hκ0 _)))
            (min_le_right _ _) hδ.le
      _ = _ := by rw [← Real.rpow_mul hκ0.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  obtain ⟨L0, hL01, hL0a⟩ : ∃ L0 : ℝ, 1 ≤ L0 ∧ (ℓ0 + 1) / a ≤ L0 :=
    ⟨max 1 ((ℓ0 + 1) / a), le_max_left _ _, le_max_right _ _⟩
  refine ⟨a, b0 + 1, Real.exp (-L0), ha0, by linarith, Real.exp_pos _,
    Real.exp_lt_one_iff.2 (by linarith), fun ε hε hεle => ?_⟩
  have hLge : L0 ≤ Real.log (1 / ε) := by
    have h := Real.log_le_log hε hεle
    rw [Real.log_exp] at h
    rw [one_div, Real.log_inv]; linarith
  have hL1 : 1 ≤ Real.log (1 / ε) := le_trans hL01 hLge
  have hLa' : ℓ0 + 1 ≤ a * Real.log (1 / ε) := by
    rw [div_le_iff₀ ha0] at hL0a; nlinarith
  obtain ⟨hXL, -⟩ := thrExp_bounds hL1
  have hUX : thrExp ε + 1 ≤ Real.exp (thrExp ε) := by linarith [Real.add_one_le_exp (thrExp ε)]
  have haU : ℓ0 + 1 ≤ a * Real.exp (thrExp ε) := by nlinarith
  have hpos : 0 < Real.log a + thrExp ε := by
    have h := Real.log_le_log (by linarith) haU
    rw [Real.log_mul ha0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have : 0 < Real.log (ℓ0 + 1) := Real.log_pos (by linarith)
    linarith
  rw [logThresholdOrder_eq hε (by linarith)]
  exact threshold_core hD hc hC hℓ0 ha0 ha1 hb01 haU
    (upper_scale hε hL1 hb01 hb0C) (lower_scale hε hL1 hc ha0 ha1 haκ hpos)

end Erdos450DivisorWindows
