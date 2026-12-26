import Conjectures.ErdosSymmetricRootCounts.Measure

/-!
# The examples above the Chebyshev density

Central roots `sin (δ u)` and outer roots `±sqrt z`, the `z` discretizing the density
`sig N D α b` on `(b,1)`.
-/

namespace ErdosSymmetricRootCounts

open Real MeasureTheory
open scoped Interval

/-! ### The assembly -/

set_option maxHeartbeats 6000000 in
/-- **The examples above the Chebyshev density.** -/
theorem example_super {d t₁ : ℝ} (hd : 1 < d) (ht₁ : 0 < t₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ n : ℕ, R * sqrt R ≤ n →
      Example n (2 * d / π) t₁ ⌈2 * d / π * R⌉₊ (c * exp (-(rate d * R)) / sqrt R) := by
  have hpi := pi_pos
  have hpi2 := two_le_pi
  have hpi3 := pi_gt_three
  have hpi315 := pi_lt_d2
  have hd0 : 0 < d := by linarith
  set p₀ := sin (π / (4 * d)) with hp₀
  set p₁ := sin (π / (2 * d)) with hp₁
  set q₀ := cos (π / (2 * d)) with hq₀d
  have hu₀ : π / (4 * d) ∈ Set.Ioo 0 (π / 2) :=
    ⟨by positivity, div_lt_div_of_pos_left hpi two_pos (by linarith)⟩
  have hγd : π / (2 * d) ∈ Set.Ioo 0 (π / 2) :=
    ⟨by positivity, div_lt_div_of_pos_left hpi two_pos (by linarith)⟩
  have hp₀0 : 0 < p₀ := sin_pos_of_pos_of_lt_pi hu₀.1 (by linarith [hu₀.2])
  have hp₁1 : p₁ < 1 := by
    rw [hp₁, ← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hγd.1]) le_rfl hγd.2
  have hp₁0 : 0 < p₁ := sin_pos_of_pos_of_lt_pi hγd.1 (by linarith [hγd.2])
  have hq₀ : 0 < q₀ := cos_pos_of_mem_Ioo ⟨by linarith [hγd.1], hγd.2⟩
  set Lg := log (cos (π / (4 * d)) / sin (π / (4 * d))) with hLg
  have hcu : 0 < cos (π / (4 * d)) := cos_pos_of_mem_Ioo ⟨by linarith [hu₀.1], hu₀.2⟩
  set su := sin (π / (8 * d)) with hsu
  have hsu0 : 0 < su := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    refine div_lt_self hpi ?_
    linarith
  have hLg0 : 0 ≤ Lg := by
    refine log_nonneg ?_
    rw [one_le_div hp₀0, ← sin_pi_div_two_sub]
    refine sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu₀.1]) (by linarith [hu₀.1]) ?_
    have : π / (4 * d) ≤ π / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
    linarith
  -- constants
  obtain ⟨Cc, hcells⟩ := exists_discretization (1 / q₀ ^ 2)
    (by
      rw [le_div_iff₀ (pow_pos hq₀ 2), one_mul]
      exact pow_le_one₀ hq₀.le (cos_le_one _))
  set K1 := 15 + 2 * d with hK1
  set K3 := K1 * (1 / cos (π / (4 * d)) + 1 / su) with hK3
  have hK30 : 0 ≤ K3 := by positivity
  set C3 := 6 + 8 * d / q₀ with hC3
  have hC30 : 0 ≤ C3 := by positivity
  set Cb := C3 / p₀ ^ 3 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set Y := (3 + p₁) / 4 with hY
  set h₀ := p₀ / 2 * sqrt (1 - Y ^ 2) / 2 * ((1 - p₁) / 4) with hh₀
  have hY1 : 0 < sqrt (1 - Y ^ 2) := by
    refine sqrt_pos.2 ?_
    have h1 : Y < 1 := by rw [hY]; linarith
    have h2 : 0 ≤ Y := by rw [hY]; linarith
    have := pow_lt_one₀ h2 h1 two_ne_zero
    linarith
  have hh₀0 : 0 < h₀ := by
    rw [hh₀]
    exact mul_pos (div_pos (mul_pos (div_pos hp₀0 two_pos) hY1) two_pos) (by linarith)
  set κ := (1 + 1 / p₁) / 2 with hκ
  have hκ1 : 1 < κ := by
    have : 1 < 1 / p₁ := (one_lt_div hp₁0).2 hp₁1
    rw [hκ]
    linarith
  set Λ0 := log ((κ + 1) / (κ - 1)) with hΛ0
  set Λc := log (4 * (d + 3) / p₀) with hΛc
  set E1 := Cb + 2 + 6 * Λc + Cc with hE1
  set E2 := Cb + 3 * Λ0 + Cc with hE2
  set C4 := 3 * Lg + d * K3 + 3 * K3 + (d + 3) * (Lg + K3) * (2 / p₀ ^ 2) + Cb with hC4
  set lam := min (1 / 4) (d * t₁ / (2 * π)) with hlam
  have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos (mul_pos hd0 ht₁) (by positivity))
  have hlam4 : lam ≤ 1 / 4 := min_le_left _ _
  have hlamd : lam ≤ d * t₁ / (2 * π) := min_le_right _ _
  clear_value lam
  set C5 := -log lam + 1 / 2 + log (d + 3) / 2 + (2 * d + 7) with hC5
  set E := max E1 E2 + C4 + C5 with hE
  refine ⟨exp (-E) / 3, div_pos (exp_pos _) (by norm_num),
    max 4 (max (K1 / d) (max (4 / p₀ ^ 2) (max ((384 / h₀) ^ 2) ((d + 4) ^ 2)))),
    fun R hR n hn => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨hR4, hRK, hRp, hRh, hRd⟩ := hR
  have hR0 : 0 < R := by linarith
  have hsR : 0 < sqrt R := sqrt_pos.2 hR0
  have hsR2 : sqrt R ^ 2 = R := sq_sqrt hR0.le
  have hsR1 : 2 ≤ sqrt R := by
    rw [le_sqrt zero_le_two hR0.le]
    linarith
  have hsRd : d + 4 ≤ sqrt R := (le_sqrt (by linarith) hR0.le).2 hRd
  have hsRh : 384 / h₀ ≤ sqrt R := (le_sqrt (div_nonneg (by norm_num) hh₀0.le) hR0.le).2 hRh
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (mul_pos hR0 hsR) hn
  have hnR : 2 * R ≤ n := by
    have := mul_le_mul_of_nonneg_left hsR1 hR0.le
    linarith
  -- `N`, `M`, `L`
  obtain ⟨N, hNo, hNn, hnN⟩ : ∃ N : ℕ, Odd N ∧ N ≤ n ∧ n ≤ N + 1 := by
    have hn1 : 1 ≤ n := by exact_mod_cast (by exact_mod_cast hn0 : 0 < n)
    rcases Nat.even_or_odd n with h | h
    swap
    · exact ⟨n, h, le_rfl, Nat.le_succ _⟩
    obtain ⟨k, hk⟩ := h
    exact ⟨n - 1, ⟨k - 1, by omega⟩, by omega, by omega⟩
  have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hnN' : (n : ℝ) ≤ N + 1 := by exact_mod_cast hnN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNo.pos
  set M := ⌈d * R / π⌉₊ with hM
  have hM1 : 1 ≤ M := Nat.ceil_pos.2 (div_pos (mul_pos hd0 hR0) hpi)
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMge : d * R / π ≤ M := Nat.le_ceil _
  have hMlt : (M : ℝ) < d * R / π + 1 := Nat.ceil_lt_add_one
    (div_nonneg (mul_nonneg hd0.le hR0.le) hpi.le)
  set L : ℝ := M + 1 / 2 with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  have hdR : d * R / π ≤ d * R / 3 :=
    div_le_div_of_nonneg_left (mul_nonneg hd0.le hR0.le) (by norm_num) hpi3.le
  have hLup : L ≤ d * R / π + 3 / 2 := by rw [hL]; linarith
  have hLR : L ≤ (d + 3) * R := by
    have h1 : 0 ≤ d * R := mul_nonneg hd0.le hR0.le
    linarith
  clear_value M L
  set D := π * L * n / (R * N) with hD
  set δ := R / (n * L) with hδ
  set α := R / n with hα
  clear_value D δ α
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos hR0 (mul_pos hn0 hL0)
  have hα0 : 0 < α := by rw [hα]; exact div_pos hR0 hn0
  have hLδ : L * δ = α := by
    rw [hδ, hα]
    field_simp
  have hNDδ : (N : ℝ) * D * δ = π := by
    rw [hD, hδ]
    field_simp
  have hDα : D * α = π * L / N := by
    rw [hD, hα]
    field_simp
  have hαs : α ≤ 1 / sqrt R := by
    rw [hα, div_le_div_iff₀ hn0 hsR, one_mul]
    exact hn
  have hα2 : α ≤ 1 / 2 :=
    hαs.trans (div_le_div_of_nonneg_left zero_le_one two_pos hsR1)
  have hDd : d ≤ D := by
    have h1 : d * R ≤ π * L := by
      have h2 : d * R / π ≤ L := by rw [hL]; linarith
      rw [div_le_iff₀ hpi] at h2
      linarith
    rw [hD, le_div_iff₀ (mul_pos hR0 hN0)]
    have := mul_le_mul h1 hNn' hN0.le (mul_nonneg hpi.le hL0.le)
    linarith
  have hDup : D ≤ d + K1 / R := by
    have h1 : π * L / R ≤ d + 3 * π / (2 * R) := by
      rw [div_le_iff₀ hR0]
      have h2 := mul_le_mul_of_nonneg_left hLup hpi.le
      have e : (d + 3 * π / (2 * R)) * R = π * (d * R / π + 3 / 2) := by
        field_simp
      linarith
    have h3 : (n : ℝ) / N ≤ 1 + 2 / R := by
      rw [div_le_iff₀ hN0]
      have h4 : (1 : ℝ) ≤ 2 * N / R := by
        rw [le_div_iff₀ hR0]
        linarith
      have e : (1 + 2 / R) * (N : ℝ) = N + 2 * N / R := by ring
      linarith
    have e : D = π * L / R * (n / N) := by
      rw [hD]
      field_simp
    have h5 := mul_le_mul h1 h3 (div_nonneg hn0.le hN0.le)
      (add_nonneg hd0.le (by positivity))
    rw [← e] at h5
    refine h5.trans ?_
    have h6 : 3 * π / (2 * R) * (2 / R) ≤ 3 * π / R := by
      have e2 : 3 * π / (2 * R) * (2 / R) = 3 * π / R / R := by
        field_simp
      rw [e2]
      exact div_le_self (by positivity) (by linarith)
    have e3 : (d + 3 * π / (2 * R)) * (1 + 2 / R) =
        d + (2 * d + 3 * π / 2) / R + 3 * π / (2 * R) * (2 / R) := by
      field_simp
      ring
    have e4 : (2 * d + 3 * π / 2) / R + 3 * π / R = (2 * d + 9 * π / 2) / R := by
      field_simp
      ring
    have h7 : (2 * d + 9 * π / 2) / R ≤ K1 / R :=
      div_le_div_of_nonneg_right (by rw [hK1]; linarith) hR0.le
    linarith
  have hD2 : D ≤ 2 * d := by
    have h1 : K1 / R ≤ d := by
      rw [div_le_iff₀ hR0, mul_comm]
      rwa [div_le_iff₀ hd0] at hRK
    linarith
  have hD1 : 1 < D := lt_of_lt_of_le hd hDd
  have hD0 : 0 < D := by linarith
  -- `p`, `b`
  set γ := π / (2 * D) with hγ
  have hγm : γ ∈ Set.Ioo 0 (π / 2) :=
    ⟨by positivity, div_lt_div_of_pos_left hpi two_pos (by linarith)⟩
  have hγ1 : π / (4 * d) ≤ γ :=
    div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
  have hγ2 : γ ≤ π / (2 * d) :=
    div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
  set p := sin γ with hp
  have hpp₀ : p₀ ≤ p :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu₀.1]) hγm.2.le hγ1
  have hpp₁ : p ≤ p₁ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hγm.1]) hγd.2.le hγ2
  have hp0 : 0 < p := hp₀0.trans_le hpp₀
  have hp1 : p < 1 := hpp₁.trans_lt hp₁1
  have hqq : q₀ ≤ cos γ :=
    cos_le_cos_of_nonneg_of_le_pi hγm.1.le (by linarith [hγd.2]) hγ2
  set A := sin α with hA
  have hA0 : 0 < A := sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hAα : A ≤ α := sin_le hα0.le
  have hAα2 : α / 2 ≤ A := by
    have h1 := mul_le_sin hα0.le (by linarith : α ≤ π / 2)
    refine le_trans ?_ h1
    have h2 : 1 / 2 ≤ 2 / π := by
      rw [div_le_div_iff₀ two_pos hpi]
      linarith [pi_le_four]
    have := mul_le_mul_of_nonneg_right h2 hα0.le
    linarith
  set b := (A / p) ^ 2 with hb
  have hB : sqrt b = A / p := by rw [hb, sqrt_sq (div_pos hA0 hp0).le]
  have hBA : A < A / p := by
    rw [lt_div_iff₀ hp0]
    exact mul_lt_of_lt_one_right hA0 hp1
  have hBα : A / p ≤ α / p₀ := div_le_div₀ hα0.le hAα hp₀0 hpp₀
  have hBhalf : A / p ≤ 1 / 2 := by
    refine hBα.trans ?_
    rw [div_le_iff₀ hp₀0]
    have h1 : 2 / p₀ ≤ sqrt R := by
      refine (le_sqrt (div_nonneg zero_le_two hp₀0.le) hR0.le).2 ?_
      rw [div_pow]
      linarith
    have h2 : 1 / sqrt R ≤ p₀ / 2 := by
      rw [div_le_div_iff₀ hsR two_pos]
      rw [div_le_iff₀ hp₀0] at h1
      linarith
    linarith
  have hP : Par D α b := by
    refine ⟨hD1, hα0, hα2, ?_, ?_, ?_⟩
    · rw [hb, ← hA]
      exact pow_lt_pow_left₀ hBA hA0.le two_ne_zero
    · rw [hb]
      have := pow_le_pow_left₀ (div_pos hA0 hp0).le hBhalf 2
      linarith
    · rw [hB, ← hγ, ← hp, ← hA, div_mul_cancel₀ _ hp0.ne']
  clear_value b A p γ
  have hb0 := hP.b_pos
  have hb1 := hP.b_lt_one
  -- the number of outer cells
  have hLN : 2 * d * R / π + 4 ≤ N := by
    have h1 : (d + 4) * R ≤ n := by
      refine le_trans ?_ hn
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_right hsRd hR0.le
    have h2 : 2 * d * R / π = 2 * (d * R / π) := by ring
    have h3 : 0 ≤ d * R := mul_nonneg hd0.le hR0.le
    linarith
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, N = 2 * M + 1 + 2 * J := by
    have h1 : (2 * M + 1 : ℝ) < N := by
      have h2 : 2 * d * R / π = 2 * (d * R / π) := by ring
      linarith
    have h3 : 2 * M + 1 < N := by exact_mod_cast h1
    obtain ⟨k, hk⟩ := hNo
    exact ⟨k - M, by omega⟩
  have hJN : (J : ℝ) = N / 2 - L := by
    have h1 : (N : ℝ) = 2 * M + 1 + 2 * J := by exact_mod_cast hJ
    rw [h1, hL]
    ring
  have hmass : ∫ y in b..1, sig N D α b y = J := by
    have h1 : 2 * D / π * α = 2 * L / N := by
      have e : 2 * D / π * α = 2 * (D * α) / π := by ring
      rw [e, hDα]
      field_simp
    rw [hP.mass, h1, hJN]
    field_simp
  have hdens := hP.dens (N := N) hN0 hq₀ (hγ ▸ hqq)
  obtain ⟨z, hzmono, hzmem, hzlow, hzup⟩ := hcells b _ (sig N D α b) J hdens hmass fun s _ =>
    (hP.integrable_log_sig N s).1
  -- the potential
  set V : ℝ → ℝ := fun X => N / 2 * Par.upot D α b (X ^ 2) with hV
  set Vs : ℝ := N / 2 * Par.ustar D α b with hVs
  set Vo : ℝ → ℝ := fun x => ∫ y in b..1, log |x - y| * sig N D α b y with hVo
  have hVsplit : ∀ X : ℝ, V X = (∫ u in (-L)..L, lg δ X u) + Vo (X ^ 2) := by
    intro X
    have h1 : ∫ u in (-L)..L, lg δ X u = N / 2 * (2 * D / π * ∫ θ in (0 : ℝ)..α,
        log |X ^ 2 - sin θ ^ 2|) := by
      have i1 := intervalIntegrable_lg δ X 0 L
      have i2 : IntervalIntegrable (fun u => lg δ X (-u)) volume 0 L := by
        have := (intervalIntegrable_lg δ X 0 (-L)).comp_sub_left 0
        simpa using this
      have h2 : ∫ u in (-L)..0, lg δ X u = ∫ u in (0 : ℝ)..L, lg δ X (-u) := by
        rw [intervalIntegral.integral_comp_neg (lg δ X), neg_zero]
      have h3 : ∀ᵐ u : ℝ, u ∈ Set.uIoc 0 L →
          lg δ X u + lg δ X (-u) = log |X ^ 2 - sin (δ * u) ^ 2| := by
        have hc : Set.Countable ({u : ℝ | sin (δ * u) = X} ∪ {u : ℝ | sin (δ * u) = -X}) := by
          have aux : ∀ v : ℝ, Set.Countable {u : ℝ | sin (δ * u) = v} := by
            intro v
            have hs : Set.Countable {t : ℝ | sin t = v} := by
              by_cases hv : ∃ t₀, sin t₀ = v
              · obtain ⟨t₀, ht₀⟩ := hv
                refine Set.Countable.mono (s₂ := Set.range (fun k : ℤ => 2 * k * π + t₀) ∪
                  Set.range fun k : ℤ => (2 * k + 1) * π - t₀) (fun t ht => ?_)
                  ((Set.countable_range _).union (Set.countable_range _))
                obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.1 (ht₀.trans (Eq.symm ht))
                exacts [Or.inl ⟨k, hk.symm⟩, Or.inr ⟨k, hk.symm⟩]
              · refine Set.countable_empty.mono fun t ht => hv ⟨t, ht⟩
            exact hs.preimage (mul_right_injective₀ hδ0.ne')
          exact (aux X).union (aux (-X))
        filter_upwards [hc.ae_notMem volume] with u hu _
        rw [Set.mem_union, not_or] at hu
        have e1 : X - sin (δ * u) ≠ 0 := sub_ne_zero.2 (Ne.symm hu.1)
        have e2 : X + sin (δ * u) ≠ 0 := by
          intro e
          exact hu.2 (by simp only [Set.mem_ofPred_eq]; linarith)
        have e3 : lg δ X (-u) = log |X + sin (δ * u)| := by
          rw [lg, mul_neg, sin_neg, sub_neg_eq_add]
        have e4 : X ^ 2 - sin (δ * u) ^ 2 = (X - sin (δ * u)) * (X + sin (δ * u)) := by ring
        rw [e3, lg, e4, abs_mul, log_mul (abs_ne_zero.2 e1) (abs_ne_zero.2 e2)]
      have h4 := intervalIntegral.smul_integral_comp_mul_left
        (fun θ => log |X ^ 2 - sin θ ^ 2|) (a := 0) (b := L) δ
      rw [mul_zero, mul_comm δ L, hLδ, smul_eq_mul] at h4
      have h5 : N / 2 * (2 * D / π) = 1 / δ := by
        rw [← hNDδ]
        have := hδ0.ne'
        have := hN0.ne'
        have := hD0.ne'
        field_simp
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_lg δ X (-L) 0) i1, h2, ← intervalIntegral.integral_add i2 i1,
        intervalIntegral.integral_congr_ae (g := fun u => log |X ^ 2 - sin (δ * u) ^ 2|)
          (h3.mono fun u hu hm => by rw [add_comm]; exact hu hm),
        ← mul_assoc, h5, ← h4]
      have := hδ0.ne'
      field_simp
    simp only [hV, hVo, Par.upot]
    rw [h1, (hP.integrable_log_sig N (X ^ 2)).2]
    ring
  have hNα : R / 2 ≤ N * α := by
    rw [hα, mul_div_assoc', div_le_div_iff₀ two_pos hn0]
    have h1 : (n : ℝ) ≤ 2 * N := by linarith
    have := mul_le_mul_of_nonneg_left h1 hR0.le
    linarith
  have hNB : (N : ℝ) * sqrt b ^ 3 ≤ 1 / p₀ ^ 3 := by
    rw [hB]
    have h1 := pow_le_pow_left₀ (div_pos hA0 hp0).le hBα 3
    have h2 := mul_le_mul hNn' h1 (pow_nonneg (div_pos hA0 hp0).le 3) hn0.le
    refine h2.trans ?_
    have h3 : (n : ℝ) * (α / p₀) ^ 3 = R ^ 3 / n ^ 2 / p₀ ^ 3 := by
      rw [hα]
      field_simp
    have h4 : R ^ 3 ≤ (n : ℝ) ^ 2 := by
      have h5 := pow_le_pow_left₀ (mul_nonneg hR0.le hsR.le) hn 2
      rw [mul_pow, hsR2] at h5
      linarith
    rw [h3]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hp₀0.le 3)
    rwa [div_le_one (pow_pos hn0 2)]
  have hDq : 6 + 4 * D / q₀ ≤ C3 := by
    have : 4 * D / q₀ ≤ 8 * d / q₀ :=
      div_le_div_of_nonneg_right (by linarith) hq₀.le
    rw [hC3]
    linarith
  have hNC : (N : ℝ) / 2 * (C3 * sqrt b ^ 3) ≤ Cb / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hNB hC30
    have e1 : (N : ℝ) / 2 * (C3 * sqrt b ^ 3) = C3 * (N * sqrt b ^ 3) / 2 := by ring
    have e2 : C3 * (1 / p₀ ^ 3) = Cb := by rw [hCb]; ring
    linarith
  clear_value V Vs Vo
  -- the deficit below `b`
  obtain ⟨W, hW, hW0, hWp, hWl⟩ := hP.W_facts
  rw [← hγ, ← hp] at hWp hWl
  have hW1 : W < 1 := hWp.trans_lt hp1
  have hdef : ∀ X : ℝ, X ^ 2 < b → ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧
      y = |X| * sqrt (1 - b) / (sqrt b * sqrt (1 - X ^ 2)) ∧
      N / 2 * (2 * D / π * sqrt b * sqrt (1 - b) * phi y W) - Cb / 2 ≤ Vs - V X := by
    intro X hX
    obtain ⟨y, hy0, hy1, hye, hal⟩ := hP.deficit hX
    refine ⟨y, hy0, hy1, hye, ?_⟩
    have h1 := hP.deficit_ge hX hq₀ (by rw [← hγ]; exact hqq) hy0 hy1 hal hW hW0
      (by rw [← hγ, ← hp]; exact hWp) (by rw [← hγ, ← hp]; exact hWl)
    have h2 := mul_le_mul_of_nonneg_right hDq (pow_nonneg (sqrt_nonneg b) 3)
    have h3 := mul_le_mul_of_nonneg_left (show
      2 * D / π * sqrt b * sqrt (1 - b) * phi y W - C3 * sqrt b ^ 3 ≤
        Par.ustar D α b - Par.upot D α b (X ^ 2) by linarith) (show (0 : ℝ) ≤ N / 2 by positivity)
    simp only [hVs, hV]
    linarith
  have hVmax : ∀ X : ℝ, |X| ≤ 1 → V X ≤ Vs + Cb / 2 := by
    intro X hX
    rcases lt_or_ge (X ^ 2) b with h | h
    · obtain ⟨y, hy0, hy1, _, h1⟩ := hdef X h
      have h2 := phi_nonneg hW0 hW1 hy0 hy1
      have h3 : 0 ≤ (N : ℝ) / 2 * (2 * D / π * sqrt b * sqrt (1 - b) * phi y W) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (sqrt_nonneg _)) (sqrt_nonneg _)) h2)
      linarith
    · have h1 : X ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one X).2 hX
      have e : V X = Vs := by simp only [hV, hVs, hP.upot_eq h h1]
      linarith
  have hVmid : ∀ X : ℝ, |X| ≤ (A + A / p) / 2 → V X ≤ Vs - h₀ * R / 32 + Cb / 2 := by
    intro X hX
    have hXB : |X| < A / p := by linarith
    have hX2 : X ^ 2 < b := by
      rw [hb, ← sq_abs]
      exact pow_lt_pow_left₀ hXB (abs_nonneg _) two_ne_zero
    obtain ⟨y, hy0, hy1, hye, h1⟩ := hdef X hX2
    have hr0 : 0 < sqrt (1 - b) := sqrt_pos.2 (sub_pos.2 hb1)
    have hrX : sqrt (1 - b) ≤ sqrt (1 - X ^ 2) := sqrt_le_sqrt (by linarith)
    have hyb : y ≤ (1 + p) / 2 := by
      have h2 : y ≤ |X| / (A / p) := by
        rw [hye, hB, div_le_div_iff₀ (mul_pos (div_pos hA0 hp0) (hr0.trans_le hrX))
          (div_pos hA0 hp0)]
        have h3 := mul_le_mul_of_nonneg_left hrX
          (mul_nonneg (abs_nonneg X) (div_pos hA0 hp0).le)
        linarith
      refine h2.trans ?_
      rw [div_le_iff₀ (div_pos hA0 hp0)]
      have e : (1 + p) / 2 * (A / p) = (A + A / p) / 2 := by
        field_simp
        ring
      rwa [e]
    have hy12 : (1 + p) / 2 ≤ 1 := by linarith
    have h4 := phi_antitoneOn hW0 hW1 ⟨hy0, hy1⟩ ⟨by linarith, hy12⟩ hyb
    have h5 := phi_lower hW0 hWp hp1
    have hWp₀ : p₀ / 2 ≤ W := by
      have h6 := mul_le_mul hpp₀ (show (1 : ℝ) / 2 ≤ 1 - b by
        rw [hb]
        have := pow_le_pow_left₀ (div_pos hA0 hp0).le hBhalf 2
        linarith) (by norm_num) hp0.le
      linarith
    have h7 : h₀ ≤ phi y W := by
      refine le_trans ?_ (h5.trans h4)
      have h8 : sqrt (1 - Y ^ 2) ≤ sqrt (1 - ((3 + p) / 4) ^ 2) := by
        refine sqrt_le_sqrt ?_
        have := pow_le_pow_left₀ (show 0 ≤ (3 + p) / 4 by linarith)
          (show (3 + p) / 4 ≤ Y by rw [hY]; linarith) 2
        linarith
      rw [hh₀]
      refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hWp₀ h8 (sqrt_nonneg _) hW0.le)
        zero_le_two) (by linarith) (by linarith) (div_nonneg
        (mul_nonneg hW0.le (sqrt_nonneg _)) zero_le_two)
    have hDπ : 1 / 2 ≤ 2 * D / π := by
      rw [div_le_div_iff₀ two_pos hpi]
      linarith [pi_le_four]
    have hr2 : 1 / 2 ≤ sqrt (1 - b) := by
      rw [le_sqrt (by norm_num) (sub_pos.2 hb1).le]
      linarith [hP.b4]
    have hBα2 : α / 2 ≤ sqrt b := by
      rw [hB]
      linarith
    have h9 : α / 8 ≤ 2 * D / π * sqrt b * sqrt (1 - b) := by
      have h10 := mul_le_mul (mul_le_mul hDπ hBα2 (by linarith) (le_trans (by norm_num) hDπ)) hr2
        (by norm_num) (mul_nonneg (le_trans (by norm_num) hDπ) (sqrt_nonneg _))
      linarith
    have h11 : α / 8 * h₀ ≤ 2 * D / π * sqrt b * sqrt (1 - b) * phi y W :=
      mul_le_mul h9 h7 hh₀0.le (le_trans (by linarith) h9)
    have h12 := mul_le_mul_of_nonneg_left h11 (show (0 : ℝ) ≤ N / 2 by positivity)
    have h13 := mul_le_mul_of_nonneg_right hNα (show 0 ≤ h₀ / 16 by linarith)
    have e : (N : ℝ) / 2 * (α / 8 * h₀) = N * α * (h₀ / 16) := by ring
    linarith
  -- the deficit at the centre
  have hrate : rate d = 2 * d / π * Lg := rfl
  have hV0 : Vs - V 0 ≤ rate d * R + C4 := by
    have h1 := hP.deficit_zero_le
    rw [← hA] at h1
    set LD := log (cos (π / (4 * D)) / sin (π / (4 * D))) with hLD
    set u := π / (4 * D) with hu
    have hu1 : u ≤ π / (4 * d) :=
      div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
    have hu2 : π / (8 * d) ≤ u :=
      div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
    have hu0 : 0 < u := by positivity
    have hsuu : su ≤ sin u :=
      sin_le_sin_of_le_of_le_pi_div_two (by
        have : 0 ≤ π / (8 * d) := by positivity
        linarith) (by linarith [hu₀.2]) hu2
    have hsu' : 0 < sin u := hsu0.trans_le hsuu
    have hcu' : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hu₀.2]⟩
    have hdu : π / (4 * d) - u ≤ K1 / R := by
      have e : π / (4 * d) - u = π / (4 * d * D) * (D - d) := by
        rw [hu]
        field_simp
      have h2 : π / (4 * d * D) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_left hD1.le (show 0 ≤ 4 * d by linarith)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hDd)
      linarith
    have hLDup : LD ≤ Lg + K3 / R := by
      have h2 : LD - Lg = log (cos u / cos (π / (4 * d))) + log (sin (π / (4 * d)) / sin u) := by
        rw [hLD, hLg, log_div hcu'.ne' hsu'.ne', log_div hcu.ne' hp₀0.ne',
          log_div hcu'.ne' hcu.ne', log_div hp₀0.ne' hsu'.ne']
        ring
      have h3 : log (cos u / cos (π / (4 * d))) ≤
          (π / (4 * d) - u) * (1 / cos (π / (4 * d))) := by
        have h4 := log_le_sub_one_of_pos (div_pos hcu' hcu)
        have h5 := abs_cos_sub_cos_le u (π / (4 * d))
        rw [abs_sub_comm u, abs_of_nonneg (sub_nonneg.2 hu1)] at h5
        have h6 := (le_abs_self _).trans h5
        rw [div_sub_one hcu.ne'] at h4
        refine h4.trans ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right h6 hcu.le
      have h7 : log (sin (π / (4 * d)) / sin u) ≤ (π / (4 * d) - u) * (1 / su) := by
        have h4 := log_le_sub_one_of_pos (div_pos hp₀0 hsu')
        have h5 := abs_sin_sub_sin_le (π / (4 * d)) u
        rw [abs_of_nonneg (sub_nonneg.2 hu1)] at h5
        have h6 := (le_abs_self _).trans h5
        rw [div_sub_one hsu'.ne'] at h4
        rw [← hp₀] at h6 ⊢
        refine h4.trans ?_
        rw [mul_one_div]
        exact div_le_div₀ (sub_nonneg.2 hu1) h6 hsu0 hsuu
      have h8 := mul_le_mul_of_nonneg_right hdu
        (show 0 ≤ 1 / cos (π / (4 * d)) + 1 / su by positivity)
      have e : K1 / R * (1 / cos (π / (4 * d)) + 1 / su) = K3 / R := by rw [hK3]; ring
      linarith
    have hLD0 : 0 ≤ LD := by
      refine log_nonneg ?_
      rw [one_le_div hsu', ← sin_pi_div_two_sub]
      have h2 : π / (4 * d) ≤ π / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h2 : (N : ℝ) / 2 * (4 * D / π * (A * (1 + b)) * LD) ≤ 2 * L * LD * (1 + b) := by
      have h3 : (N : ℝ) * D * A ≤ π * L := by
        have h4 := mul_le_mul_of_nonneg_left hAα (mul_nonneg hN0.le hD0.le)
        have e : (N : ℝ) * D * α = π * L := by
          rw [mul_assoc, hDα]
          field_simp
        linarith
      have h5 := mul_le_mul_of_nonneg_right h3
        (show 0 ≤ 2 / π * (1 + b) * LD from
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) hLD0)
      have e1 : (N : ℝ) / 2 * (4 * D / π * (A * (1 + b)) * LD) =
          N * D * A * (2 / π * (1 + b) * LD) := by ring
      have e2 : π * L * (2 / π * (1 + b) * LD) = 2 * L * LD * (1 + b) := by
        field_simp
      linarith
    have h6 : 2 * L * LD ≤ rate d * R + (3 * Lg + d * K3 + 3 * K3) := by
      have h7 := mul_le_mul hLup hLDup hLD0
        (add_nonneg (div_nonneg (mul_nonneg hd0.le hR0.le) hpi.le) (by norm_num))
      have e : 2 * ((d * R / π + 3 / 2) * (Lg + K3 / R)) =
          rate d * R + 3 * Lg + 2 * d * K3 / π + 3 * K3 / R := by
        rw [hrate]
        field_simp
        ring
      have h8 : 2 * d * K3 / π ≤ d * K3 := by
        rw [div_le_iff₀ hpi]
        have := mul_le_mul_of_nonneg_left hpi2 (mul_nonneg hd0.le hK30)
        linarith
      have h9 : 3 * K3 / R ≤ 3 * K3 := div_le_self (by linarith) (by linarith)
      linarith
    have h10 : 2 * L * LD * b ≤ (d + 3) * (Lg + K3) * (2 / p₀ ^ 2) := by
      have h11 : b ≤ 1 / (p₀ ^ 2 * R) := by
        have h12 := pow_le_pow_left₀ (div_pos hA0 hp0).le (hBα.trans
          (div_le_div_of_nonneg_right hαs hp₀0.le)) 2
        rw [← hb, div_pow, div_pow, one_pow, hsR2, div_div, mul_comm] at h12
        exact h12
      have h13 : LD ≤ Lg + K3 := by
        have : K3 / R ≤ K3 := div_le_self hK30 (by linarith)
        linarith
      have h14 := mul_le_mul hLR h13 hLD0 (mul_nonneg (by linarith) hR0.le)
      have h15 := mul_le_mul (mul_le_mul_of_nonneg_left h14 zero_le_two) h11 hb0.le
        (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (by linarith) hR0.le)
          (add_nonneg hLg0 hK30)))
      have e : 2 * ((d + 3) * R * (Lg + K3)) * (1 / (p₀ ^ 2 * R)) =
          (d + 3) * (Lg + K3) * (2 / p₀ ^ 2) := by
        field_simp
      have e2 : 2 * L * LD * b = 2 * (L * LD) * b := by ring
      linarith
    have h16 : (N : ℝ) / 2 * (2 * sqrt b ^ 3) ≤ Cb := by
      have h17 : (1 : ℝ) / p₀ ^ 3 ≤ Cb := by
        rw [hCb]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hp₀0.le 3)
        have : 0 ≤ 8 * d / q₀ := by positivity
        rw [hC3]
        linarith
      have e : (N : ℝ) / 2 * (2 * sqrt b ^ 3) = N * sqrt b ^ 3 := by ring
      linarith
    have h18 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ N / 2 by positivity)
    have e : Vs - V 0 = N / 2 * (Par.ustar D α b - Par.upot D α b 0) := by
      simp only [hVs, hV, zero_pow two_ne_zero]
      ring
    have e2 : 2 * L * LD * (1 + b) = 2 * L * LD + 2 * L * LD * b := by ring
    rw [e, hC4]
    linarith
  -- the roots
  set r : ℕ → ℝ := fun i => sqrt (z i) with hr
  have hr2 : ∀ i < J, r i ^ 2 = z i := fun i hi => sq_sqrt (hb0.trans (hzmem i hi).1).le
  have hrB : ∀ i < J, A / p < r i ∧ r i < 1 := by
    intro i hi
    have h1 := hzmem i hi
    refine ⟨?_, ?_⟩
    · rw [← hB]
      exact sqrt_lt_sqrt hb0.le h1.1
    · calc r i < sqrt 1 := sqrt_lt_sqrt (hb0.trans h1.1).le h1.2
        _ = 1 := sqrt_one
  set U : Finset ℝ := insert (-lam) (((Finset.range M).image fun j : ℕ => -((j : ℝ) + 1)) ∪
    (Finset.range M).image fun j : ℕ => (j : ℝ) + 1 / 2) with hU
  have hUfacts : (-lam) ∉ (((Finset.range M).image fun j : ℕ => -((j : ℝ) + 1)) ∪
        (Finset.range M).image fun j : ℕ => (j : ℝ) + 1 / 2) ∧
      Disjoint ((Finset.range M).image fun j : ℕ => -((j : ℝ) + 1))
        ((Finset.range M).image fun j : ℕ => (j : ℝ) + 1 / 2) ∧
      Set.InjOn (fun j : ℕ => -((j : ℝ) + 1)) (Finset.range M) ∧
      Set.InjOn (fun j : ℕ => (j : ℝ) + 1 / 2) (Finset.range M) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_union, not_or, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨j, _, e⟩
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
      · rintro ⟨j, _, e⟩
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
    · rw [Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, _, e⟩ := Finset.mem_image.1 ha'
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    · intro a _ c _ e
      simpa using e
    · intro a _ c _ e
      simpa using e
  obtain ⟨u1, u2, u3, u4⟩ := hUfacts
  have hUsum : ∀ g : ℝ → ℝ, ∑ u ∈ U, g u = psum M lam g := by
    intro g
    rw [hU, Finset.sum_insert u1, Finset.sum_union u2, Finset.sum_image u3, Finset.sum_image u4,
      psum]
    ring
  have hUcard : U.card = 2 * M + 1 := by
    rw [hU, Finset.card_insert_of_notMem u1, Finset.card_union_of_disjoint u2,
      Finset.card_image_of_injOn u3, Finset.card_image_of_injOn u4, Finset.card_range]
    ring
  have hUmem : ∀ u ∈ U, u ≠ 0 ∧ u ∈ Set.Icc (-L) L ∧
      (u = -lam ∨ (∃ j < M, u = -(j + 1)) ∨ (∃ j < M, u = j + 1 / 2)) := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact ⟨neg_ne_zero.2 hlam0.ne', ⟨by rw [hL]; linarith, by linarith⟩, Or.inl rfl⟩
    rcases Finset.mem_union.1 hu with hu | hu <;>
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu <;>
      have hj := Finset.mem_range.1 hj <;>
      have h1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    all_goals have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    · exact ⟨neg_ne_zero.2 (by positivity), ⟨by rw [hL]; linarith, by linarith⟩,
        Or.inr (Or.inl ⟨j, hj, rfl⟩)⟩
    · exact ⟨by positivity, ⟨by linarith, by rw [hL]; linarith⟩, Or.inr (Or.inr ⟨j, hj, rfl⟩)⟩
  have hLδ2 : L * δ ≤ 1 / 2 := hLδ.le.trans hα2
  have hsinmono : StrictMonoOn (fun u => sin (δ * u)) (Set.Icc (-L) L) := by
    intro u hu v hv huv
    have h1 := delta_mul_mem hδ0.le hu
    have h2 := delta_mul_mem hδ0.le hv
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [h1.1]) (by linarith [h2.2])
      (mul_lt_mul_of_pos_left huv hδ0)
  have hsinA : ∀ u ∈ U, |sin (δ * u)| ≤ A := by
    intro u hu
    have h1 := abs_sin_delta_le hδ0.le hLδ2 (hUmem u hu).2.1
    rwa [hLδ, ← hA] at h1
  have hsin0 : ∀ u ∈ U, sin (δ * u) ≠ 0 := by
    intro u hu e
    have h1 := hsinmono.injOn (hUmem u hu).2.1 (⟨by linarith, hL0.le⟩ : (0 : ℝ) ∈ Set.Icc (-L) L)
    simp only [mul_zero, sin_zero] at h1
    exact (hUmem u hu).1 (h1 e)
  set I : Finset ℝ := U.image fun u => sin (δ * u) with hI
  set P : Finset ℝ := (Finset.range J).image r with hP'
  set Q : Finset ℝ := (Finset.range J).image (fun i => -r i) with hQ
  set S : Finset ℝ := I ∪ (P ∪ Q) with hS
  have iI : Set.InjOn (fun u => sin (δ * u)) U := by
    intro u hu v hv e
    exact hsinmono.injOn (hUmem u hu).2.1 (hUmem v hv).2.1 e
  have iP : Set.InjOn r (Finset.range J) := by
    intro i hi j hj e
    rw [Finset.coe_range] at hi hj
    have h1 : z i = z j := by rw [← hr2 i hi, ← hr2 j hj, e]
    exact hzmono.injOn hi hj h1
  have iQ : Set.InjOn (fun i => -r i) (Finset.range J) := fun i hi j hj e =>
    iP hi hj (neg_inj.1 e)
  have hr0 : ∀ i < J, 0 < r i := fun i hi => (div_pos hA0 hp0).trans (hrB i hi).1
  have dPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 ha'
    linarith [hr0 i (Finset.mem_range.1 hi), hr0 j (Finset.mem_range.1 hj)]
  have dI : Disjoint I (P ∪ Q) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    have h1 := abs_le.1 (hsinA u hu)
    rcases Finset.mem_union.1 ha' with h | h <;> obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h <;>
      have h2 := (hrB i (Finset.mem_range.1 hi)).1
    · linarith only [h1.2, h2, hBA, e]
    · linarith only [h1.1, h2, hBA, e]
  have hScard : S.card = N := by
    rw [hS, Finset.card_union_of_disjoint dI, Finset.card_union_of_disjoint dPQ, hI, hP', hQ,
      Finset.card_image_of_injOn iI, Finset.card_image_of_injOn iP,
      Finset.card_image_of_injOn iQ, hUcard, Finset.card_range, hJ]
    ring
  have hSin : Inside S := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      have h1 := abs_le.1 (hsinA u hu)
      have h2 : A < 1 := by linarith only [hAα, hα2]
      constructor <;> linarith only [h1.1, h1.2, h2]
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h <;>
      have h1 := hrB i (Finset.mem_range.1 hi) <;>
      have h2 := hr0 i (Finset.mem_range.1 hi)
    all_goals constructor <;> linarith only [h1.2, h2]
  have hprod : ∀ x : ℝ, prodDist S x =
      (∏ u ∈ U, |x - sin (δ * u)|) * ∏ i ∈ Finset.range J, |x ^ 2 - z i| := by
    intro x
    rw [prodDist, hS, Finset.prod_union dI, Finset.prod_union dPQ, hI, hP', hQ,
      Finset.prod_image iI, Finset.prod_image iP, Finset.prod_image iQ, ← Finset.prod_mul_distrib
      (s := Finset.range J)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← abs_mul, ← hr2 i (Finset.mem_range.1 hi)]
    congr 1
    ring
  have hlogprod : ∀ x : ℝ, (∀ u ∈ U, x - sin (δ * u) ≠ 0) → (∀ i < J, x ^ 2 ≠ z i) →
      0 < prodDist S x ∧ log (prodDist S x) =
        psum M lam (lg δ x) + ∑ i ∈ Finset.range J, log |x ^ 2 - z i| := by
    intro x h1 h2
    have a1 : ∀ u ∈ U, |x - sin (δ * u)| ≠ 0 := fun u hu => abs_ne_zero.2 (h1 u hu)
    have a2 : ∀ i ∈ Finset.range J, |x ^ 2 - z i| ≠ 0 := fun i hi =>
      abs_ne_zero.2 (sub_ne_zero.2 (h2 i (Finset.mem_range.1 hi)))
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne (prodDist_nonneg _ _) (Ne.symm ?_)
      rw [hprod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 a1) (Finset.prod_ne_zero_iff.2 a2)
    · rw [hprod, log_mul (Finset.prod_ne_zero_iff.2 a1) (Finset.prod_ne_zero_iff.2 a2),
        log_prod a1, log_prod a2, ← hUsum]
      rfl
  -- at the centre
  have h00 : ∀ u ∈ U, (0 : ℝ) - sin (δ * u) ≠ 0 := fun u hu => by
    rw [zero_sub, neg_ne_zero]
    exact hsin0 u hu
  have hz0 : ∀ i < J, (0 : ℝ) ^ 2 ≠ z i := fun i hi => by
    rw [zero_pow two_ne_zero]
    exact (hb0.trans (hzmem i hi).1).ne
  obtain ⟨hpos0, hlog0⟩ := hlogprod 0 h00 hz0
  have hcentre : Vs - (rate d * R + C4) - (log R / 2 + C5) ≤ log (prodDist S 0) := by
    have h1 := psum_lg_zero (M := M) (lam := lam) (L := L) (δ := δ) hL
      ⟨hlam0, hlam4.trans (by norm_num)⟩ hM1 hδ0 hLδ2
    rw [hLδ] at h1
    have h2 : Vo 0 ≤ ∑ i ∈ Finset.range J, log |(0 : ℝ) ^ 2 - z i| := by
      simp only [hVo]
      have e1 : ∫ y in b..1, log |0 - y| * sig N D α b y =
          ∫ y in b..1, log y * sig N D α b y := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [zero_sub, abs_neg, log_abs]
      have e2 : ∀ i ∈ Finset.range J, log |(0 : ℝ) ^ 2 - z i| = log (z i) := by
        intro i _
        rw [zero_pow two_ne_zero, zero_sub, abs_neg, log_abs]
      rw [e1, Finset.sum_congr rfl e2]
      exact hzlow
    have h3 := hVsplit 0
    rw [zero_pow two_ne_zero] at h3
    have h4 : log M ≤ log (d + 3) + log R := by
      rw [← log_mul (by linarith only [hd0]) hR0.ne']
      refine log_le_log (by linarith only [hM1']) (le_trans ?_ hLR)
      rw [hL]
      linarith only
    have h5 : (2 * (M : ℝ) + 1) * α ^ 2 ≤ 2 * d + 7 := by
      have h6 : α ^ 2 ≤ 1 / R := by
        have := pow_le_pow_left₀ hα0.le hαs 2
        rwa [div_pow, one_pow, hsR2] at this
      have h7 : 2 * (M : ℝ) + 1 ≤ (2 * d + 7) * R := by
        have e : 2 * (M : ℝ) + 1 = 2 * L := by rw [hL]; ring
        linarith only [e, hLR, hR4]
      have h8 := mul_le_mul h7 h6 (sq_nonneg _) (mul_nonneg (by linarith only [hd0]) hR0.le)
      have e2 : (2 * d + 7) * R * (1 / R) = 2 * d + 7 := by field_simp
      linarith only [h8, e2]
    rw [hlog0, hC5]
    linear_combination hV0 + h1 + h2 + h4 / 2 + h5 + h3
  -- everywhere
  have hany : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      prodDist S x = 0 ∨ log (prodDist S x) ≤ Vs + max E1 E2 := by
    intro x hx
    have hx1 : |x| ≤ 1 := abs_le.2 hx
    by_cases hne : (∀ u ∈ U, x - sin (δ * u) ≠ 0) ∧ (∀ i < J, x ^ 2 ≠ z i)
    swap
    · left
      rw [hprod]
      rw [not_and_or] at hne
      rcases hne with h | h
      · push Not at h
        obtain ⟨u, hu, e⟩ := h
        rw [Finset.prod_eq_zero hu (by rw [e, abs_zero]), zero_mul]
      · push Not at h
        obtain ⟨i, hi, e⟩ := h
        rw [Finset.prod_eq_zero (s := Finset.range J) (Finset.mem_range.2 hi)
          (by rw [e, sub_self, abs_zero]), mul_zero]
    right
    obtain ⟨_, hlog⟩ := hlogprod x hne.1 hne.2
    have hx2 : x ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one x).2 hx1⟩
    have ho := hzup (x ^ 2) hx2 hne.2
    have hVx : Vo (x ^ 2) = ∫ y in b..1, log |x ^ 2 - y| * sig N D α b y := by rw [hVo]
    rw [← hVx] at ho
    have hsp := hVsplit x
    have hne' : ∀ u : ℝ, u = -lam ∨ (∃ j < M, u = -(j + 1)) ∨ (∃ j < M, u = j + 1 / 2) →
        x - sin (δ * u) ≠ 0 := by
      intro u hu
      refine hne.1 u ?_
      rcases hu with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨j, Finset.mem_range.2 hj, rfl⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨j, Finset.mem_range.2 hj, rfl⟩))
    rcases le_total |x| ((A + A / p) / 2) with hmid | hout
    · have hδA : δ / 2 ≤ 2 * (A / p) := by
        have h1 : δ ≤ α := by
          rw [← hLδ]
          refine le_mul_of_one_le_left hδ0.le ?_
          rw [hL]
          linarith
        linarith
      have h1 := psum_lg_near (M := M) (lam := lam) (L := L) (δ := δ) (X := x) (B := A / p) hL
        ⟨hlam0.le, hlam4.trans (by norm_num)⟩ hM1 hδ0 hLδ2 (by linarith) hx1
        (by rw [hLδ, ← hA]; exact hBA.le) hδA hne'
      have h2 : log (4 * (A / p) / δ) ≤ Λc + log R := by
        rw [hΛc, ← log_mul (div_pos (by linarith) hp₀0).ne' hR0.ne']
        refine log_le_log (div_pos (mul_pos (by norm_num) (div_pos hA0 hp0)) hδ0) ?_
        rw [div_le_iff₀ hδ0]
        have h3 : α / p₀ = L / p₀ * δ := by rw [← hLδ]; ring
        have h4 : L / p₀ ≤ (d + 3) * R / p₀ := div_le_div_of_nonneg_right hLR hp₀0.le
        have h5 := mul_le_mul_of_nonneg_right h4 hδ0.le
        have e : 4 * (d + 3) / p₀ * R * δ = 4 * ((d + 3) * R / p₀ * δ) := by ring
        linarith
      have h6 := hVmid x hmid
      have h7 : 6 * log R ≤ h₀ * R / 32 := by
        have h8 := log_le_rpow_div hR0.le (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [← sqrt_eq_rpow] at h8
        have h9 : 12 * sqrt R ≤ h₀ * R / 32 := by
          rw [div_le_iff₀ hh₀0] at hsRh
          have h10 := mul_le_mul_of_nonneg_right hsRh hsR.le
          have e : sqrt R * h₀ * sqrt R = h₀ * R := by
            rw [mul_comm (sqrt R), mul_assoc, ← sq, hsR2]
          linarith
        linarith
      have h11 : E1 ≤ max E1 E2 := le_max_left _ _
      rw [hlog]
      rw [hE1] at h11 ⊢
      linarith only [h1, h2, h6, h7, h11, ho, hsp, hCb0]
    · have h1 := psum_lg_far (M := M) (lam := lam) (L := L) (δ := δ) (X := x) (κ := κ) hL
        ⟨hlam0.le, hlam4.trans (by norm_num)⟩ hM1 hδ0 hLδ2 hκ1 (by
          rw [hLδ, ← hA]
          refine le_trans ?_ hout
          have h2 : 1 / p₁ ≤ 1 / p := one_div_le_one_div_of_le hp0 hpp₁
          have h3 := mul_le_mul_of_nonneg_right h2 hA0.le
          have e1 : κ * A = (A + 1 / p₁ * A) / 2 := by rw [hκ]; ring
          have e2 : 1 / p * A = A / p := by ring
          linarith)
      have h4 := hVmax x hx1
      have h5 : E2 ≤ max E1 E2 := le_max_right _ _
      rw [hlog]
      rw [hE2] at h5 ⊢
      rw [← hΛ0] at h1
      linarith only [h1, h4, h5, ho, hsp, hCb0]
  -- the example
  have hgood : Good S (exp (-E) * exp (-(rate d * R)) / sqrt R) := by
    intro x hx
    rcases hany x hx with h | h
    · rw [h, mul_zero]
      exact hpos0.le
    rcases (prodDist_nonneg S x).lt_or_eq with hx0 | hx0
    swap
    · rw [← hx0, mul_zero]
      exact hpos0.le
    have hc : 0 < exp (-E) * exp (-(rate d * R)) / sqrt R :=
      div_pos (mul_pos (exp_pos _) (exp_pos _)) hsR
    rw [← log_le_log_iff (mul_pos hc hx0) hpos0, log_mul hc.ne' hx0.ne',
      log_div (mul_pos (exp_pos _) (exp_pos _)).ne' hsR.ne',
      log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp, log_sqrt hR0.le]
    rw [hE]
    linarith only [h, hcentre]
  -- the ladder
  set K := ⌈2 * d / π * R⌉₊ with hK
  have hK2M : K ≤ 2 * M := by
    refine Nat.ceil_le.2 ?_
    have e : 2 * d / π * R = 2 * (d * R / π) := by ring
    push_cast
    linarith
  obtain ⟨uk, huk⟩ : ∃ uk : ℕ → ℝ, uk = fun k : ℕ =>
      if k = 0 then -lam else if Odd k then (k : ℝ) / 2 else -((k : ℝ) / 2) := ⟨_, rfl⟩
  have hukU : ∀ k < K, uk k ∈ U ∧ (k ≠ 0 → |uk k| = k / 2) := by
    intro k hk
    have hk2 : k < 2 * M := hk.trans_le hK2M
    by_cases h0 : k = 0
    · refine ⟨?_, fun h => absurd h0 h⟩
      simp only [huk, h0, ite_true]
      exact Finset.mem_insert_self _ _
    have hkpos : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
    rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hodd : ¬Odd k := Nat.not_odd_iff_even.2 ⟨a, ha⟩
      have e : uk k = -((k : ℝ) / 2) := by simp only [huk, h0, hodd, ite_false]
      refine ⟨?_, fun _ => by rw [e, abs_neg, abs_of_nonneg hkpos]⟩
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨a - 1, Finset.mem_range.2 (by omega), ?_⟩))
      have h1 : a - 1 + 1 = a := by omega
      have h2 : ((a - 1 : ℕ) : ℝ) + 1 = a := by exact_mod_cast h1
      have h3 : (k : ℝ) = 2 * a := by exact_mod_cast (by omega : k = 2 * a)
      rw [e, h2, h3]
      ring
    · have hodd : Odd k := ⟨a, ha⟩
      have e : uk k = (k : ℝ) / 2 := by simp only [huk, h0, hodd, ite_true, ite_false]
      refine ⟨?_, fun _ => by rw [e, abs_of_nonneg hkpos]⟩
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨a, Finset.mem_range.2 (by omega), ?_⟩))
      have h3 : (k : ℝ) = 2 * a + 1 := by exact_mod_cast ha
      rw [e, h3]
      ring
  have harc : ∀ u ∈ U, (n : ℝ) * arcsin |sin (δ * u)| = R * |u| / L := by
    intro u hu
    have h1 := (hUmem u hu).2.1
    have h2 : |u| ≤ L := abs_le.2 h1
    have h3 : δ * |u| ≤ 1 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left h2 hδ0.le) ?_
      rwa [mul_comm]
    have h4 : 0 ≤ δ * |u| := mul_nonneg hδ0.le (abs_nonneg _)
    have h5 : |sin (δ * u)| = sin (δ * |u|) := by
      have h6 : 0 ≤ sin (δ * |u|) := sin_nonneg_of_nonneg_of_le_pi h4 (by linarith)
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h] at h6 ⊢
        exact abs_of_nonneg h6
      · have e : δ * u = -(δ * |u|) := by rw [abs_of_nonpos h]; ring
        rw [e, sin_neg, abs_neg, abs_of_nonneg h6]
    rw [h5, arcsin_sin (by linarith) (by linarith), hδ]
    field_simp
  have hladder : Ladder S n (2 * d / π) t₁ K := by
    refine ⟨fun k => sin (δ * uk k), ?_, ?_, ?_, ?_⟩
    · intro i hi j hj e
      have hi' : i < K := hi
      have hj' : j < K := hj
      have h1 := iI (hukU i hi').1 (hukU j hj').1 e
      by_cases hi0 : i = 0
      · by_cases hj0 : j = 0
        · rw [hi0, hj0]
        have h2 := (hukU j hj').2 hj0
        rw [← h1] at h2
        have e2 : uk i = -lam := by simp only [huk, hi0, ite_true]
        rw [e2, abs_neg, abs_of_pos hlam0] at h2
        have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj0
        linarith
      by_cases hj0 : j = 0
      · have h2 := (hukU i hi').2 hi0
        rw [h1] at h2
        have e2 : uk j = -lam := by simp only [huk, hj0, ite_true]
        rw [e2, abs_neg, abs_of_pos hlam0] at h2
        have : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi0
        linarith
      have h2 := (hukU i hi').2 hi0
      have h3 := (hukU j hj').2 hj0
      rw [h1, h3] at h2
      have h4 : (j : ℝ) = i := by linarith
      exact_mod_cast h4.symm
    · intro k hk
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨uk k, (hukU k hk).1, rfl⟩)
    · intro h0
      have e : uk 0 = -lam := by simp only [huk, ite_true]
      change (n : ℝ) * arcsin |sin (δ * uk 0)| < t₁
      rw [harc _ (hukU 0 h0).1, e, abs_neg, abs_of_pos hlam0, div_lt_iff₀ hL0]
      have h1 : lam ≤ d * t₁ / (2 * π) := hlamd
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : d * R ≤ π * L := by
        have h3 : d * R / π ≤ L := by rw [hL]; linarith
        rw [div_le_iff₀ hpi] at h3
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 hR0.le
      have h5 := mul_le_mul_of_nonneg_right h2 ht₁.le
      have h6 : 0 < π * (L * t₁) := mul_pos hpi (mul_pos hL0 ht₁)
      have h7 : π * (R * lam) < π * (t₁ * L) := by
        have e1 : R * (lam * (2 * π)) = 2 * (π * (R * lam)) := by ring
        have e2 : R * (d * t₁) = d * R * t₁ := by ring
        have e3 : π * L * t₁ = π * (L * t₁) := by ring
        have e4 : π * (t₁ * L) = π * (L * t₁) := by ring
        linarith only [h4, h5, h6, e1, e2, e3, e4]
      exact lt_of_mul_lt_mul_left h7 hpi.le
    · intro k hk1 hk
      have hk0 : k ≠ 0 := by omega
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      change (n : ℝ) * arcsin |sin (δ * uk k)| < k / (2 * d / π)
      rw [harc _ (hukU k hk).1, (hukU k hk).2 hk0, div_lt_div_iff₀ hL0 (by positivity)]
      have h1 : d * R < π * L := by
        have h2 : d * R / π < L := by rw [hL]; linarith
        rw [div_lt_iff₀ hpi] at h2
        linarith
      have h3 := mul_lt_mul_of_pos_left h1 (show 0 < (k : ℝ) / π from div_pos hkpos hpi)
      have e1 : R * (k / 2) * (2 * d / π) = k / π * (d * R) := by ring
      have e2 : (k : ℝ) / π * (π * L) = k * L := by field_simp
      linarith
  have hSn : S.card ≤ n := by
    rw [hScard]
    exact hNn
  have := example_of_le (n := n) hSn hSin hladder hgood
  have e : exp (-E) / 3 * exp (-(rate d * R)) / sqrt R =
      exp (-E) * exp (-(rate d * R)) / sqrt R / 3 := by ring
  rw [e]
  exact this

end ErdosSymmetricRootCounts
