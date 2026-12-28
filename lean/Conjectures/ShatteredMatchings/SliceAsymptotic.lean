import Conjectures.ShatteredMatchings.SliceCross
import Conjectures.ShatteredMatchings.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The upper bound for families of sets of half the size
-/

namespace ShatteredMatchings

open Finset Filter

/-- The constant `c_r` of Theorem 7. -/
noncomputable def cSlice (r : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, max (t ^ (r - 1)) (1 - t ^ (r - 1))

lemma continuous_sliceFun (q : ℕ) : Continuous fun t : ℝ => max (t ^ q) (1 - t ^ q) := by
  fun_prop

/-- The closed form of `c_r`. -/
theorem cSlice_eq {r : ℕ} (hr : 2 ≤ r) :
    cSlice r = 1 / r + (1 - 1 / r) * (2 : ℝ) ^ (-(1 / ((r : ℝ) - 1))) := by
  obtain ⟨q, hq, rfl⟩ : ∃ q, 1 ≤ q ∧ r = q + 1 := ⟨r - 1, by omega, by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show ((q + 1 : ℕ) : ℝ) - 1 = q by push_cast; ring, cSlice, Nat.add_sub_cancel]
  set s : ℝ := (2 : ℝ) ^ (-(1 / (q : ℝ))) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (neg_nonpos.2 (by positivity))
  have hsq : s ^ q = 1 / 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, neg_mul, one_div_mul_cancel hq0.ne',
      Real.rpow_neg_one, one_div]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => max (t ^ q) (1 - t ^ q))
      MeasureTheory.volume a b := fun a b => (continuous_sliceFun q).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s 1)]
  have h1 : ∫ t in (0 : ℝ)..s, max (t ^ q) (1 - t ^ q) = ∫ t in (0 : ℝ)..s, (1 - t ^ q) := by
    refine intervalIntegral.integral_congr fun t ht => max_eq_right ?_
    rw [Set.uIcc_of_le hs0.le] at ht
    have := pow_le_pow_left₀ ht.1 ht.2 q
    linarith
  have h2 : ∫ t in s..1, max (t ^ q) (1 - t ^ q) = ∫ t in s..1, t ^ q := by
    refine intervalIntegral.integral_congr fun t ht => max_eq_left ?_
    rw [Set.uIcc_of_le hs1] at ht
    have := pow_le_pow_left₀ hs0.le ht.1 q
    linarith
  rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow q).intervalIntegrable _ _), integral_pow, integral_pow,
    intervalIntegral.integral_const, pow_succ s, hsq]
  push_cast
  field_simp
  simp
  ring

/-- For `r = 2` the constant is `3 / 4`. -/
theorem cSlice_two : cSlice 2 = 3 / 4 := by
  rw [cSlice_eq le_rfl]
  norm_num [Real.rpow_neg_one]

lemma cSlice_mem (r : ℕ) : 0 ≤ cSlice r ∧ cSlice r ≤ 1 := by
  have h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ t ^ (r - 1) ∧ t ^ (r - 1) ≤ 1 := fun t ht =>
    ⟨pow_nonneg ht.1 _, pow_le_one₀ ht.1 ht.2⟩
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun t ht => le_max_of_le_left (h t ht).1
  · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      ((continuous_sliceFun (r - 1)).intervalIntegrable 0 1)
      (intervalIntegrable_const (c := (1 : ℝ)))
      fun t ht => max_le (h t ht).2 (by linarith [(h t ht).1])
    simpa [cSlice] using this

lemma pow_sub_pow_le {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1) (q : ℕ) :
    x ^ q - y ^ q ≤ q * (x - y) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : 0 ≤ x ^ q - y ^ q := sub_nonneg.2 (pow_le_pow_left₀ hy hxy q)
    have h2 : y ^ q ≤ 1 := pow_le_one₀ hy (hxy.trans hx)
    have h3 : x ^ (q + 1) - y ^ (q + 1) = x * (x ^ q - y ^ q) + y ^ q * (x - y) := by ring
    rw [h3]; push_cast
    nlinarith

/-- A lower Riemann sum for `c_r`. -/
lemma cSlice_sub_le {r L : ℕ} (hr : 1 ≤ r) [NeZero L] :
    cSlice r - r / L ≤ (∑ v : Fin L, max (qRest r L v) (qMin r L v)) / L := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  set f : ℝ → ℝ := fun t => max (t ^ q) (1 - t ^ q) with hf
  have hfc : Continuous f := continuous_sliceFun q
  have hsplit : cSlice (q + 1) = ∑ i ∈ range L, ∫ t in ((i : ℕ) / L : ℝ)..((i + 1 : ℕ) / L), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => ((i : ℝ) / L))
      fun i _ => hfc.intervalIntegrable _ _]
    simp [cSlice, hf, hL.ne']
  have hpiece : ∀ i ∈ range L, ∫ t in ((i : ℕ) / L : ℝ)..((i + 1 : ℕ) / L), f t ≤
      (max (qRest (q + 1) L (L - 1 - i : ℕ)) (qMin (q + 1) L (L - 1 - i : ℕ)) +
        (q + 1 : ℕ) / L) / L := by
    intro i hi
    have hi' : i + 1 ≤ L := mem_range.1 hi
    have hiL : ((i : ℝ) + 1) / L ≤ 1 := by
      rw [div_le_one hL]; exact_mod_cast hi'
    have h0 : (0 : ℝ) ≤ i / L := by positivity
    have hle : (i / L : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / L := by
      push_cast; gcongr; linarith
    have e1 : qRest (q + 1) L (L - 1 - i : ℕ) = 1 - (((i : ℝ) + 1) / L) ^ q := by
      rw [qRest, Nat.add_sub_cancel, Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast; ring_nf
    have e2 : qMin (q + 1) L (L - 1 - i : ℕ) = ((i : ℝ) / L) ^ q := by
      rw [qMin, Nat.add_sub_cancel, show L - 1 - i + 1 = L - i by omega, Nat.cast_sub (by omega)]
      ring_nf
    have hlip := pow_sub_pow_le h0 (by push_cast at hle; exact hle) hiL q
    have hstep : ((i : ℝ) + 1) / L - i / L = 1 / L := by ring
    rw [hstep] at hlip
    have hql : (q : ℝ) * (1 / L) ≤ ((q + 1 : ℕ) : ℝ) / L := by
      rw [mul_one_div]; push_cast; gcongr; linarith
    have hbound : ∀ t ∈ Set.Icc ((i : ℝ) / L) (((i + 1 : ℕ) : ℝ) / L), f t ≤
        max (1 - (((i : ℝ) + 1) / L) ^ q) (((i : ℝ) / L) ^ q) + (q + 1 : ℕ) / L := by
      intro t ht
      have ht0 : 0 ≤ t := h0.trans ht.1
      have ht2 : t ≤ ((i : ℝ) + 1) / L := by simpa using ht.2
      have a1 := pow_le_pow_left₀ h0 ht.1 q
      have a2 := pow_le_pow_left₀ ht0 ht2 q
      refine max_le ?_ ?_
      · have := le_max_right (1 - (((i : ℝ) + 1) / L) ^ q) (((i : ℝ) / L) ^ q)
        linarith
      · have := le_max_left (1 - (((i : ℝ) + 1) / L) ^ q) (((i : ℝ) / L) ^ q)
        linarith
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
      (hfc.intervalIntegrable _ _) intervalIntegrable_const hbound
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, e1, e2, smul_eq_mul]
    push_cast
    rw [hstep]; ring
  have hsum := sum_le_sum hpiece
  rw [← hsplit, ← sum_div, sum_add_distrib,
    sum_range_reflect (fun v => max (qRest (q + 1) L v) (qMin (q + 1) L v)) L,
    ← Fin.sum_univ_eq_sum_range (fun v => max (qRest (q + 1) L v) (qMin (q + 1) L v)) L] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  have : (∑ v : Fin L, max (qRest (q + 1) L v) (qMin (q + 1) L v) +
      L * (((q + 1 : ℕ) : ℝ) / L)) / L =
      (∑ v : Fin L, max (qRest (q + 1) L v) (qMin (q + 1) L v)) / L + ((q + 1 : ℕ) : ℝ) / L := by
    field_simp
  linarith

lemma eventually_exists_m {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : ∀ᶠ n : ℕ in atTop,
    ∃ m : ℕ, 3 ≤ m ∧ n * Real.log n + 12 * (m : ℝ) ^ 2 + 1 ≤ c * n * m := by
  have h1 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h2 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (c ^ 2 / 192) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.def (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
    tendsto_natCast_atTop_atTop.eventually h2, eventually_ge_atTop 1] with n h1 h2 h3
  have h3' : (1 : ℝ) ≤ n := by exact_mod_cast h3
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at h2
  set l := Real.log n
  have hlc : 1 ≤ l / c := by rw [le_div_iff₀ hc]; linarith
  refine ⟨⌈3 * (l / c)⌉₊, ?_, ?_⟩
  · have := Nat.le_ceil (3 * (l / c))
    exact_mod_cast (by linarith : (3 : ℝ) ≤ ⌈3 * (l / c)⌉₊)
  · have hm1 := Nat.le_ceil (3 * (l / c))
    have hm2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (l / c))).le
    set m : ℝ := (⌈3 * (l / c)⌉₊ : ℝ)
    have hm3 : m ≤ 4 * (l / c) := by linarith
    have a1 : 3 * (n * l) ≤ c * n * m := by
      calc 3 * (n * l) = c * n * (3 * (l / c)) := by field_simp
        _ ≤ _ := by gcongr
    have a2 : 12 * m ^ 2 ≤ n * l := by
      calc 12 * m ^ 2 ≤ 12 * (4 * (l / c)) ^ 2 := by gcongr
        _ = 192 / c ^ 2 * l * l := by field_simp; ring
        _ ≤ 192 / c ^ 2 * (c ^ 2 / 192 * n) * l := by gcongr
        _ = n * l := by field_simp
    have a3 : 1 ≤ n * l := by nlinarith
    linarith

/-- The upper bound of Theorem 7. -/
theorem eventually_kSlice_le_cSlice {r : ℕ} (hr : 2 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (kSlice r n : ℝ) ≤ (1 / (r * (1 + cSlice r)) + η) * n := by
  obtain ⟨hc0, hc1⟩ := cSlice_mem r
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  set c := cSlice r with hc
  -- the parameters
  set ε : ℝ := min 1 (η / 10) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεη : ε ≤ η / 10 := min_le_right _ _
  set L : ℕ := ⌈(16 * r + 4 * (1 + r * η)) / η⌉₊ + r with hLdef
  have hL1 : (16 * r + 4 * (1 + r * η)) / η ≤ L := by
    rw [hLdef]; push_cast
    linarith [Nat.le_ceil ((16 * r + 4 * (1 + r * η)) / η)]
  have hLr : (r : ℝ) ≤ L := by
    rw [hLdef]; push_cast; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hL0 : (0 : ℝ) < L := by linarith
  have : NeZero L := ⟨by rintro h; rw [h] at hL0; simp at hL0⟩
  rw [div_le_iff₀ hη] at hL1
  have hrL : r / L ≤ (1 : ℝ) := by rw [div_le_one hL0]; exact hLr
  have hLη1 : 16 * r / L ≤ η := by
    rw [div_le_iff₀ hL0]; nlinarith [mul_pos hr0 hη]
  have hLη2 : 4 * (1 + r * η) / L ≤ η := by
    rw [div_le_iff₀ hL0]; nlinarith [mul_pos hr0 hη]
  have hrate : 0 < rate r L ε := by rw [rate]; positivity
  have hrate1 : rate r L ε ≤ 1 := by
    rw [rate, div_le_one (by positivity)]
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
    have h2 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul h2 h3 zero_le_one (by positivity)]
  have hκ0 : 0 < 1 / (1 + c) := by positivity
  have hκ1 : 1 / (1 + c) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hκ2 : 1 / 2 ≤ 1 / (1 + c) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hκc : 1 / (1 + c) * (1 + c) = 1 := one_div_mul_cancel (by linarith)
  set κ := 1 / (1 + c) with hκ
  have hκr : 1 / (r * (1 + c)) = κ / r := by rw [hκ]; field_simp
  rw [hκr]
  filter_upwards [eventually_exists_m (c := rate r L ε / 2) (by positivity) (by linarith),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8 * (L : ℝ) ^ 2 / rate r L ε)),
    eventually_ge_atTop 1] with n ⟨m, hm, hmn⟩ hn2 hn1 he
  have hne : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  set k := ⌈(κ / r + η) * n⌉₊ with hk
  have hk0 : 0 < k := Nat.ceil_pos.2 (by positivity)
  have hk1 := Nat.le_ceil ((κ / r + η) * n)
  have hk2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (κ / r + η) * n)
  rw [← hk] at hk1 hk2
  have hK : (κ + r * η) * n ≤ ((r * k : ℕ) : ℝ) := by
    push_cast
    calc (κ + r * η) * n = r * ((κ / r + η) * n) := by field_simp
      _ ≤ _ := by gcongr
  have hrη : 2 * η ≤ r * η := by gcongr
  have hS0 : 0 ≤ 1 + (c - r / L) := by linarith
  obtain ⟨col, hcol⟩ := exists_crossing_columns_slice (X := Fin n) (r := r) (k := k) (L := L)
    (m := m) (ε := ε) (g := rate r L ε / 2 * n) (S := c - r / L) hr hε0 hε1
    (by
      rw [Fintype.card_fin]
      have h1 : 4 * r / L ≤ η := by
        refine le_trans ?_ hLη1
        gcongr; linarith
      calc (1 + 3 * ε + 4 * r / L) * n ≤ (2 * (κ + r * η)) * n := by gcongr; linarith
        _ ≤ _ := by linarith)
    (by
      rw [Fintype.card_fin]
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hK hS0)
      have h1 : (2 * r + 2 * r ^ 2) / L ≤ r * η / 4 := by
        calc (2 * r + 2 * r ^ 2) / L ≤ (4 * (r : ℝ) ^ 2) / L := by gcongr; nlinarith
          _ = (r : ℝ) * (16 * r / L) / 4 := by ring
          _ ≤ r * η / 4 := by gcongr
      have h2 : (κ + r * η) * (r / L) ≤ r * η / 4 := by
        calc (κ + r * η) * (r / L) ≤ (1 + r * η) * (r / L) := by gcongr
          _ = (r : ℝ) * (4 * (1 + r * η) / L) / 4 := by ring
          _ ≤ r * η / 4 := by gcongr
      have h3 : 1 + 5 * ε + (2 * r + 2 * r ^ 2) / L < (κ + r * η) * (1 + (c - r / L)) := by
        have h4 : (κ + r * η) * (1 + (c - r / L)) =
            κ * (1 + c) + r * η * (1 + c) - (κ + r * η) * (r / L) := by ring
        have h5 : r * η ≤ r * η * (1 + c) := le_mul_of_one_le_right (by positivity) (by linarith)
        rw [h4, hκc]
        linarith
      calc _ < (κ + r * η) * (1 + (c - r / L)) * n := by gcongr
        _ = _ := by ring)
    (cSlice_sub_le (by omega))
    (by
      rw [Fintype.card_fin]
      have h1 : 4 * (L : ℝ) ^ 2 ≤ Real.exp (rate r L ε / 2 * n) := by
        have h2 := Real.add_one_le_exp (rate r L ε / 2 * n)
        rw [div_le_iff₀ hrate] at hn2
        linarith
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]; congr 1; ring)
    hm (by rw [Fintype.card_fin]; exact hmn)
  have h : kSlice r n + 1 ≤ k := kSlice_lt (by omega) hk0
    (not_guarantee_slice_of_columns (by rw [Fintype.card_fin]; obtain ⟨h, rfl⟩ := he; omega)
      (by omega) col hcol)
  have h' : (kSlice r n : ℝ) + 1 ≤ k := by exact_mod_cast h
  linarith

end ShatteredMatchings
