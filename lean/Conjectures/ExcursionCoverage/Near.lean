import Conjectures.ExcursionCoverage.TwoTimes

/-! # Failures at two nearby times -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

lemma w_anti {x : ℝ} (hI : 0 ≤ rate x) {k l : ℕ} (hk : 1 ≤ k) (h : k ≤ l) : w x l ≤ w x k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  refine (w_add_le hk).trans (mul_le_of_le_one_right (w_pos x hk).le (Real.exp_le_one_iff.2 ?_))
  have : 0 ≤ j * rate x := by positivity
  linarith

/-- Lowering the rank costs at most the shorter pieces. -/
lemma Rn_le_add {ω : ℕ → ℤ} {i k : ℕ} (hik : i ≤ k) (n : ℕ) :
    (Rn ω i n : ℝ) ≤ Rn ω k n + ((k : ℝ) - i) * (n / (i + 1)) := by
  have h := resid_le_resid_add hik ((pieces ω n).map fun a : ℕ => (a : ℝ)) (by
    intro a ha; obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha; positivity)
  rw [resid_cast, resid_cast] at h
  have e : ((pieces ω n).map fun a : ℕ => (a : ℝ)).sum = n := by
    rw [← Nat.cast_multiset_sum, pieces_sum]
  rw [e] at h; exact h

set_option maxHeartbeats 800000 in
/-- Display (12): nearby times. -/
lemma near_pair {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∃ C > 0, ∃ c > 0, ∃ K : ℝ, 1 ≤ K ∧
    ∀ k l n m : ℕ, 1 ≤ k → 1 ≤ l → K * k ^ 5 ≤ n → K * l ^ 5 ≤ m → n ≤ m → x * m < 2 * n →
      W (Ev k n (x * n) ∩ Ev l m (x * m)) ≤ ENNReal.ofReal
        (C * w x (min k l) * Real.exp (-(c * (|(k : ℝ) - l| + (min k l : ℕ) * Real.log (m / n))))) := by
  have h0' : 0 < x / 2 := by positivity
  have hx2 : (1 + x) / 2 < 1 := by linarith
  have h01 : x / 2 ≤ (1 + x) / 2 := by linarith
  obtain ⟨C1, hC1, K, hK, hup⟩ := one_upper h0' h01 hx2
  obtain ⟨c3, C3, hc3, -, hr⟩ := rate_sub h0' h01 hx2
  have hI2 := rate_pos h0' (by linarith : x / 2 < 1)
  have hI := rate_pos h0 h1
  set η := x / 64 with hη
  have hη0 : 0 < η := by positivity
  set θ := (1 - x) * x / 4 with hθ
  have h1x : 0 < 1 - x := by linarith
  have hθ0 : 0 < θ := by positivity
  have hxI : x ∈ Icc (x / 2) ((1 + x) / 2) := ⟨by linarith, by linarith⟩
  set c := min (min (rate x / (1 + 1 / η)) (rate x)) (min (c3 * θ / 2) (rate (x / 2) * η / 4)) with hc
  have hc0 : 0 < c := by positivity
  have hca : c * (1 + 1 / η) ≤ rate x := by
    rw [← le_div_iff₀ (by positivity)]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hcb : c ≤ rate x := (min_le_left _ _).trans (min_le_right _ _)
  have hcc : 2 * c ≤ c3 * θ := by
    have : c ≤ c3 * θ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hcd : 2 * c ≤ rate (x / 2) * η / 2 := by
    have : c ≤ rate (x / 2) * η / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨C1 * Real.exp (2 * c / η) + C1 + C1 * C1, by positivity, c, hc0, K, hK,
    fun k l n m hk hl hn hm hnm hxm => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hkp : (0 : ℝ) < k := by linarith
  have hmp : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hnp : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hnmr : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have h45 : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 5 := fun q hq =>
    pow_le_pow_right₀ (by exact_mod_cast hq) (by norm_num)
  have hn4 : K * k ^ 4 ≤ n := le_trans (by gcongr 1; exact h45 k hk) hn
  have hm4 : K * l ^ 4 ≤ m := le_trans (by gcongr 1; exact h45 l hl) hm
  set r := min k l with hrdef
  have hr1 : 1 ≤ r := le_min hk hl
  have hwr := w_pos x hr1
  have hwk := w_pos x hk
  have hwkr : w x k ≤ w x r := w_anti hI.le hr1 (min_le_left _ _)
  set Δ := |(k : ℝ) - l| with hΔ
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  set h := ((m - n : ℕ) : ℝ) with hh
  have hhe : h = m - n := by rw [hh, Nat.cast_sub hnm]
  have hh0 : 0 ≤ h := by rw [hhe]; linarith
  set d := k * h / n with hd
  have hd0 : 0 ≤ d := by positivity
  set z := (r : ℝ) * Real.log (m / n) with hz
  have hlog0 : 0 ≤ Real.log ((m : ℝ) / n) := Real.log_nonneg ((one_le_div hnp).2 hnmr)
  have hzd : z ≤ d := by
    have h2 : Real.log ((m : ℝ) / n) ≤ m / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : (r : ℝ) ≤ k := by exact_mod_cast min_le_left k l
    calc z ≤ k * (m / n - 1) := by rw [hz]; gcongr
      _ = d := by rw [hd, hhe]; field_simp
  have hz0 : 0 ≤ z := by positivity
  by_cases hcase : η * d ≤ Δ ∨ d ≤ 2 / η
  · -- the larger of the two ranks alone suffices
    have hmax : W (Ev k n (x * n) ∩ Ev l m (x * m)) ≤ ENNReal.ofReal (C1 * w x (max k l)) := by
      rcases le_total k l with hkl | hkl
      · rw [max_eq_right hkl]
        exact (measure_mono inter_subset_right).trans (hup x hxI l hl m hm4)
      · rw [max_eq_left hkl]
        exact (measure_mono inter_subset_left).trans (hup x hxI k hk n hn4)
    refine hmax.trans (ENNReal.ofReal_le_ofReal ?_)
    have hmaxr : w x (max k l) ≤ w x r * Real.exp (-(Δ * rate x)) := by
      have e : max k l = r + (max k l - min k l) := by rw [hrdef]; omega
      have e2 : ((max k l - min k l : ℕ) : ℝ) = Δ := by
        rw [Nat.cast_sub (by omega), hΔ]
        rcases le_total k l with hkl | hkl
        · have : (k : ℝ) ≤ l := by exact_mod_cast hkl
          rw [max_eq_right hkl, min_eq_left hkl, abs_sub_comm, abs_of_nonneg (by linarith)]
        · have : (l : ℝ) ≤ k := by exact_mod_cast hkl
          rw [max_eq_left hkl, min_eq_right hkl, abs_of_nonneg (by linarith)]
      rw [← e2]; conv_lhs => rw [e]
      exact w_add_le hr1
    have hexp : c * (Δ + z) ≤ 2 * c / η + Δ * rate x := by
      rcases hcase with h2 | h2
      · have h3 : z ≤ Δ / η := hzd.trans (by rw [le_div_iff₀ hη0]; linarith)
        have h4 : 0 ≤ 2 * c / η := by positivity
        have h5 : c * (Δ + z) ≤ c * (1 + 1 / η) * Δ := by
          calc _ ≤ c * (Δ + Δ / η) := by gcongr
            _ = _ := by ring
        have h6 : c * (1 + 1 / η) * Δ ≤ rate x * Δ := by gcongr
        linarith
      · have h3 : c * z ≤ c * (2 / η) := by gcongr; exact hzd.trans h2
        have h4 : c * Δ ≤ rate x * Δ := by gcongr
        have h5 : c * (2 / η) = 2 * c / η := by ring
        linarith
    calc _ ≤ C1 * (w x r * (Real.exp (2 * c / η) * Real.exp (-(c * (Δ + z))))) := by
          gcongr
          refine hmaxr.trans ?_
          rw [← Real.exp_add]; gcongr; linarith
      _ = C1 * Real.exp (2 * c / η) * w x r * Real.exp (-(c * (Δ + z))) := by ring
      _ ≤ _ := by
          have : 0 ≤ C1 + C1 * C1 := by positivity
          gcongr; linarith
  · push Not at hcase
    obtain ⟨hc1, hc2⟩ := hcase
    have hηd : 2 < η * d := by rw [div_lt_iff₀ hη0] at hc2; linarith
    have hdk : η * d ≤ k / 32 := by
      have h2 : x * h ≤ 2 * n := by
        have := mul_nonneg h0.le hnp.le
        rw [hhe, mul_sub]; linarith
      rw [hd, hη, show x / 64 * (k * h / n) = k / 64 * (x * h) / n by ring, div_le_iff₀ hnp]
      have : (k : ℝ) / 64 * (x * h) ≤ k / 64 * (2 * n) := by gcongr
      linarith
    set j := ⌊η * d⌋₊ with hj
    have hj1 : (j : ℝ) ≤ η * d := Nat.floor_le (by positivity)
    have hj2 : η * d / 2 ≤ j := by
      have := Nat.lt_floor_add_one (η * d); rw [← hj] at this; linarith
    have hjp : 1 ≤ j := by
      have : (0 : ℝ) < j := by linarith
      exact_mod_cast this
    obtain ⟨hab1, hab2⟩ := abs_le.1 (le_refl Δ)
    have hlk : (k : ℝ) * (15 / 16) ≤ l - j := by linarith
    have hljk : j + 1 ≤ l := by
      have : (j : ℝ) < l := by linarith
      have : j < l := by exact_mod_cast this
      omega
    obtain ⟨i, rfl⟩ : ∃ i, l = i + j + 1 := ⟨l - (j + 1), by omega⟩
    have hi1 : (k : ℝ) / 2 ≤ (i : ℝ) + 1 := by push_cast at hlk; linarith
    have hhn : h = d * n / k := by rw [hd]; field_simp
    have hθh : θ * h + x * h / 4 ≤ x * h / 2 := by
      have h2 : θ ≤ x / 4 := by
        have := mul_le_of_le_one_left h0.le (show 1 - x ≤ 1 by linarith)
        rw [hθ]; linarith
      have : θ * h ≤ x / 4 * h := by gcongr
      linarith
    have hsub : Ev i n (x * n + θ * h + x * h / 4) ⊆ Ev k n (x * n + θ * h) := by
      rcases le_total i k with hik | hik
      · intro ω hω
        have h2 : x * n + θ * h + x * h / 4 < (Rn ω i n : ℝ) := hω
        have h3 := Rn_le_add (ω := ω) hik n
        have h4 : ((k : ℝ) - i) * (n / (i + 1)) ≤ x * h / 4 := by
          have h5 : (k : ℝ) - i ≤ 5 / 2 * (η * d) := by push_cast at hab2 hc1; linarith
          have h6 : (n : ℝ) / (i + 1) ≤ n / (k / 2) := by gcongr
          have h7 : (i : ℝ) ≤ k := by exact_mod_cast hik
          calc _ ≤ 5 / 2 * (η * d) * (n / (k / 2)) := by gcongr
            _ = 5 * η * h := by rw [hhn]; field_simp
            _ ≤ _ := by
                have : 0 ≤ x * h := by positivity
                rw [hη]; linarith
        change x * n + θ * h < (Rn ω k n : ℝ)
        linarith
      · have h2 : 0 ≤ x * h / 4 := by positivity
        exact Ev_mono hik le_rfl (by linarith)
    have hre := restart (k := k) (i := i) (j := j) hnm (α := x * n) (β := x * m)
      (γ := x * n + θ * h + x * h / 4) (by
        have : x * (m : ℝ) = x * n + x * h := by rw [hhe]; ring
        have : 0 ≤ x * h := by positivity
        linarith)
    -- the failure at `n` with a higher threshold
    set y := x + θ * h / n with hy
    have hyx : x ≤ y := by rw [hy]; have : 0 ≤ θ * h / n := by positivity
                           linarith
    have hyI : y ∈ Icc (x / 2) ((1 + x) / 2) := by
      refine ⟨by linarith, ?_⟩
      have h2 : x * h ≤ 2 * n := by
        have := mul_nonneg h0.le hnp.le
        rw [hhe, mul_sub]; linarith
      have : θ * h / n ≤ (1 - x) / 2 := by
        rw [div_le_iff₀ hnp, hθ]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 - x) / 4)
        linarith
      rw [hy]; linarith
    have b1 : W (Ev k n (x * n) ∩ Ev i n (x * n + θ * h + x * h / 4)) ≤
        ENNReal.ofReal (C1 * (w x k * Real.exp (-(2 * c * d)))) := by
      refine (measure_mono (inter_subset_right.trans hsub)).trans ?_
      have h2 := hup y hyI k hk n hn4
      rw [show y * n = x * n + θ * h by rw [hy]; field_simp] at h2
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      have h3 := (hr x hxI y hyI hyx).1
      rw [w, w, mul_assoc, ← Real.exp_add]
      gcongr
      have h4 : c3 * (y - x) * k = c3 * θ * d := by rw [hy, hd]; field_simp; ring
      have h5 := mul_le_mul_of_nonneg_right h3 hkp.le
      have h6 : 2 * c * d ≤ c3 * θ * d := by gcongr
      linarith
    have hjh : K * (j : ℝ) ^ 4 ≤ (m - n : ℕ) := by
      have h2 : (j : ℝ) ≤ k := by linarith
      have h3 : K * (k : ℝ) ^ 4 * k ≤ d * n := by
        have h4 : 1 ≤ d := by
          have h5 : η ≤ 1 := by rw [hη]; linarith
          have h6 : η * d ≤ 1 * d := mul_le_mul_of_nonneg_right h5 hd0
          linarith
        calc _ = K * k ^ 5 := by ring
          _ ≤ n := hn
          _ ≤ _ := le_mul_of_one_le_left hnp.le h4
      calc _ ≤ K * (k : ℝ) ^ 4 := by gcongr
        _ ≤ d * n / k := by rw [le_div_iff₀ hkp]; exact h3
        _ = _ := by rw [← hhn]
    have b2 : W (Ev j (m - n) (x * m - (x * n + θ * h + x * h / 4))) ≤
        ENNReal.ofReal (C1 * Real.exp (-(2 * c * d))) := by
      have h2 : x * (m : ℝ) = x * n + x * h := by rw [hhe]; ring
      refine (measure_mono (Ev_mono le_rfl le_rfl (a' := x / 2 * (m - n : ℕ)) ?_)).trans
        ((hup (x / 2) ⟨le_rfl, h01⟩ j hjp (m - n) hjh).trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [← hh]; linarith
      · gcongr
        refine (w_le_exp hjp).trans (Real.exp_le_exp.2 ?_)
        have h3 : 2 * c * d ≤ rate (x / 2) * η / 2 * d := by gcongr
        have h4 : rate (x / 2) * (η * d / 2) ≤ rate (x / 2) * j := by gcongr
        linarith
    refine hre.trans ((add_le_add b1 (mul_le_mul' (hup x hxI k hk n hn4) b2)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : Real.exp (-(2 * c * d)) ≤ Real.exp (-(c * (Δ + z))) := by
      refine Real.exp_le_exp.2 ?_
      have h6 : Δ ≤ d := by
        have : η * d ≤ 1 * d := by gcongr; rw [hη]; linarith
        linarith
      have : c * (Δ + z) ≤ c * (d + d) := by gcongr
      linarith
    calc _ = (C1 + C1 * C1) * w x k * Real.exp (-(2 * c * d)) := by ring
      _ ≤ (C1 + C1 * C1) * w x r * Real.exp (-(c * (Δ + z))) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ C1 * Real.exp (2 * c / η) := by positivity
          gcongr; linarith

end ExcursionCoverage
