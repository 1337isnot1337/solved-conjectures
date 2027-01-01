import Conjectures.ExcursionCoverage.Local

/-! # The lower estimate for fine windows, in the points model -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- Passage from scale `t * lm` to scale `t`, pointwise. -/
lemma scale_down {x d t q q1 lm : ℝ} (hx0 : 0 < x) (hl1 : 1 < lm)
    (hd : 0 < d) (hqd : 1 + d ≤ q1) (hq : q1 * q1 ≤ q) (ht : 0 < t) (k : ℕ) (s : Multiset ℝ)
    (h1 : (x + d) * (s.map J).sum < resid k (s.map J)) (h2 : lm * (t * q1) ≤ (s.map J).sum)
    (h3 : (s.map J).sum ≤ lm * (t * q1) * q1) (hc : (s.card : ℝ) < t * d) :
    evw x t (t * q) (resid k ((thin (√lm)⁻¹ s).map J)) ((thin (√lm)⁻¹ s).map J).sum = 1 := by
  have hl0 : 0 < lm := by linarith
  obtain ⟨X, hX0, hXc, hsum, -, hre⟩ := thin_J hl1 k s
  generalize resid k ((thin (√lm)⁻¹ s).map J) = R' at *
  generalize ((thin (√lm)⁻¹ s).map J).sum = T' at *
  generalize resid k (s.map J) = R at *
  generalize (s.map J).sum = S at *
  have hX : X ≤ lm * (t * d) := hXc.trans (by gcongr)
  refine ite_eq_left ⟨?_, ?_, ?_⟩
  · have e1 : d * (lm * t) ≤ d * S := by
      gcongr; refine le_trans ?_ h2
      have : t * 1 ≤ t * q1 := by gcongr; linarith
      rw [mul_one] at this; gcongr
    have e2 : 0 ≤ x * X := by positivity
    have e3 : lm * (x * T') < lm * R' := by
      have : lm * (x * T') = x * S - x * X := by rw [hsum]; ring
      rw [this]; linarith
    exact lt_of_mul_lt_mul_left e3 hl0.le
  · have e1 : lm * t ≤ lm * T' := by
      have : lm * (t * (1 + d)) ≤ lm * (t * q1) := by gcongr
      linarith
    exact le_of_mul_le_mul_left e1 hl0
  · have e1 : lm * T' ≤ lm * (t * q) := by
      calc _ ≤ S := by rw [hsum]; linarith
        _ ≤ lm * (t * (q1 * q1)) := by linarith
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_left e1 hl0

lemma local_lower {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) : ∃ c > 0, ∃ K : ℝ, 1 ≤ K ∧ ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ x ∈ Icc x0 x1, ∀ k : ℕ, k0 ≤ k →
      ∀ t : ℝ, K * k ^ 4 ≤ t → ENNReal.ofReal (c * (w x k / k)) ≤ Qw x k t (t * (1 + κ / k)) := by
  have h1' : (x1 + 1) / 2 < 1 := by linarith
  have h01' : x0 ≤ (x1 + 1) / 2 := by linarith
  obtain ⟨Λ, hΛ, c1, hc1, k0, hk0, hwide⟩ := wide_lower h0 h01' h1'
  obtain ⟨r, hr⟩ := w_ge h0 h01' h1'
  set D := max (4 / κ) (2 / (1 - x1)) with hD
  have h1x : 0 < 1 - x1 := by linarith
  have hDp : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hDκ : 1 / D ≤ κ / 4 := by
    rw [div_le_comm₀ hDp (by positivity), one_div_div]; exact le_max_left _ _
  have hDx : 1 / D ≤ (1 - x1) / 2 := by
    rw [div_le_comm₀ hDp (by positivity), one_div_div]; exact le_max_right _ _
  obtain ⟨C2, hC2, hsh⟩ := w_shift h0 h01' h1' (1 / D)
  obtain ⟨K, hK, htail⟩ := M_tail' (D := D) (c := 2 * Λ) (r := r) (ε := c1 / 2) hDp (by positivity)
    (by positivity)
  refine ⟨c1 / (2 * C2) / (8 * Λ / κ + 1), by positivity, K, hK, k0, hk0, fun x hx k hkk t ht => ?_⟩
  have hk : 1 ≤ k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have htk : (k : ℝ) ^ 4 ≤ t := le_trans (le_mul_of_one_le_left (by positivity) hK) ht
  have ht1 : 1 ≤ t := hk4.trans htk
  have htp : 0 < t := by linarith
  set t1 := κ / 4 / k with ht1d
  have ht1p : 0 < t1 := by positivity
  have ht14 : t1 ≤ 1 / 4 := (div_le_self (by positivity) hk1).trans (by linarith)
  set q1 := 1 + t1 with hq1d
  have hq1 : 1 < q1 := by linarith
  have hq0 : 0 < q1 := by linarith
  have hqq : q1 * q1 ≤ 1 + κ / k := by
    have : κ / k = 4 * t1 := by rw [ht1d]; field_simp
    rw [this, hq1d]; nlinarith
  set I := ⌈2 * Λ / t1⌉₊ with hI
  set d := 1 / D / k with hd
  have hdp : 0 < d := by positivity
  have hdt : d ≤ t1 := by rw [hd, ht1d]; gcongr
  have hdD : d ≤ 1 / D := div_le_self (by positivity) hk1
  have hyI : x + d ∈ Icc x0 ((x1 + 1) / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set tl := M (fun s => if t / (D * k) ≤ s.card ∧ ∀ u ∈ s, J u ≤ 2 * Λ * t then 1 else 0) with htl
  have e2 : t / (D * k) = t * d := by rw [hd]; field_simp
  -- one of the scales captures a given configuration
  have hpt : ∀ s : Multiset ℝ, evw (x + d) (2 * t) (Λ * (2 * t)) (resid k (s.map J)) (s.map J).sum ≤
      ∑ i ∈ Finset.range I, evw x t (t * (1 + κ / k)) (resid k ((thin (√(q1 ^ (i + 1)))⁻¹ s).map J))
        ((thin (√(q1 ^ (i + 1)))⁻¹ s).map J).sum +
      (if t / (D * k) ≤ s.card ∧ ∀ u ∈ s, J u ≤ 2 * Λ * t then 1 else 0) := by
    intro s
    by_cases h : (x + d) * (s.map J).sum < resid k (s.map J) ∧ 2 * t ≤ (s.map J).sum ∧
        (s.map J).sum ≤ Λ * (2 * t)
    swap
    · rw [evw, ite_eq_right h]; exact zero_le
    obtain ⟨g1, g2, g3⟩ := h
    rw [evw, ite_eq_left ⟨g1, g2, g3⟩, e2]
    by_cases hc : t * d ≤ s.card
    · refine le_trans (le_of_eq ?_) le_add_self
      exact (ite_eq_left ⟨hc, fun u hu => (J_le_sum hu).trans (g3.trans (by linarith))⟩).symm
    · push Not at hc
      refine le_trans ?_ le_self_add
      have htq : 0 < t * q1 := by positivity
      have hz : q1 ≤ (s.map J).sum / (t * q1) := by
        rw [le_div_iff₀ htq]; refine le_trans ?_ g2
        have : q1 * q1 ≤ 2 := by rw [hq1d]; nlinarith
        nlinarith
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (hq1.le.trans hz) hq1
      have hn0 : n ≠ 0 := by
        rintro rfl
        rw [zero_add, pow_one] at hn2; linarith
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hiI : i < I := by
        refine Nat.lt_ceil.2 (show (i : ℝ) < 2 * Λ / t1 from ?_)
        rw [lt_div_iff₀ ht1p]
        have h5 := one_add_mul_le_pow (a := t1) (by linarith) (i + 1)
        have h6 : (s.map J).sum / (t * q1) ≤ 2 * Λ := by
          rw [div_le_iff₀ htq]; refine g3.trans ?_
          have : 0 ≤ 2 * Λ * t * t1 := by positivity
          rw [hq1d]; linarith
        push_cast at h5
        have h7 : 1 + ((i : ℝ) + 1) * t1 ≤ 2 * Λ := h5.trans (hn1.trans h6)
        have h8 : (i : ℝ) * t1 = ((i : ℝ) + 1) * t1 - t1 := by ring
        clear_value t1
        rw [h8]
        exact lt_of_lt_of_le (by linarith) h7
      have hl1 : 1 < q1 ^ (i + 1) := one_lt_pow₀ hq1 (by omega)
      rw [le_div_iff₀ htq] at hn1
      rw [div_lt_iff₀ htq] at hn2
      have := scale_down hx'.1 hl1 hdp (by linarith) hqq htp k s g1 hn1
        (hn2.le.trans (le_of_eq (by rw [pow_succ]; ring))) hc
      rw [← this]
      exact Finset.single_le_sum (f := fun i : ℕ => evw x t (t * (1 + κ / k))
        (resid k ((thin (√(q1 ^ (i + 1)))⁻¹ s).map J)) ((thin (√(q1 ^ (i + 1)))⁻¹ s).map J).sum)
        (fun _ _ => zero_le) (Finset.mem_range.2 hiI)
  have hm := mm_resid k (meas_evw x t (t * (1 + κ / k)))
  have hthin : ∀ i : ℕ, M (fun s => evw x t (t * (1 + κ / k))
      (resid k ((thin (√(q1 ^ (i + 1)))⁻¹ s).map J)) ((thin (√(q1 ^ (i + 1)))⁻¹ s).map J).sum) =
      Qw x k t (t * (1 + κ / k)) := by
    intro i
    have hl1 : 1 < q1 ^ (i + 1) := one_lt_pow₀ hq1 (by omega)
    have hsl1 : 1 < √(q1 ^ (i + 1)) := by rw [Real.lt_sqrt (by norm_num)]; simpa using hl1
    exact M_thin ⟨by positivity, inv_lt_one_of_one_lt₀ hsl1⟩ hm
      (ite_eq_right (by simp; intro _ h; linarith))
  have hmain : ENNReal.ofReal (c1 * w (x + d) k) ≤ I * Qw x k t (t * (1 + κ / k)) + tl := by
    refine (hwide (x + d) hyI k hkk (2 * t) (by linarith)).trans ?_
    rw [Qw]
    refine (M_mono fun s _ => hpt s).trans ?_
    have hms : Mm fun s => ∑ i ∈ Finset.range I, evw x t (t * (1 + κ / k))
        (resid k ((thin (√(q1 ^ (i + 1)))⁻¹ s).map J)) ((thin (√(q1 ^ (i + 1)))⁻¹ s).map J).sum :=
      fun q => Finset.measurable_sum _ fun i _ => mm_thin _ hm q
    rw [M_add hms, M_sum _ fun i => mm_thin _ hm, Finset.sum_congr rfl fun i _ => hthin i]
    simp [htl]
  have hwy : 0 < w (x + d) k := by rw [w]; positivity
  have hwx : 0 < w x k := by rw [w]; positivity
  have htl2 : tl ≤ ENNReal.ofReal (c1 / 2 * w (x + d) k) := by
    refine (htail k hk t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact (hr (x + d) hyI k hk).trans (div_le_self hwy.le hk1)
  have h6 : ENNReal.ofReal (c1 / 2 * w (x + d) k) ≤ I * Qw x k t (t * (1 + κ / k)) := by
    have h7 : ENNReal.ofReal (c1 * w (x + d) k) =
        ENNReal.ofReal (c1 / 2 * w (x + d) k) + ENNReal.ofReal (c1 / 2 * w (x + d) k) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [h7] at hmain
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
      (hmain.trans (add_le_add_right htl2 _))
  have h8 := hsh x ⟨hx.1, by linarith [hx.2]⟩ (x + d) hyI k hk (by
    rw [show x - (x + d) = -d by ring, abs_neg, abs_of_pos hdp])
  have hI0 : 0 < 2 * Λ / t1 := by positivity
  have hIp : (0 : ℝ) < I := hI0.trans_le (Nat.le_ceil _)
  have hIle : (I : ℝ) ≤ (8 * Λ / κ + 1) * k := by
    have h9 : (I : ℝ) ≤ 2 * Λ / t1 + 1 := (Nat.ceil_lt_add_one hI0.le).le
    have h10 : 2 * Λ / t1 = 8 * Λ / κ * k := by rw [ht1d]; field_simp; norm_num
    rw [h10] at h9
    refine h9.trans ?_
    rw [add_mul, one_mul]; linarith
  have hIe : (I : ℝ≥0∞) ≠ 0 := by
    have : I ≠ 0 := by rintro h; rw [h] at hIp; simp at hIp
    exact_mod_cast this
  refine (ENNReal.mul_le_mul_iff_right hIe (ENNReal.natCast_ne_top I)).1 (le_trans ?_ h6)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hIp.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hP : 0 < 8 * Λ / κ + 1 := by positivity
  calc _ ≤ (8 * Λ / κ + 1) * k * (c1 / (2 * C2) / (8 * Λ / κ + 1) * (C2 * w (x + d) k / k)) := by
        gcongr
    _ = _ := by field_simp

end ExcursionCoverage
