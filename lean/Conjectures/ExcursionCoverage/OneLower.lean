import Conjectures.ExcursionCoverage.OneTime

/-! # The uniform one-time estimate, lower bound -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

lemma even_sum_g {s : Multiset ℝ} : Even (s.map g).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons]; exact (even_two_mul _).add ih

/-- From the points model to the exact lengths, pointwise. -/
lemma pt_lower {y n t d : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (hdt : 10 * d ≤ t) {k : ℕ} {s : Multiset ℝ} (hs : ∀ u ∈ s, u ∈ Ioo (0 : ℝ) 1)
    (hc : (s.card : ℝ) < n * d)
    (h1 : n * (1 - t + 2 * d) / (2 / Real.pi) ≤ (s.map J).sum)
    (h2 : (s.map J).sum ≤ n * (1 - t + 2 * d) / (2 / Real.pi) * (1 + t / 2))
    (h3 : y * (s.map J).sum < resid k (s.map J)) :
    n * (1 - t) ≤ ((s.map g).sum : ℕ) ∧ ((s.map g).sum : ℕ) ≤ n ∧
      (y - t) * ((s.map g).sum : ℕ) < (resid k (s.map g) : ℕ) := by
  obtain ⟨c1, c2⟩ := two_div_pi
  obtain ⟨g1, g2⟩ := g_J hs k
  generalize 2 / Real.pi = c at *
  rw [abs_le] at g1 g2
  have hc0 : 0 < c := by linarith
  have hn0 : 0 < n := by linarith
  rw [div_le_iff₀ hc0] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0] at h2
  have hcard : (0 : ℝ) ≤ s.card := by positivity
  have hnd : 0 < n * d := hcard.trans_lt hc
  have hnt : n * (10 * d) ≤ n * t := by gcongr
  have hntt : n * d * t ≤ n * d * (1 / 2) := by gcongr
  have hntp : 0 < n * t := by positivity
  have hntq : n * t * t ≤ n * t * (1 / 2) := by gcongr
  have a1 : n * (1 - t) ≤ ((s.map g).sum : ℕ) := by linarith
  refine ⟨a1, ?_, ?_⟩
  · have : 0 ≤ n * t * t := by positivity
    nlinarith
  · have e1 : c * (y * (s.map J).sum) < c * resid k (s.map J) := by gcongr
    have e2 : y * (((s.map g).sum : ℕ) - 2 * (s.card : ℝ)) ≤ y * (c * (s.map J).sum) :=
      mul_le_mul_of_nonneg_left (by linarith) hy0
    have e3 : y * (2 * (s.card : ℝ)) ≤ 1 * (2 * s.card) := by gcongr
    have e4 : t * (n * (1 - t)) ≤ t * ((s.map g).sum : ℕ) := mul_le_mul_of_nonneg_left a1 ht.le
    nlinarith

set_option maxHeartbeats 800000 in
lemma one_lower_large {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ c > 0, ∃ K : ℝ, 1 ≤ K ∧ ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ x ∈ Icc x0 x1, ∀ k : ℕ, k0 ≤ k → ∀ n : ℕ,
      K * k ^ 4 ≤ n → ENNReal.ofReal (c * w x k) ≤ W (Ev k n (x * n)) := by
  set κ := (1 - x1) / 12 with hκ
  have hx0 : 0 < 1 - x1 := by linarith
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 12 := by rw [hκ]; linarith
  have h1' : (x1 + 1) / 2 < 1 := by linarith
  have h01' : x0 ≤ (x1 + 1) / 2 := by linarith
  obtain ⟨c1, hc1, K1, hK1, k0, hk0, hloc⟩ := local_lower h0 h01' h1' (κ := κ / 2) (by positivity)
    (by linarith)
  obtain ⟨r, hr⟩ := w_ge h0 h01' h1'
  obtain ⟨C2, hC2, hsh⟩ := w_shift h0 h01' h1' (3 * κ)
  set D := 10 / κ with hD
  have hDp : 0 < D := by positivity
  obtain ⟨K2, hK2, htail⟩ := M_tail' (D := D) (c := 4) (r := r) (ε := c1 / 2) hDp (by norm_num)
    (by positivity)
  refine ⟨c1 / (8 * κ * C2), by positivity, max (max (2 * K1) K2) (1 / κ),
    le_trans hK2 ((le_max_right _ _).trans (le_max_left _ _)), k0, hk0, fun x hx k hkk n hn => ?_⟩
  have hk : 1 ≤ k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hnK1 : 2 * K1 * k ^ 4 ≤ n := le_trans (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)) hn
  have hnK2 : K2 * k ^ 4 ≤ n := le_trans (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)) hn
  have hnκ : 1 / κ * k ≤ n := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hn)
    gcongr; exact le_self_pow₀ hk1 (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have hnp : (0 : ℝ) < n := by linarith
  set t := κ / k with ht
  have htp : 0 < t := by positivity
  have htκ : t ≤ κ := div_le_self hκ0.le hk1
  have ht1 : t ≤ 1 / 2 := by linarith
  have hnt : 1 ≤ n * t := by
    rw [ht, mul_div_assoc', le_div_iff₀ hkp]
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ0] at hnκ; linarith
  set d := 1 / D / k with hd
  have hdt : 10 * d = t := by rw [hd, hD, ht]; field_simp
  have hd0 : 0 < d := by positivity
  set A := (Finset.Icc ⌈(n : ℝ) * (1 - t)⌉₊ n).filter Even with hA
  have hhalf : (n : ℝ) / 2 ≤ n * (1 - t) := by nlinarith
  have hnt0 : 0 ≤ (n : ℝ) * (1 - t) := by linarith
  have hAm : ∀ m ∈ A, Even m ∧ 1 ≤ m ∧ (n : ℝ) * (1 - t) ≤ m ∧ m ≤ n := by
    intro m hm
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hm
    obtain ⟨h4, h5⟩ := Finset.mem_Icc.1 h2
    have h6 := Nat.ceil_le.1 h4
    refine ⟨h3, ?_, h6, h5⟩
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hAc : (A.card : ℝ) ≤ 2 * (n * t) := by
    have h2 : A.card ≤ n + 1 - ⌈(n : ℝ) * (1 - t)⌉₊ := by
      rw [← Nat.card_Icc]; exact Finset.card_filter_le _ _
    have h3 : ⌈(n : ℝ) * (1 - t)⌉₊ ≤ n + 1 := by
      refine (Nat.ceil_le.2 ?_).trans (Nat.le_succ n)
      nlinarith
    have h4 : (A.card : ℝ) ≤ (n + 1 - ⌈(n : ℝ) * (1 - t)⌉₊ : ℕ) := by exact_mod_cast h2
    rw [Nat.cast_sub h3] at h4
    have := Nat.le_ceil ((n : ℝ) * (1 - t))
    push_cast at h4; linarith
  have hsum := sum_times (x + 2 * t) k A fun m hm => ⟨(hAm m hm).1, (hAm m hm).2.1⟩
  have hupper : ∑ m ∈ A, ENNReal.ofReal (1 / m) * W (Ev k m ((x + 2 * t) * m)) ≤
      ENNReal.ofReal (4 * t) * W (Ev k n (x * n)) := by
    calc _ ≤ ∑ m ∈ A, ENNReal.ofReal (2 / n) * W (Ev k n (x * n)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨-, a1, a2, a3⟩ := hAm m hm
          have a5 : (0 : ℝ) < m := by exact_mod_cast a1
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (measure_mono ?_)
          · rw [div_le_div_iff₀ a5 hnp]; linarith
          · refine Ev_mono le_rfl a3 ?_
            calc x * n ≤ (x + 2 * t) * (n * (1 - t)) := by
                  have : 0 ≤ n * t * (2 - x - 2 * t) :=
                    mul_nonneg (by positivity) (by linarith [hx'.2])
                  nlinarith
              _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by linarith [hx'.1])
      _ = ENNReal.ofReal (A.card * (2 / n)) * W (Ev k n (x * n)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          calc (A.card : ℝ) * (2 / n) ≤ 2 * (n * t) * (2 / n) :=
                mul_le_mul_of_nonneg_right hAc (by positivity)
            _ = _ := by field_simp; norm_num
  set a := (n : ℝ) * (1 - t + 2 * d) / (2 / Real.pi) with ha
  obtain ⟨c1', c2'⟩ := two_div_pi
  have hae : (n : ℝ) / 2 ≤ a := by
    rw [ha, le_div_iff₀ (by linarith)]
    have h3 : (n : ℝ) / 2 * (2 / Real.pi) ≤ n / 2 * 1 := by gcongr
    have : 0 ≤ (n : ℝ) * d := by positivity
    linarith
  have hae2 : a * (1 + t / 2) ≤ 4 * n := by
    have h3 : a ≤ 2 * n := by
      rw [ha, div_le_iff₀ (by linarith)]
      have : (n : ℝ) * (1 - t + 2 * d) ≤ n * 1 := by gcongr; linarith
      nlinarith
    nlinarith
  have hyI : x + 3 * t ∈ Icc x0 ((x1 + 1) / 2) := ⟨by linarith [hx.1], by rw [hκ] at htκ; linarith [hx.2]⟩
  have hwx : 0 < w x k := by rw [w]; positivity
  have hwy : 0 < w (x + 3 * t) k := by rw [w]; positivity
  have hb : ∀ s : Multiset ℝ, (∀ u ∈ s, u ∈ Ioo (0 : ℝ) 1) →
      evw (x + 3 * t) a (a * (1 + κ / 2 / k)) (resid k (s.map J)) (s.map J).sum ≤
      (if (s.map g).sum ∈ A ∧ (x + 2 * t) * ((s.map g).sum : ℕ) < (resid k (s.map g) : ℕ) then (1 : ℝ≥0∞)
        else 0) +
      (if (n : ℝ) / (D * k) ≤ s.card ∧ ∀ u ∈ s, J u ≤ 4 * n then (1 : ℝ≥0∞) else 0) := by
    intro s hs
    rw [show (n : ℝ) / (D * k) = n * d by rw [hd]; field_simp,
      show κ / 2 / k = t / 2 by rw [ht]; ring]
    by_cases h : (x + 3 * t) * (s.map J).sum < resid k (s.map J) ∧ a ≤ (s.map J).sum ∧
        (s.map J).sum ≤ a * (1 + t / 2)
    swap
    · rw [evw, ite_eq_right h]; exact zero_le
    rw [evw, ite_eq_left h]
    by_cases hc : (n : ℝ) * d ≤ s.card
    · refine le_trans (le_of_eq ?_) le_add_self
      exact (ite_eq_left ⟨hc, fun u hu => (J_le_sum hu).trans (h.2.2.trans hae2)⟩).symm
    · push Not at hc
      refine le_trans (le_of_eq ?_) le_self_add
      have hy1 : x + 3 * t ≤ 1 := by linarith [hyI.2]
      obtain ⟨b1, b2, b3⟩ := pt_lower (y := x + 3 * t) (by linarith [hx'.1]) hy1 hn1 htp ht1 hdt.le hs hc
        h.2.1 h.2.2 h.1
      refine (ite_eq_left ⟨?_, ?_⟩).symm
      · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 b1, by exact_mod_cast b2⟩, even_sum_g⟩
      · rw [show x + 2 * t = x + 3 * t - t by ring]; exact b3
  have hlow := (hloc _ hyI k hkk a (by linarith)).trans (M_mono hb)
  rw [M_add (by
    classical
    exact mm_g fun s => if s.sum ∈ A ∧ (x + 2 * t) * (s.sum : ℕ) < (resid k s : ℕ) then 1 else 0)] at hlow
  have h6 : ENNReal.ofReal (c1 / 2 * (w (x + 3 * t) k / k)) ≤
      ENNReal.ofReal (4 * t) * W (Ev k n (x * n)) := by
    refine le_trans ?_ hupper
    rw [hsum]
    have h7 : ENNReal.ofReal (c1 * (w (x + 3 * t) k / k)) =
        ENNReal.ofReal (c1 / 2 * (w (x + 3 * t) k / k)) + ENNReal.ofReal (c1 / 2 * (w (x + 3 * t) k / k)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [h7] at hlow
    have h8 := (htail k hk n hnK2).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hr _ hyI k hk) (by positivity)))
    refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (hlow.trans ((add_le_add_right h8 _).trans
      (le_of_eq ?_)))
    congr 2
  have h5 := hsh x ⟨hx.1, by linarith [hx.2]⟩ _ hyI k hk (by
    rw [show x - (x + 3 * t) = -(3 * t) by ring, abs_neg, abs_of_pos (by positivity), ht]
    exact le_of_eq (by ring))
  calc _ ≤ ENNReal.ofReal (1 / (4 * t)) * ENNReal.ofReal (c1 / 2 * (w (x + 3 * t) k / k)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ c1 / (8 * κ * C2) * (C2 * w (x + 3 * t) k) := by gcongr
          _ = _ := by generalize w (x + 3 * t) k = z; rw [ht]; field_simp; ring
    _ ≤ ENNReal.ofReal (1 / (4 * t)) * (ENNReal.ofReal (4 * t) * W (Ev k n (x * n))) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity)]; simp

/-- **Estimate (7), lower bound.** -/
lemma one_lower {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ c > 0, ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ Icc x0 x1, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      K * k ^ 4 ≤ n → ENNReal.ofReal (c * w x k) ≤ W (Ev k n (x * n)) := by
  obtain ⟨c, hc, K, hK, k0, hk0, h⟩ := one_lower_large h0 h01 h1
  obtain ⟨r, hr⟩ := w_ge h0 h01 h1
  have hk0p : (1 : ℝ) ≤ k0 := by exact_mod_cast hk0
  have he : Real.exp (-(r * k0)) ≤ 1 ∨ 1 ≤ Real.exp (-(r * k0)) := le_total _ _
  refine ⟨c * min 1 (Real.exp (-(r * k0))), by positivity, K * k0 ^ 4,
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hk0p), fun x hx k hk n hn => ?_⟩
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hwx : 0 < w x k := by rw [w]; positivity
  rcases le_total k0 k with hkk | hkk
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h x hx k hkk n (le_trans ?_ hn))
    · gcongr; exact mul_le_of_le_one_right hc.le (min_le_left _ _)
    · gcongr; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hk0p)
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((h x hx k0 le_rfl n (le_trans ?_ hn)).trans
      (measure_mono (Ev_mono hkk le_rfl le_rfl)))
    · have h2 : w x k ≤ 1 := by
        rw [w]
        have h3 : (√(k : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk1)
        have h4 : Real.exp (-(k * rate x)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := rate_pos hx'.1 hx'.2
          have : 0 ≤ k * rate x := by positivity
          linarith)
        exact (mul_le_of_le_one_right (by positivity) h4).trans h3
      have hw0 : 0 < w x k0 := by rw [w]; positivity
      have h5 := (hr x hx k0 hk0).trans (div_le_self hw0.le hk0p)
      calc _ ≤ c * min 1 (Real.exp (-(r * k0))) * 1 := by gcongr
        _ ≤ c * Real.exp (-(r * k0)) := by rw [mul_one]; gcongr; exact min_le_right _ _
        _ ≤ _ := by gcongr
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk1)

end ExcursionCoverage
