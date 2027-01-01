import Conjectures.ExcursionCoverage.LocalLower

/-! # The uniform one-time estimate

Estimate (7) of the written proof: `P(R_k(n) > x n)` is comparable with `w x k`. It is proved here
for all ranks `k ≥ 1` with `K k⁴ ≤ n`, which contains every range `k ≤ C₀ log² n`. -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- The event that the uncovered length exceeds `a`. -/
def Ev (k n : ℕ) (a : ℝ) : Set (ℕ → ℤ) := {ω | a < (Rn ω k n : ℝ)}

lemma dep_Ev (k n : ℕ) (a : ℝ) : Dep n (Ev k n a) :=
  dep_pieces n fun s => a < ((resid k s : ℕ) : ℝ)

lemma meas_Ev (k n : ℕ) (a : ℝ) : MeasurableSet (Ev k n a) := (dep_Ev k n a).measurableSet

lemma Ev_mono {k k' n n' : ℕ} {a a' : ℝ} (hk : k' ≤ k) (hn : n ≤ n') (ha : a' ≤ a) :
    Ev k n a ⊆ Ev k' n' a' := fun ω h => by
  have h1 : Rn ω k n ≤ Rn ω k' n' := (Rn_anti hk n).trans (Rn_mono k' hn)
  have h2 : (Rn ω k n : ℝ) ≤ Rn ω k' n' := by exact_mod_cast h1
  exact lt_of_le_of_lt ha (lt_of_lt_of_le (show a < (Rn ω k n : ℝ) from h) h2)

lemma mm_g (Ψ : Multiset ℕ → ℝ≥0∞) : Mm fun s : Multiset ℝ => Ψ (s.map g) := fun q => by
  simp only [map_ms]
  exact (mm_nat Ψ q).comp (Measurable.of_eval fun i => measurable_g.comp (measurable_pi_apply i))

open Classical in
/-- The one-time events at the times of a finite set, in the points model. -/
lemma sum_times (x : ℝ) (k : ℕ) (A : Finset ℕ) (hA : ∀ m ∈ A, Even m ∧ 1 ≤ m) :
    ∑ m ∈ A, ENNReal.ofReal (1 / m) * W (Ev k m (x * m)) =
      M fun s => if (s.map g).sum ∈ A ∧ x * ((s.map g).sum : ℕ) < (resid k (s.map g) : ℕ) then 1 else 0 := by
  have h1 : ∀ m ∈ A, ENNReal.ofReal (1 / m) * W (Ev k m (x * m)) =
      M fun s => if (s.map g).sum = m then (if x * m < (resid k (s.map g) : ℕ) then 1 else 0) else 0 := by
    intro m hm
    have h2 : W (Ev k m (x * m)) = Pr m fun s => if x * m < (resid k s : ℕ) then 1 else 0 := by
      rw [Pr, ← lintegral_indicator_one (meas_Ev k m _)]
      exact lintegral_congr fun ω => by simp only [indicator_apply, Ev, mem_ofPred_eq, Rn, Pi.one_apply]
    have hmp : (0 : ℝ) < m := by exact_mod_cast (hA m hm).2
    rw [h2, Pr_eq_M (hA m hm).1 (hA m hm).2 _ fun s => by rw [resid_zero_cons], ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hmp.ne']
    simp
  rw [Finset.sum_congr rfl h1, ← M_sum]
  · congr 1; ext s
    rw [Finset.sum_ite_eq]
    by_cases h : (s.map g).sum ∈ A
    · simp [h]
    · simp [h]
  · exact fun m => mm_g fun s => if s.sum = m then (if x * m < (resid k s : ℕ) then 1 else 0) else 0

/-- The comparison of the exact lengths with their leading terms. -/
lemma g_J {s : Multiset ℝ} (hs : ∀ u ∈ s, u ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    |((s.map g).sum : ℝ) - 2 / Real.pi * (s.map J).sum| ≤ 2 * s.card ∧
      |((resid k (s.map g) : ℕ) : ℝ) - 2 / Real.pi * resid k (s.map J)| ≤ 2 * s.card := by
  have hc : 0 < 2 / Real.pi := by positivity
  constructor
  · rw [Nat.cast_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_left]
    clear * - hs
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      have h1 := abs_le.1 (g_near (hs a (by simp)))
      have h2 := abs_le.1 (ih fun u hu => hs u (by simp [hu]))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Function.comp]
      simp only [Function.comp] at h2
      push_cast
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have e : ((resid k (s.map g) : ℕ) : ℝ) = resid k (s.map fun u => (g u : ℝ)) := by
      rw [← resid_cast, Multiset.map_map]; rfl
    rw [e, ← resid_map_mul hc k s J fun u _ => J_nonneg u]
    have h1 := resid_map_le k s (fun u => (g u : ℝ)) (fun u => 2 / Real.pi * J u) (e := 2) (by norm_num)
      (fun u _ => by positivity) fun u hu => by linarith [(abs_le.1 (g_near (hs u hu))).2]
    have h2 := resid_map_le k s (fun u => 2 / Real.pi * J u) (fun u => (g u : ℝ)) (e := 2) (by norm_num)
      (fun u _ => mul_nonneg hc.le (J_nonneg u)) fun u hu => by linarith [(abs_le.1 (g_near (hs u hu))).1]
    rw [abs_le]; constructor <;> linarith

lemma two_div_pi : 1 / 2 ≤ 2 / Real.pi ∧ 2 / Real.pi ≤ 1 := by
  have h1 := Real.pi_gt_three; have h2 := Real.pi_le_four
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_le_one (by positivity)]; linarith

/-- From the exact lengths to the points model, pointwise. -/
lemma pt_upper {x n t d : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1)
    (hdt : 8 * d ≤ t) {k : ℕ} {s : Multiset ℝ} (hs : ∀ u ∈ s, u ∈ Ioo (0 : ℝ) 1)
    (h1 : n ≤ ((s.map g).sum : ℕ)) (h2 : ((s.map g).sum : ℕ) ≤ n * (1 + t))
    (h3 : x * ((s.map g).sum : ℕ) < (resid k (s.map g) : ℕ)) :
    1 ≤ evw (x - t) (n * (1 - 2 * d) / (2 / Real.pi)) (n * (1 - 2 * d) / (2 / Real.pi) * (1 + 3 * t))
        (resid k (s.map J)) (s.map J).sum +
      (if n * d ≤ s.card ∧ ∀ u ∈ s, J u ≤ 8 * n then (1 : ℝ≥0∞) else 0) := by
  obtain ⟨c1, c2⟩ := two_div_pi
  obtain ⟨g1, g2⟩ := g_J hs k
  have hgn : ∀ u ∈ s, (g u : ℝ) ≤ ((s.map g).sum : ℕ) := fun u hu => by
    exact_mod_cast Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem g hu)
  generalize 2 / Real.pi = c at *
  rw [abs_le] at g1 g2
  have hc0 : 0 < c := by linarith
  have hn0 : 0 < n := by linarith
  by_cases hc : n * d ≤ s.card
  · refine le_trans (le_of_eq ?_) le_add_self
    refine (ite_eq_left ⟨hc, fun u hu => ?_⟩).symm
    have h4 := (abs_le.1 (g_near (hs u hu))).1
    have h5 := hgn u hu
    have h6 : n * (1 + t) ≤ n * 2 := by gcongr; linarith
    have h7 : (1 : ℝ) / 2 * J u ≤ 2 / Real.pi * J u := by
      exact mul_le_mul_of_nonneg_right two_div_pi.1 (J_nonneg u)
    linarith
  · push Not at hc
    refine le_trans (le_of_eq ?_) le_self_add
    have hnt : n * (8 * d) ≤ n * t := by gcongr
    have hntp : 0 < n * t := by positivity
    have hntt : n * t * t ≤ n * t * 1 := by gcongr
    have hdd : n * d * t ≤ n * d * 1 ∨ n * d ≤ 0 := by
      rcases le_or_gt d 0 with h | h
      · right; exact mul_nonpos_of_nonneg_of_nonpos hn0.le h
      · left; gcongr
    have hcard : (0 : ℝ) ≤ s.card := by positivity
    have hnd : 0 < n * d := hcard.trans_lt hc
    have hdd' : n * d * t ≤ n * d := by rcases hdd with h | h <;> linarith
    refine (ite_eq_left ⟨?_, ?_, ?_⟩).symm
    · have e1 : (x - t) * (c * (s.map J).sum) < c * resid k (s.map J) := by
        have e2 : x * (c * (s.map J).sum) ≤ x * (((s.map g).sum : ℕ) + 2 * s.card) := by
          gcongr; linarith
        have e3 : x * (2 * (s.card : ℝ)) ≤ 1 * (2 * s.card) := by gcongr
        have e4 : t * (n * (1 - 2 * d)) ≤ t * (c * (s.map J).sum) :=
          mul_le_mul_of_nonneg_left (by linarith) ht.le
        nlinarith
      have e5 : c * ((x - t) * (s.map J).sum) < c * resid k (s.map J) := by linarith
      exact lt_of_mul_lt_mul_left e5 hc0.le
    · rw [div_le_iff₀ hc0]; linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; nlinarith

lemma one_upper {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ C > 0, ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ Icc x0 x1, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, K * k ^ 4 ≤ n →
      W (Ev k n (x * n)) ≤ ENNReal.ofReal (C * w x k) := by
  set κ := x0 / 12 with hκ
  have hx1 : x0 < 1 := h01.trans_lt h1
  have hκ0 : 0 < κ := by positivity
  have hκ1 : 3 * κ ≤ 1 := by linarith
  have h0' : 0 < x0 / 2 := by positivity
  have h01' : x0 / 2 ≤ x1 := by linarith
  obtain ⟨C1, hC1, K1, hK1, hloc⟩ := local_upper h0' h01' h1 (κ := 3 * κ) (by positivity) hκ1
  obtain ⟨r, hr⟩ := w_ge h0 h01 h1
  obtain ⟨C2, hC2, hsh⟩ := w_shift h0' h01' h1 (2 * κ)
  set D := 8 / κ with hD
  have hDp : 0 < D := by positivity
  obtain ⟨K2, hK2, htail⟩ := M_tail' (D := D) (c := 8) (r := r) (ε := 1) hDp (by norm_num) one_pos
  refine ⟨8 / κ * (C1 * C2 + 1), by positivity, max (max (2 * K1) K2) (4 / κ),
    le_trans hK2 ((le_max_right _ _).trans (le_max_left _ _)), fun x hx k hk n hn => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hnK1 : 2 * K1 * k ^ 4 ≤ n := le_trans (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)) hn
  have hnK2 : K2 * k ^ 4 ≤ n := le_trans (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)) hn
  have hnκ : 4 / κ * k ≤ n := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hn)
    gcongr; exact le_self_pow₀ hk1 (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have hnp : (0 : ℝ) < n := by linarith
  set t := κ / k with ht
  have htp : 0 < t := by positivity
  have htκ : t ≤ κ := div_le_self hκ0.le hk1
  have ht1 : t ≤ 1 := by linarith
  have hnt : 4 ≤ n * t := by
    rw [ht, mul_div_assoc', le_div_iff₀ hkp]
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ0] at hnκ; linarith
  set d := 1 / D / k with hd
  have hdt : 8 * d = t := by rw [hd, hD, ht]; field_simp
  have hd0 : 0 < d := by positivity
  set J0 := ⌊((n : ℝ) * t - 1) / 2⌋₊ + 1 with hJ0
  have hJ1 : (n : ℝ) * t / 4 ≤ J0 := by
    have h2 : ((n : ℝ) * t - 1) / 2 < J0 := by
      have := Nat.lt_floor_add_one (((n : ℝ) * t - 1) / 2); rw [hJ0]; push_cast; exact this
    linarith
  set f : ℕ → ℕ := fun j => n + n % 2 + 2 * j with hf
  have hfinj : Function.Injective f := fun a b h => by simp only [hf] at h; omega
  set A := (Finset.range J0).image f with hA
  have hAm : ∀ m ∈ A, Even m ∧ 1 ≤ m ∧ n ≤ m ∧ (m : ℝ) ≤ n * (1 + t) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    have hnn : 1 ≤ n := by exact_mod_cast hn1
    refine ⟨Nat.even_iff.2 (by simp only [hf]; omega), by simp only [hf]; omega,
      by simp only [hf]; omega, ?_⟩
    have h2 : j ≤ ⌊((n : ℝ) * t - 1) / 2⌋₊ := by have := Finset.mem_range.1 hj; omega
    have h3 : (j : ℝ) ≤ ((n : ℝ) * t - 1) / 2 := (Nat.le_floor_iff (by linarith)).1 h2
    have h4 : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : n % 2 ≤ 1)
    simp only [hf]; push_cast; linarith
  -- the sum over the window
  have hsum := sum_times (x - t) k A fun m hm => ⟨(hAm m hm).1, (hAm m hm).2.1⟩
  have hlow : ENNReal.ofReal (t / 8) * W (Ev k n (x * n)) ≤
      ∑ m ∈ A, ENNReal.ofReal (1 / m) * W (Ev k m ((x - t) * m)) := by
    calc _ ≤ ∑ m ∈ A, ENNReal.ofReal (1 / (2 * n)) * W (Ev k n (x * n)) := by
          rw [Finset.sum_const, hA, Finset.card_image_of_injective _ hfinj, Finset.card_range,
            nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      _ ≤ _ := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨-, a1, a2, a3⟩ := hAm m hm
          have a4 : (m : ℝ) ≤ 2 * n := by nlinarith
          have a5 : (0 : ℝ) < m := by exact_mod_cast a1
          gcongr
          refine Ev_mono le_rfl a2 ?_
          have a6 : 0 ≤ x - t := by linarith [hx.1]
          calc _ ≤ (x - t) * (n * (1 + t)) := by gcongr
            _ ≤ _ := by nlinarith [mul_pos hnp htp, hx'.2]
  set a := (n : ℝ) * (1 - 2 * d) / (2 / Real.pi) with ha
  have hae : (n : ℝ) / 2 ≤ a := by
    obtain ⟨c1, c2⟩ := two_div_pi
    rw [ha, le_div_iff₀ (by linarith)]
    have : (n : ℝ) * (4 * d) ≤ n * 1 := by gcongr; linarith
    have h3 : (n : ℝ) / 2 * (2 / Real.pi) ≤ n / 2 * 1 := by gcongr
    linarith
  have hyI : x - t - t ∈ Icc (x0 / 2) x1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hup : ∑ m ∈ A, ENNReal.ofReal (1 / m) * W (Ev k m ((x - t) * m)) ≤
      ENNReal.ofReal ((C1 * C2 + 1) * (w x k / k)) := by
    rw [hsum]
    have hb : ∀ s : Multiset ℝ, (∀ u ∈ s, u ∈ Ioo (0 : ℝ) 1) →
        (if (s.map g).sum ∈ A ∧ (x - t) * ((s.map g).sum : ℕ) < (resid k (s.map g) : ℕ) then (1 : ℝ≥0∞)
          else 0) ≤ evw (x - t - t) a (a * (1 + 3 * κ / k)) (resid k (s.map J)) (s.map J).sum +
        (if (n : ℝ) / (D * k) ≤ s.card ∧ ∀ u ∈ s, J u ≤ 8 * n then (1 : ℝ≥0∞) else 0) := by
      intro s hs
      by_cases h : (s.map g).sum ∈ A ∧ (x - t) * ((s.map g).sum : ℕ) < (resid k (s.map g) : ℕ)
      · obtain ⟨-, a1, a2, a3⟩ := hAm _ h.1
        have := pt_upper (x := x - t) (by linarith [hx.1]) (by linarith [hx'.2]) hn1 htp ht1 hdt.le hs
          (by exact_mod_cast a2) a3 h.2
        rw [ite_eq_left h, show (n : ℝ) / (D * k) = n * d by rw [hd]; field_simp,
          show 3 * κ / k = 3 * t by rw [ht]; ring]
        exact this
      · rw [ite_eq_right h]; exact zero_le
    refine (M_mono hb).trans ?_
    rw [M_add (mm_resid k (meas_evw _ _ _))]
    have hak : K1 * k ^ 4 ≤ a := by linarith
    have hwx : 0 < w x k := by rw [w]; positivity
    have hwy : 0 < w (x - t - t) k := by rw [w]; positivity
    refine (add_le_add (hloc _ hyI k hk a hak) ((htail k hk n hnK2).trans (ENNReal.ofReal_le_ofReal
      ((one_mul _).le.trans (hr x hx k hk))))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := hsh _ hyI x ⟨by linarith [hx.1], hx.2⟩ k hk (by
      rw [show x - t - t - x = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity), ht]
      exact le_of_eq (by ring))
    calc _ ≤ C1 * (C2 * w x k / k) + w x k / k := by gcongr
      _ = _ := by ring
  have hwx : 0 < w x k := by rw [w]; positivity
  have hfin := hlow.trans hup
  calc _ = ENNReal.ofReal (8 / t) * (ENNReal.ofReal (t / 8) * W (Ev k n (x * n))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show 8 / t * (t / 8) = 1 by field_simp]
        simp
    _ ≤ ENNReal.ofReal (8 / t) * ENNReal.ofReal ((C1 * C2 + 1) * (w x k / k)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [ht]; field_simp

end ExcursionCoverage
