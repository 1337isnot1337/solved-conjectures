import Conjectures.ExcursionCoverage.Wide

/-! # Fine windows for the total length, in the points model -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- `exp(-r k)` is smaller than `w x k / k`, uniformly on compact sets. -/
lemma w_ge {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ r : ℝ, ∀ x ∈ Icc x0 x1, ∀ k : ℕ, 1 ≤ k → Real.exp (-(r * k)) ≤ w x k / k := by
  obtain ⟨_, _, _, _, _, _, m, -, -, -, -, -, -, hm, hall⟩ := setup h0 h01 h1
  refine ⟨-Real.log m + 2, fun x hx k hk => ?_⟩
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  obtain ⟨-, -, -, -, -, -, -, hmρ, -⟩ := hall x hx
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have h2 : Real.exp (-(2 * (k : ℝ))) ≤ 1 / (√k * k) := by
    have h3 := exp_neg_le_inv_sqrt hk
    have h4 : Real.exp (-(k : ℝ)) ≤ 1 / k := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hkp (by linarith [Real.add_one_le_exp (k : ℝ)])
    calc _ = Real.exp (-(k : ℝ)) * Real.exp (-(k : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 / √k * (1 / k) := by gcongr
      _ = _ := by rw [one_div_mul_one_div]
  have h5 : Real.exp (-((-Real.log m) * k)) = m ^ k := by
    rw [show -((-Real.log m) * k) = k * Real.log m by ring, Real.exp_nat_mul, Real.exp_log hm]
  calc _ = Real.exp (-((-Real.log m) * k)) * Real.exp (-(2 * (k : ℝ))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ rho x ^ k * (1 / (√k * k)) := by rw [h5]; have := hm.trans_le hmρ; gcongr
    _ = _ := by rw [w_eq hx'.1 hx'.2]; field_simp

/-- The comparison function changes by a bounded factor when `x` moves by `O(1/k)`. -/
lemma w_shift {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) (D : ℝ) :
    ∃ C > 0, ∀ x ∈ Icc x0 x1, ∀ y ∈ Icc x0 x1, ∀ k : ℕ, 1 ≤ k → |x - y| ≤ D / k →
      w x k ≤ C * w y k := by
  obtain ⟨c, C, hc, hC, hr⟩ := rate_sub h0 h01 h1
  refine ⟨Real.exp (C * D), Real.exp_pos _, fun x hx y hy k hk hxy => ?_⟩
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : rate y - rate x ≤ C * (D / k) := by
    rcases le_total x y with h | h
    · have := (hr x hx y hy h).2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hxy
      exact this.trans (by gcongr)
    · have := (hr y hy x hx h).1
      have h3 : 0 ≤ c * (x - y) := mul_nonneg hc.le (by linarith)
      have h4 : 0 ≤ C * (D / k) := mul_nonneg hC.le ((abs_nonneg _).trans hxy)
      linarith
  have h3 : k * rate y - k * rate x ≤ C * D := by
    have := mul_le_mul_of_nonneg_left h2 hkp.le
    have e : k * (C * (D / k)) = C * D := by field_simp
    rw [e] at this; linarith
  rw [w, w, mul_left_comm, ← Real.exp_add]
  gcongr; linarith

/-- The effect of thinning on the residual and the total. -/
lemma thin_J {lm : ℝ} (hlm : 1 < lm) (k : ℕ) (s : Multiset ℝ) :
    ∃ X, 0 ≤ X ∧ X ≤ lm * s.card ∧ (s.map J).sum = lm * ((thin (√lm)⁻¹ s).map J).sum + X ∧
      lm * resid k ((thin (√lm)⁻¹ s).map J) ≤ resid k (s.map J) ∧
      resid k (s.map J) ≤ lm * resid k ((thin (√lm)⁻¹ s).map J) + X := by
  have hl0 : 0 < lm := by linarith
  have hsl : 0 < √lm := Real.sqrt_pos.2 hl0
  set p := (√lm)⁻¹ with hp
  have hpp : 0 < p := by positivity
  set a := s.filter (· < p) with ha
  set b := s.filter (¬ · < p) with hb
  have hab : s = a + b := (Multiset.filter_add_not (· < p) s).symm
  have hJ0 : ∀ (t : Multiset ℝ), ∀ z ∈ t.map J, 0 ≤ z := by
    intro t z hz; obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hz; exact J_nonneg u
  have hae : a.map J = (thin p s).map fun u => lm * J u := by
    rw [thin, ← ha, Multiset.map_map]
    refine Multiset.map_congr rfl fun u _ => ?_
    simp only [Function.comp, J, hp, inv_inv, mul_pow, Real.sq_sqrt hl0.le]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul]
  have hra : resid k (a.map J) = lm * resid k ((thin p s).map J) := by
    rw [hae]; exact resid_map_mul hl0 k _ J fun u _ => J_nonneg u
  have hsa : (a.map J).sum = lm * ((thin p s).map J).sum := by rw [hae, Multiset.sum_map_mul_left]
  refine ⟨(b.map J).sum, Multiset.sum_nonneg (hJ0 b), ?_, ?_, ?_, ?_⟩
  · have h1 : (b.map J).sum ≤ b.card • lm := by
      have := Multiset.sum_le_card_nsmul (b.map J) lm ?_
      · simpa using this
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
        have hu2 := not_lt.1 (Multiset.mem_filter.1 hu).2
        rw [J, inv_le_comm₀ (pow_pos (hpp.trans_le hu2) 2) hl0]
        calc lm⁻¹ = p ^ 2 := by rw [hp, inv_pow, Real.sq_sqrt hl0.le]
          _ ≤ _ := by gcongr
    have h2 : (b.card : ℝ) ≤ s.card := by exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
    rw [nsmul_eq_mul] at h1
    nlinarith
  · rw [← hsa]; conv_lhs => rw [hab, Multiset.map_add, Multiset.sum_add]
  · rw [← hra]; conv_rhs => rw [hab, Multiset.map_add]
    exact resid_mono_add (hJ0 a) (hJ0 b)
  · rw [← hra]; conv_lhs => rw [hab, Multiset.map_add]
    have := resid_add (a := k) (b := 0) (hJ0 a) (hJ0 b)
    simpa using this

lemma J_le_sum {s : Multiset ℝ} {u : ℝ} (hu : u ∈ s) : J u ≤ (s.map J).sum :=
  Multiset.single_le_sum (fun z hz => by
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hz; exact J_nonneg v) _ (Multiset.mem_map_of_mem J hu)

/-- A point lies in few windows of a geometric progression. -/
lemma window_count {q : ℝ} (hq : 1 < q) (I : ℕ) (z : ℝ) :
    ∑ i ∈ Finset.range I, (if q ^ (i + 1) ≤ z ∧ z ≤ q ^ (i + 3) then (1 : ℝ≥0∞) else 0) ≤ 3 := by
  classical
  rw [Finset.sum_boole]
  set A := (Finset.range I).filter fun i => q ^ (i + 1) ≤ z ∧ z ≤ q ^ (i + 3) with hA
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · have h1 := (Finset.mem_filter.1 (A.min'_mem h)).2
    have : A ⊆ Finset.Icc (A.min' h) (A.min' h + 2) := by
      intro i hi
      rw [Finset.mem_Icc]
      refine ⟨A.min'_le i hi, ?_⟩
      have h2 := (Finset.mem_filter.1 hi).2.1.trans h1.2
      have := (pow_le_pow_iff_right₀ hq).1 h2
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : A.card ≤ 3)

/-- Passage from scale `t` to scale `t * lm`, pointwise. -/
lemma scale_up {x d t q lm : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hl1 : 1 < lm) (hl8 : lm ≤ 8)
    (hd : 0 < d) (hq2 : q ≤ 2) (hqd : q + d ≤ q ^ 2) (ht1 : 1 ≤ t) (k : ℕ) (s : Multiset ℝ) :
    evw x t (t * q) (resid k ((thin (√lm)⁻¹ s).map J)) ((thin (√lm)⁻¹ s).map J).sum ≤
      evw (x - d) (t * lm) (t * (lm * q ^ 2)) (resid k (s.map J)) (s.map J).sum +
      (if t * d ≤ s.card ∧ ∀ u ∈ s, J u ≤ 32 * t then 1 else 0) := by
  have hl0 : 0 < lm := by linarith
  have htp : 0 < t := by linarith
  have hsl : 0 < √lm := Real.sqrt_pos.2 hl0
  have hpp : 0 < (√lm)⁻¹ := by positivity
  obtain ⟨X, hX0, hXc, hsum, hre, -⟩ := thin_J hl1 k s
  have hmem : ∀ u ∈ s, u < (√lm)⁻¹ → J u ≤ lm * ((thin (√lm)⁻¹ s).map J).sum := by
    intro u hu hup
    have h2 : (√lm)⁻¹⁻¹ * u ∈ thin (√lm)⁻¹ s :=
      Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hu, hup⟩)
    have h3 := J_le_sum h2
    have h4 : J u = lm * J ((√lm)⁻¹⁻¹ * u) := by
      simp only [J, inv_inv, mul_pow, Real.sq_sqrt hl0.le]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul]
    rw [h4]; gcongr
  generalize resid k ((thin (√lm)⁻¹ s).map J) = R' at *
  generalize ((thin (√lm)⁻¹ s).map J).sum = T' at *
  generalize resid k (s.map J) = R at *
  generalize (s.map J).sum = S at *
  by_cases h : x * T' < R' ∧ t ≤ T' ∧ T' ≤ t * q
  swap
  · rw [evw, ite_eq_right h]; exact zero_le
  obtain ⟨g1, g2, g3⟩ := h
  rw [evw, ite_eq_left ⟨g1, g2, g3⟩]
  by_cases hc : t * d ≤ s.card
  · refine le_trans (le_of_eq ?_) le_add_self
    refine (ite_eq_left ⟨hc, fun u hu => ?_⟩).symm
    by_cases hup : u < (√lm)⁻¹
    · refine (hmem u hu hup).trans ?_
      calc _ ≤ 8 * (t * 2) := by
            refine mul_le_mul hl8 (g3.trans (by gcongr)) (by linarith) (by norm_num)
        _ ≤ _ := by linarith
    · push Not at hup
      have h5 : J u ≤ lm := by
        rw [J, inv_le_comm₀ (pow_pos (hpp.trans_le hup) 2) hl0]
        calc lm⁻¹ = (√lm)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hl0.le]
          _ ≤ _ := by gcongr
      linarith
  · push Not at hc
    refine le_trans (le_of_eq ?_) le_self_add
    have hX : X ≤ lm * (t * d) := hXc.trans (by gcongr)
    have hT : t * lm ≤ S := by rw [hsum]; nlinarith
    refine (ite_eq_left ⟨?_, hT, ?_⟩).symm
    · refine lt_of_lt_of_le ?_ hre
      have e1 : (x - d) * S = x * (lm * T') + (x * X - d * S) := by rw [hsum]; ring
      have e2 : x * X ≤ d * S := by
        calc x * X ≤ 1 * X := by gcongr
          _ ≤ d * (t * lm) := by linarith
          _ ≤ _ := by gcongr
      have e3 : lm * (x * T') < lm * R' := by gcongr
      rw [e1]; linarith
    · have : 0 < lm * t := by positivity
      calc _ ≤ lm * (t * q) + lm * (t * d) := by rw [hsum]; gcongr
        _ = lm * t * (q + d) := by ring
        _ ≤ lm * t * q ^ 2 := by gcongr
        _ = _ := by ring

lemma local_upper {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) : ∃ C > 0, ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ Icc x0 x1, ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, K * k ^ 4 ≤ t →
      Qw x k t (t * (1 + κ / k)) ≤ ENNReal.ofReal (C * (w x k / k)) := by
  have h0' : 0 < x0 / 2 := by positivity
  have h01' : x0 / 2 ≤ x1 := by linarith
  obtain ⟨C1, hC1, hwide⟩ := wide_upper h0' h01' h1 (Λ := 64) (by norm_num)
  obtain ⟨r, hr⟩ := w_ge h0 h01 h1
  set D := max (1 / κ) (2 / x0) with hD
  have hDp : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hDκ : 1 / D ≤ κ := by rw [div_le_comm₀ hDp hκ]; exact le_max_left _ _
  have hDx : 1 / D ≤ x0 / 2 := by
    rw [div_le_comm₀ hDp h0', one_div_div]; exact le_max_right _ _
  obtain ⟨C2, hC2, hsh⟩ := w_shift h0' h01' h1 (1 / D)
  obtain ⟨K, hK, htail⟩ := M_tail' (D := D) (c := 32) (r := r) (ε := 1) hDp (by norm_num) one_pos
  refine ⟨3 * C1 * C2 * κ + 1, by positivity, K, hK, fun x hx k hk t ht => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have ht1 : 1 ≤ t := le_trans (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hk1)) ht
  have htp : 0 < t := by linarith
  set t0 := κ / k with ht0
  have ht0p : 0 < t0 := by positivity
  have ht01 : t0 ≤ 1 := (div_le_one hkp).2 (by linarith)
  set q := 1 + t0 with hq
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set I := ⌈(k : ℝ) / κ⌉₊ with hI
  have hIk : (k : ℝ) / κ ≤ I := Nat.le_ceil _
  have hlam : ∀ i < I, q ^ (i + 1) ≤ 8 := by
    intro i hi
    have h2 : (i : ℝ) < k / κ := Nat.lt_ceil.1 hi
    have h3 : t0 * (i + 1 : ℕ) ≤ 2 := by
      have : t0 * i ≤ 1 := by
        rw [lt_div_iff₀ hκ] at h2
        rw [ht0, div_mul_eq_mul_div, div_le_one hkp]; linarith
      push_cast; linarith
    calc q ^ (i + 1) ≤ Real.exp t0 ^ (i + 1) := by
          gcongr; rw [hq]; linarith [Real.add_one_le_exp t0]
      _ = Real.exp ((i + 1 : ℕ) * t0) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 8 := by
          have := Real.exp_one_lt_d9
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos 1]
  set y := x - 1 / D / k with hy
  have hdk : 1 / D / k ≤ 1 / D := div_le_self (by positivity) hk1
  have hdkp : 0 < 1 / D / k := by positivity
  have hyI : y ∈ Icc (x0 / 2) x1 := ⟨by rw [hy]; linarith [hx.1], by rw [hy]; linarith [hx.2]⟩
  set tl := M (fun s => if t / (D * k) ≤ s.card ∧ ∀ u ∈ s, J u ≤ 32 * t then 1 else 0) with htl
  -- comparison at one scale
  have hone : ∀ i < I, Qw x k t (t * q) ≤ M (fun s => evw y (t * q ^ (i + 1)) (t * q ^ (i + 3))
      (resid k (s.map J)) (s.map J).sum) + tl := by
    intro i hi
    set lm := q ^ (i + 1) with hlm
    have hl1 : 1 < lm := one_lt_pow₀ hq1 (by omega)
    have hl0 : 0 < lm := by linarith
    have hl8 := hlam i hi
    have hsl1 : 1 < √lm := by rw [Real.lt_sqrt (by norm_num)]; simpa using hl1
    have hp : (√lm)⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ hsl1⟩
    have hm := mm_resid k (meas_evw x t (t * q))
    rw [Qw, ← M_thin hp hm (ite_eq_right (by simp; intro _ h; linarith))]
    rw [htl, ← M_add (mm_resid k (meas_evw y _ _))]
    have e1 : 1 / D / k ≤ t0 := by rw [ht0]; gcongr
    have e2 : t / (D * k) = t * (1 / D / k) := by field_simp
    have e3 : q ^ (i + 3) = lm * q ^ 2 := by rw [hlm, ← pow_add]
    rw [e2, e3]
    exact M_mono fun s _ => scale_up hx'.1 hx'.2 hl1 hl8 hdkp (by linarith) (by rw [hq]; nlinarith) ht1 k s
  -- sum over the scales
  have hsum : (I : ℝ≥0∞) * Qw x k t (t * q) ≤ 3 * ENNReal.ofReal (C1 * w y k) + I * tl := by
    calc _ = ∑ i ∈ Finset.range I, Qw x k t (t * q) := by simp
      _ ≤ ∑ i ∈ Finset.range I, (M (fun s => evw y (t * q ^ (i + 1)) (t * q ^ (i + 3))
          (resid k (s.map J)) (s.map J).sum) + tl) :=
          Finset.sum_le_sum fun i hi => hone i (Finset.mem_range.1 hi)
      _ = M (fun s => ∑ i ∈ Finset.range I, evw y (t * q ^ (i + 1)) (t * q ^ (i + 3))
          (resid k (s.map J)) (s.map J).sum) + I * tl := by
          rw [Finset.sum_add_distrib, M_sum _ fun i => mm_resid k (meas_evw y _ _)]; simp
      _ ≤ M (fun s => 3 * evw y t (64 * t) (resid k (s.map J)) (s.map J).sum) + I * tl := by
          refine add_le_add_left (M_mono fun s _ => ?_) _
          set R := resid k (s.map J)
          set S := (s.map J).sum
          by_cases h : y * S < R ∧ t ≤ S ∧ S ≤ 64 * t
          · rw [evw, ite_eq_left h, mul_one]
            refine le_trans (Finset.sum_le_sum fun i _ => ?_) (window_count hq1 I (S / t))
            rw [evw]
            split_ifs with h2 h3 h3
            · exact le_rfl
            · exact absurd ⟨(le_div_iff₀ htp).2 (by linarith [h2.2.1]),
                (div_le_iff₀ htp).2 (by linarith [h2.2.2])⟩ h3
            · exact zero_le
            · exact zero_le
          · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i hi => ite_eq_right fun h2 => h ?_)) zero_le
            refine ⟨h2.1, le_trans ?_ h2.2.1, h2.2.2.trans ?_⟩
            · exact le_mul_of_one_le_right htp.le (one_le_pow₀ hq1.le)
            · have h3 := hlam i (Finset.mem_range.1 hi)
              have h4 : q ^ (i + 3) ≤ 64 := by
                rw [show i + 3 = (i + 1) + 2 by ring, pow_add]
                have : q ^ 2 ≤ 2 ^ 2 := by gcongr; linarith
                calc _ ≤ (8 : ℝ) * 2 ^ 2 := by gcongr
                  _ ≤ _ := by norm_num
              nlinarith
      _ ≤ _ := by
          rw [M_const_mul _ (mm_resid k (meas_evw y _ _))]
          gcongr
          exact hwide y hyI k hk t htp
  have hI0 : (0 : ℝ) < I := lt_of_lt_of_le (by positivity) hIk
  have hfin : Qw x k t (t * q) ≤ ENNReal.ofReal (κ / k * (3 * (C1 * w y k))) + tl := by
    have hIe : (I : ℝ≥0∞) ≠ 0 := by
      have : I ≠ 0 := by rintro h; rw [h] at hI0; simp at hI0
      exact_mod_cast this
    have hIt : (I : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top I
    refine (ENNReal.mul_le_mul_iff_right hIe hIt).1 (hsum.trans ?_)
    rw [mul_add]
    refine add_le_add_left ?_ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hI0.le, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hwp : 0 < w y k := by rw [w]; positivity
    have : 1 ≤ I * (κ / k) := by
      calc 1 = k / κ * (κ / k) := by field_simp
        _ ≤ _ := by gcongr
    nlinarith [mul_pos hC1 hwp]
  refine hfin.trans ((add_le_add_right ((htail k hk t ht).trans (ENNReal.ofReal_le_ofReal
    ((one_mul _).le.trans (hr x hx k hk)))) _).trans ?_)
  have hwp : 0 < w y k := by rw [w]; positivity
  have hwx : 0 < w x k := by rw [w]; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 := hsh y hyI x ⟨by linarith [hx.1], hx.2⟩ k hk (by
    rw [hy, abs_sub_comm]; rw [show x - (x - 1 / D / k) = 1 / D / k by ring, abs_of_pos hdkp])
  calc _ ≤ κ / k * (3 * (C1 * (C2 * w x k))) + w x k / k := by gcongr
    _ = _ := by field_simp

end ExcursionCoverage
