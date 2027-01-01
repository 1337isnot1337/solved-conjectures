import Conjectures.ExcursionCoverage.Scale
import Conjectures.ExcursionCoverage.CoreLower

/-! # Wide windows for the total length, in the points model -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- The event `r > x t` with the total `t` in `[a, b]`. -/
noncomputable def evw (x a b r t : ℝ) : ℝ≥0∞ := if x * t < r ∧ a ≤ t ∧ t ≤ b then 1 else 0

lemma meas_evw (x a b : ℝ) : Measurable (Function.uncurry (evw x a b)) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt (measurable_snd.const_mul x) measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

/-- The `M`-mass of the configurations in this event. -/
noncomputable def Qw (x : ℝ) (k : ℕ) (a b : ℝ) : ℝ≥0∞ :=
  M fun s => evw x a b (resid k (s.map J)) (s.map J).sum

lemma ae_rest (k : ℕ) (τ : ℝ) : ∀ᵐ y ∂rest k τ, 0 ≤ y := by
  rw [rest, Measure.ae_sum_iff]
  intro j
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff ((measurable_sumJ j).const_mul _).aemeasurable (measurableSet_le measurable_const measurable_id')]
  refine Filter.Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (Multiset.sum_nonneg ?_)
  intro a ha; obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha; exact J_nonneg b

lemma one_le_J {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 1 ≤ J u := by
  rw [J, one_le_inv₀ (pow_pos hu.1 2)]; exact pow_le_one₀ hu.1.le hu.2.le

lemma E_mono_on {k : ℕ} (hk : 1 ≤ k) (τ : ℝ) {Ψ Ψ' : ℝ → ℝ → ℝ≥0∞}
    (h : ∀ y H, 0 ≤ y → (k : ℝ) ≤ H → Ψ y H ≤ Ψ' y H) : E k τ Ψ ≤ E k τ Ψ' := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_rest k τ] with y hy
  refine G_mono_on lam _ ae_lam fun s hs hs1 => h y _ hy ?_
  have : (s.card : ℝ) ≤ (s.map J).sum := by
    have := Multiset.card_nsmul_le_sum (s := s.map J) (a := (1 : ℝ)) (by
      intro a ha; obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha; exact one_le_J (hs1 b hb))
    simpa using this
  rw [hs, Nat.cast_sub hk] at this; push_cast at this; linarith

lemma Qw_eq {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Qw x k a b = ∫⁻ v, ENNReal.ofReal v⁻¹ *
      E k v (fun y H => evw x a b (y / v ^ 2) ((H + y) / v ^ 2)) ∂lam := by
  refine M_resid hk (meas_evw x a b) fun t => ite_eq_right ?_
  rintro ⟨h1, h2, -⟩
  have : 0 ≤ x * t := mul_nonneg hx.le (ha.trans h2)
  linarith

lemma ax_iff {x y H : ℝ} (h1 : x < 1) : x * (H + y) < y ↔ ax x * H < y := by
  have : 0 < 1 - x := by linarith
  rw [ax, div_mul_eq_mul_div, div_lt_iff₀ this]
  constructor <;> intro h <;> linarith

lemma evw_iff {x a b y H v : ℝ} (h1 : x < 1) (hv : 0 < v) :
    (x * ((H + y) / v ^ 2) < y / v ^ 2 ∧ a ≤ (H + y) / v ^ 2 ∧ (H + y) / v ^ 2 ≤ b) ↔
      ax x * H < y ∧ a * v ^ 2 ≤ H + y ∧ H + y ≤ b * v ^ 2 := by
  have hv2 : 0 < v ^ 2 := pow_pos hv 2
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hv2, ax_iff h1, le_div_iff₀ hv2, div_le_iff₀ hv2]

lemma exp_neg_le_inv_sqrt {k : ℕ} (hk : 1 ≤ k) : Real.exp (-(k : ℝ)) ≤ 1 / √k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) ?_
  calc √(k : ℝ) ≤ k := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    _ ≤ _ := by linarith [Real.add_one_le_exp (k : ℝ)]

lemma wide_upper {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C > 0, ∀ x ∈ Icc x0 x1, ∀ k : ℕ, 1 ≤ k → ∀ t, 0 < t →
      Qw x k t (Λ * t) ≤ ENNReal.ofReal (C * w x k) := by
  obtain ⟨C1, hC1, hup⟩ := core_upper h0 h01 h1
  obtain ⟨C2, hC2, η, hη, hfar⟩ := core_far h0 h01 h1
  set M0 := 2 * (C2 + 1) / η with hM0
  have hM0p : 0 < M0 := by positivity
  refine ⟨C1 * √(M0 * Λ) + √(2 / (η * M0)), by positivity, fun x hx k hk t ht => ?_⟩
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hρ : 0 < rho x := (rho_pos hx'.1 hx'.2).1
  have hw : 0 < w x k := by rw [w]; positivity
  have hΛp : 0 < Λ := by linarith
  set v0 := √(k / (Λ * t)) with hv0
  set v1 := √(M0 * k / t) with hv1
  have hv0p : 0 < v0 := Real.sqrt_pos.2 (by positivity)
  have hv1p : 0 < v1 := Real.sqrt_pos.2 (by positivity)
  rw [Qw_eq hx'.1 hk ht.le]
  -- pointwise estimate of the integrand
  have hpt : ∀ᵐ v ∂lam, ENNReal.ofReal v⁻¹ *
      E k v (fun y H => evw x t (Λ * t) (y / v ^ 2) ((H + y) / v ^ 2)) ≤
      (Ioc 0 v1).indicator (fun _ => ENNReal.ofReal (C1 * w x k / v0)) v +
      (Ioi v1).indicator (fun v => ENNReal.ofReal (w x k * √(2 / (η * t)) * (v ^ 2)⁻¹)) v := by
    filter_upwards [ae_lam] with v hv
    have hvp := hv.1
    have hv2 : 0 < v ^ 2 := pow_pos hvp 2
    by_cases hlow : v < v0
    · -- the total is at least `k`
      have : E k v (fun y H => evw x t (Λ * t) (y / v ^ 2) ((H + y) / v ^ 2)) ≤ E k v fun _ _ => 0 := by
        refine E_mono_on hk v fun y H hy hH => le_of_eq (ite_eq_right ?_)
        rw [evw_iff hx'.2 hvp]
        rintro ⟨-, -, h3⟩
        rw [hv0, Real.lt_sqrt hvp.le, lt_div_iff₀ (by positivity)] at hlow
        linarith
      have h2 : E k v (fun _ _ => 0) = 0 := by simp [E, G]
      rw [h2] at this
      rw [le_antisymm this zero_le, mul_zero]; exact zero_le
    · push Not at hlow
      by_cases hmid : v ≤ v1
      · rw [indicator_of_mem (show v ∈ Ioc 0 v1 from ⟨hvp, hmid⟩),
          indicator_of_notMem (show v ∉ Ioi v1 from not_lt.2 hmid), add_zero]
        have h3 : E k v (fun y H => evw x t (Λ * t) (y / v ^ 2) ((H + y) / v ^ 2)) ≤
            ENNReal.ofReal (C1 * w x k) := by
          refine le_trans (E_mono k v fun y H => ?_) (hup x hx k hk v hvp hv.2)
          rw [evw, ev]
          by_cases h : x * ((H + y) / v ^ 2) < y / v ^ 2 ∧ t ≤ (H + y) / v ^ 2 ∧ (H + y) / v ^ 2 ≤ Λ * t
          · rw [ite_eq_left h, ite_eq_left ((evw_iff hx'.2 hvp).1 h).1]
          · rw [ite_eq_right h]; exact zero_le
        calc _ ≤ ENNReal.ofReal v0⁻¹ * ENNReal.ofReal (C1 * w x k) := by gcongr
          _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      · push Not at hmid
        rw [indicator_of_notMem (show v ∉ Ioc 0 v1 from fun h => not_le.2 hmid h.2),
          indicator_of_mem (show v ∈ Ioi v1 from hmid), zero_add]
        have h3 : E k v (fun y H => evw x t (Λ * t) (y / v ^ 2) ((H + y) / v ^ 2)) ≤
            ENNReal.ofReal (rho x ^ k * Real.exp (C2 * k - η * (t * v ^ 2))) := by
          refine le_trans (E_mono k v fun y H => ?_) (hfar x hx k hk v hvp hv.2 (t * v ^ 2))
          rw [evw]
          by_cases h : x * ((H + y) / v ^ 2) < y / v ^ 2 ∧ t ≤ (H + y) / v ^ 2 ∧ (H + y) / v ^ 2 ≤ Λ * t
          · have h' := (evw_iff hx'.2 hvp).1 h
            rw [ite_eq_left h, ite_eq_left ⟨h'.1, h'.2.1⟩]
          · rw [ite_eq_right h]; exact zero_le
        refine (mul_le_mul_right h3 _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : M0 * k ≤ t * v ^ 2 := by
          have : M0 * k / t < v ^ 2 := (Real.sqrt_lt' hvp).1 hmid
          rw [div_lt_iff₀ ht] at this; linarith
        have h5 : C2 * k - η * (t * v ^ 2) ≤ -(k : ℝ) + -(η * t / 2 * v ^ 2) := by
          have : η * (M0 * k) = 2 * (C2 + 1) * k := by rw [hM0]; field_simp
          have := mul_le_mul_of_nonneg_left h4 hη.le
          linarith
        have h6 : Real.exp (-(η * t / 2 * v ^ 2)) ≤ √(2 / (η * t)) * v⁻¹ := by
          set z := √(η * t / 2) * v with hz
          have hzp : 0 < z := by positivity
          have e1 : η * t / 2 * v ^ 2 = z ^ 2 := by rw [hz, mul_pow, Real.sq_sqrt (by positivity)]
          have e2 : √(2 / (η * t)) * v⁻¹ = 1 / z := by
            rw [hz, show 2 / (η * t) = (η * t / 2)⁻¹ by field_simp, Real.sqrt_inv]; field_simp
          rw [e1, e2, Real.exp_neg, ← one_div]
          refine one_div_le_one_div_of_le hzp ?_
          nlinarith [Real.add_one_le_exp (z ^ 2), sq_nonneg (z - 1)]
        calc _ ≤ v⁻¹ * (rho x ^ k * (Real.exp (-(k : ℝ)) * Real.exp (-(η * t / 2 * v ^ 2)))) := by
              rw [← Real.exp_add]; gcongr
          _ ≤ v⁻¹ * (rho x ^ k * (1 / √k * (√(2 / (η * t)) * v⁻¹))) := by
              gcongr; exact exp_neg_le_inv_sqrt hk
          _ = _ := by rw [w_eq hx'.1 hx'.2]; field_simp
  have hm : Measurable fun v : ℝ => ENNReal.ofReal (w x k * √(2 / (η * t)) * (v ^ 2)⁻¹) := by fun_prop
  have hI2 : ∫⁻ v in Ioi v1, ENNReal.ofReal (w x k * √(2 / (η * t)) * (v ^ 2)⁻¹) =
      ENNReal.ofReal (w x k * √(2 / (η * t)) * (1 / v1)) := by
    have i1 : IntegrableOn (fun v : ℝ => (v ^ 2)⁻¹) (Ioi v1) := by
      simpa only [one_div] using intble_inv_sq hv1p
    have i2 : ∫ v in Ioi v1, (v ^ 2)⁻¹ = 1 / v1 := by simpa only [one_div] using int_inv_sq hv1p
    rw [← ofReal_integral_eq_lintegral_ofReal (i1.const_mul _)
      (Filter.Eventually.of_forall fun v => by positivity), integral_const_mul, i2]
  calc _ ≤ ∫⁻ v, ((Ioc 0 v1).indicator (fun _ => ENNReal.ofReal (C1 * w x k / v0)) v +
      (Ioi v1).indicator (fun v => ENNReal.ofReal (w x k * √(2 / (η * t)) * (v ^ 2)⁻¹)) v) ∂lam :=
        lintegral_mono_ae hpt
    _ ≤ ∫⁻ v, ((Ioc 0 v1).indicator (fun _ => ENNReal.ofReal (C1 * w x k / v0)) v +
      (Ioi v1).indicator (fun v => ENNReal.ofReal (w x k * √(2 / (η * t)) * (v ^ 2)⁻¹)) v) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (C1 * w x k / v0) * ENNReal.ofReal v1 +
        ENNReal.ofReal (w x k * √(2 / (η * t)) * (1 / v1)) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
          lintegral_indicator_const measurableSet_Ioc, lintegral_indicator measurableSet_Ioi, hI2]
        simp
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : v1 = √(M0 * Λ) * v0 := by
          rw [hv1, hv0, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
        have e2 : √(2 / (η * t)) = √(2 / (η * M0)) * v1 / √k := by
          rw [eq_div_iff (Real.sqrt_pos.2 hkp).ne', hv1, ← Real.sqrt_mul (by positivity),
            ← Real.sqrt_mul (by positivity)]
          congr 1; field_simp
        have e3 : C1 * w x k / v0 * v1 = C1 * √(M0 * Λ) * w x k := by rw [e1]; field_simp
        have e4 : w x k * √(2 / (η * t)) * (1 / v1) = √(2 / (η * M0)) * w x k / √k := by
          rw [e2]; field_simp
        have e5 : √(2 / (η * M0)) * w x k / √k ≤ √(2 / (η * M0)) * w x k :=
          div_le_self (by positivity) (Real.one_le_sqrt.2 hk1)
        rw [e3, e4]; linarith

lemma wide_lower {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ Λ, 1 ≤ Λ ∧ ∃ c > 0, ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ x ∈ Icc x0 x1, ∀ k : ℕ, k0 ≤ k → ∀ t : ℝ, (k : ℝ) ^ 4 ≤ t →
      ENNReal.ofReal (c * w x k) ≤ Qw x k t (Λ * t) := by
  obtain ⟨c, hc, k0, hlow⟩ := core_lower h0 h01 h1
  obtain ⟨C2, hC2, η, hη, hfar⟩ := core_far h0 h01 h1
  set M1 := (C2 + 2 + 2 / c) / η + 1 with hM1
  have hM1p : 1 ≤ M1 := by rw [hM1]; have : 0 < (C2 + 2 + 2 / c) / η := by positivity
                           linarith
  refine ⟨4 * M1, by linarith, c / 4, by positivity, k0 + 2, by omega, fun x hx k hk t ht => ?_⟩
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hkp : (0 : ℝ) < k := by linarith
  have hρ : 0 < rho x := (rho_pos hx'.1 hx'.2).1
  have hw : 0 < w x k := by rw [w]; positivity
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [Qw_eq hx'.1 hk1 htp.le]
  set v1 := √(k / t) with hv1
  have hv1p : 0 < v1 := Real.sqrt_pos.2 (by positivity)
  have hv1k : k * v1 < 1 := by
    have h2 : (k * v1) ^ 2 < 1 := by
      rw [mul_pow, hv1, Real.sq_sqrt (by positivity), mul_div_assoc', div_lt_one htp]
      refine lt_of_lt_of_le ?_ ht
      nlinarith [pow_pos hkp 3]
    nlinarith [mul_pos hkp hv1p]
  have hv1one : v1 < 1 := by nlinarith
  have hpt : ∀ᵐ v ∂lam, (Ioc (v1 / 2) v1).indicator (fun _ => ENNReal.ofReal (c / 2 * w x k / v1)) v ≤
      ENNReal.ofReal v⁻¹ * E k v (fun y H => evw x t (4 * M1 * t) (y / v ^ 2) ((H + y) / v ^ 2)) := by
    filter_upwards [ae_lam] with v hv
    by_cases hvm : v ∈ Ioc (v1 / 2) v1
    · rw [indicator_of_mem hvm]
      have hvp := hv.1
      have hkv : k * v ≤ 1 := le_trans (by gcongr; exact hvm.2) hv1k.le
      have h2 := hlow x hx k (by omega) v hvp hv.2 hkv
      have h3 := hfar x hx k hk1 v hvp hv.2 (M1 * k)
      have hv2u : t * v ^ 2 ≤ k := by
        have : v ^ 2 ≤ k / t := by rw [← Real.sq_sqrt (show 0 ≤ (k : ℝ) / t by positivity)]; gcongr; exact hvm.2
        rw [le_div_iff₀ htp] at this; linarith
      have hv2l : k ≤ 4 * (t * v ^ 2) := by
        have : k / t ≤ (2 * v) ^ 2 := by
          rw [← Real.sq_sqrt (show 0 ≤ (k : ℝ) / t by positivity)]; gcongr; linarith [hvm.1]
        rw [div_le_iff₀ htp] at this; linarith
      have hsplit : E k v (ev (ax x)) ≤
          E k v (fun y H => evw x t (4 * M1 * t) (y / v ^ 2) ((H + y) / v ^ 2)) +
          E k v (fun y H => if ax x * H < y ∧ M1 * k ≤ H + y then 1 else 0) := by
        have hme : Measurable (Function.uncurry fun y H : ℝ =>
            evw x t (4 * M1 * t) (y / v ^ 2) ((H + y) / v ^ 2)) := by
          refine (meas_evw x t (4 * M1 * t)).comp
            (f := fun p : ℝ × ℝ => (p.1 / v ^ 2, (p.2 + p.1) / v ^ 2)) ?_
          fun_prop
        rw [← E_add k v hme]
        refine E_mono_on hk1 v fun y H hy hH => ?_
        rw [ev]
        by_cases h : ax x * H < y
        · rw [ite_eq_left h]
          by_cases h' : M1 * k ≤ H + y
          · rw [ite_eq_left ⟨h, h'⟩]; exact le_add_self
          · push Not at h'
            have : evw x t (4 * M1 * t) (y / v ^ 2) ((H + y) / v ^ 2) = 1 := by
              refine ite_eq_left ((evw_iff hx'.2 hvp).2 ⟨h, by linarith, h'.le.trans ?_⟩)
              have := mul_le_mul_of_nonneg_left hv2l (by linarith : 0 ≤ M1)
              linarith
            rw [this]; exact le_self_add
        · rw [ite_eq_right h]; exact zero_le
      have h4 : rho x ^ k * Real.exp (C2 * k - η * (M1 * k)) ≤ c / 2 * w x k := by
        have e1 : C2 * k - η * (M1 * k) ≤ -(k : ℝ) + -(2 / c) := by
          have : η * M1 = C2 + 2 + 2 / c + η := by rw [hM1]; field_simp
          have h5 : η * (M1 * k) = (C2 + 2 + 2 / c + η) * k := by rw [← this]; ring
          have h6 : 2 / c ≤ 2 / c * k := le_mul_of_one_le_right (by positivity) (by linarith)
          have h7 : 0 ≤ η * k := by positivity
          rw [h5]; nlinarith
        have e2 : Real.exp (-(2 / c)) ≤ c / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
          linarith [Real.add_one_le_exp (2 / c)]
        rw [w_eq hx'.1 hx'.2]
        calc _ ≤ rho x ^ k * (Real.exp (-(k : ℝ)) * Real.exp (-(2 / c))) := by
              rw [← Real.exp_add]; gcongr
          _ ≤ rho x ^ k * (1 / √k * (c / 2)) := by gcongr; exact exp_neg_le_inv_sqrt hk1
          _ = _ := by ring
      have h5 : ENNReal.ofReal (c / 2 * w x k) ≤
          E k v (fun y H => evw x t (4 * M1 * t) (y / v ^ 2) ((H + y) / v ^ 2)) := by
        have h6 := h2.trans (hsplit.trans (add_le_add_right (h3.trans (ENNReal.ofReal_le_ofReal h4)) _))
        have h7 : ENNReal.ofReal (c * w x k) = ENNReal.ofReal (c / 2 * w x k) + ENNReal.ofReal (c / 2 * w x k) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        rw [h7] at h6
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h6
      calc _ = ENNReal.ofReal v1⁻¹ * ENNReal.ofReal (c / 2 * w x k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
        _ ≤ _ := by gcongr; exact hvm.2
    · rw [indicator_of_notMem hvm]; exact zero_le
  refine le_trans (le_of_eq ?_) (lintegral_mono_ae hpt)
  have hv12 : 0 < v1 / 2 := by positivity
  rw [lintegral_indicator_const measurableSet_Ioc, lam, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 (show Ioc (v1 / 2) v1 ⊆ Ioo 0 1 from
      fun v hv => ⟨hv12.trans hv.1, hv.2.trans_lt hv1one⟩), Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; ring

end ExcursionCoverage
