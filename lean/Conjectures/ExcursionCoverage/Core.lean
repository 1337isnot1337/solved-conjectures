import Conjectures.ExcursionCoverage.Rest
import Conjectures.ExcursionCoverage.Rate

/-! # The sharp estimate for the normalized pieces

`E k τ` is the joint law of the sum `y` of the small pieces and the sum `H` of the `k` largest ones,
both divided by the `k`th largest. We estimate the probability of `a H < y`, that is, of
`y > x (y + H)`. -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- The uniform constants attached to a compact subinterval of `(0, 1)`. -/
lemma setup {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ s1 δ e C θ0 θ1 m : ℝ, 0 < s1 ∧ 0 < δ ∧ 0 < e ∧ 0 < C ∧ 0 < θ0 ∧ 0 < θ1 ∧ 0 < m ∧
      ∀ x ∈ Icc x0 x1, ∃ s : ℝ, 0 < s ∧ s ≤ s1 ∧ θ0 ≤ ax x * s ∧ ax x * s ≤ θ1 ∧
        B s ≤ 1 - δ ∧ m ≤ F (ax x * s) ∧ m ≤ rho x ∧ F (ax x * s) / (1 - B s) = rho x ∧
        ∀ h, |h| ≤ e → 0 ≤ s + h ∧ B (s + h) ≤ 1 - δ ∧ 0 ≤ ax x * (s + h) ∧
          ax x * |h| ≤ θ1 ∧ m ≤ F (ax x * (s + h)) ∧
          F (ax x * (s + h)) / (1 - B (s + h)) ≤ rho x * (1 + C * h ^ 2) := by
  obtain ⟨s0, s1, δ, hs0, hs01, hδ, hB, hopt⟩ := opt h0 h01 h1
  obtain ⟨e, C, he, hes, hC, hq⟩ := mx_quad h0 h01 h1 hs0 hs01 hδ hB
  have ha0 := ax_pos h0 (h01.trans_lt h1)
  have ha1 : 0 < ax x1 := ax_pos (h0.trans_le h01) h1
  have hs1 := hs0.trans_le hs01
  have hm := F_pos (t := ax x1 * (2 * s1)) (by positivity)
  refine ⟨s1, δ / 2, e, C, ax x0 * s0, ax x1 * s1, F (ax x1 * (2 * s1)), hs1, by positivity, he, hC,
    by positivity, by positivity, hm, fun x hx => ?_⟩
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hax := ax_pos hx'.1 hx'.2
  have hax1 := ax_mono hx'.1.le hx.2 h1
  have hax0 := ax_mono h0.le hx.1 hx'.2
  obtain ⟨s, hs, e1, -, hmin⟩ := hopt x hx
  have hsp := hs0.trans_le hs.1
  have hF1 : ∀ t, 0 ≤ t → t ≤ 2 * s1 → F (ax x1 * (2 * s1)) ≤ F (ax x * t) := fun t ht ht' =>
    F_anti (by positivity) (mul_le_mul hax1 ht' ht ha1.le)
  have hBs : B s ≤ 1 - δ := (B_mono hsp.le hs.2).trans hB
  have hmF := hF1 s hsp.le (by linarith [hs.2])
  refine ⟨s, hsp, hs.2, mul_le_mul hax0 hs.1 hs0.le hax.le, mul_le_mul hax1 hs.2 hsp.le ha1.le,
    by linarith, hmF, ?_, e1, fun h hh => ?_⟩
  · rw [← e1, mx, le_div_iff₀ (by linarith)]
    have := B_nonneg hsp.le
    change _ ≤ F (ax x * s); nlinarith
  · obtain ⟨k1, k2⟩ := hq x hx s hs e1 hmin h hh
    have hh' := abs_le.1 (hh.trans hes)
    have hsh : 0 ≤ s + h := by linarith [hs.1]
    refine ⟨hsh, k1, by positivity, ?_, hF1 _ hsh (by linarith [hs.2, hs.1]), k2⟩
    exact mul_le_mul hax1 ((hh.trans hes).trans (by linarith)) (abs_nonneg h) ha1.le

/-- The event `a H < y`. -/
noncomputable def ev (a : ℝ) (y H : ℝ) : ℝ≥0∞ := if a * H < y then 1 else 0

lemma meas_ev (a : ℝ) : Measurable (Function.uncurry (ev a)) :=
  Measurable.ite (measurableSet_lt (measurable_snd.const_mul a) measurable_fst) measurable_const
    measurable_const

lemma Mt_le {τ s δ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s) (hδ : 0 < δ) (hB : B s ≤ 1 - δ) :
    0 < 1 / (1 - Bt τ s) ∧ 1 / (1 - Bt τ s) ≤ 1 / (1 - B s) := by
  have h := (Bt_bounds hτ hτ1 hs).1
  have h1 : 0 < 1 - B s := by linarith
  exact ⟨one_div_pos.2 (by linarith), one_div_le_one_div_of_le h1 (by linarith)⟩

lemma w_eq {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (k : ℕ) : w x k = rho x ^ k / √k := by
  rw [w, ← exp_neg_rate h0 h1, ← Real.exp_nat_mul]; ring_nf

/-- The joint law under the tilt at `s`, for functions of `z - Σ` with `z = (y - a) / a`. -/
lemma E_tilt (k : ℕ) (τ : ℝ) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    E k τ (fun y H => ENNReal.ofReal (Real.exp (s * y - a * s * H)) * φ (y - a * H)) =
      ENNReal.ofReal (Real.exp (-(a * s))) *
      ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) *
        G (T (a * s)) (k - 1) (fun t => φ (a * ((y - a) / a - t.sum))) ∂rest k τ := by
  have hθ : 0 ≤ a * s := by positivity
  rw [E, ← lintegral_const_mul']
  · refine lintegral_congr fun y => ?_
    have hm1 : Measurable fun v : ℝ => φ (a * ((y - a) / a - v)) := hφ.comp (by fun_prop)
    rw [← G_tilt (k - 1) hθ hm1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← G_const_mul]
    · refine G_congr _ _ fun t _ => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
      congr 2
      · congr 1; ring
      · field_simp; ring
    · intro q
      have h1 : Measurable fun v : ℝ => ENNReal.ofReal (Real.exp (-(a * s * v))) := by fun_prop
      exact (h1.comp (measurable_sumJ q)).mul (hm1.comp (measurable_sumJ q))
  · exact ENNReal.ofReal_ne_top

/-- The sharp upper bound, uniform in `τ`. -/
lemma core_upper {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ C > 0, ∀ x ∈ Icc x0 x1, ∀ k : ℕ, 1 ≤ k → ∀ τ, 0 < τ → τ < 1 →
      E k τ (ev (ax x)) ≤ ENNReal.ofReal (C * w x k) := by
  obtain ⟨s1, δ, e, C, θ0, θ1, m, hs1, hδ, he, hC, hθ0, hθ1, hm, hall⟩ := setup h0 h01 h1
  obtain ⟨C1, hC1, hsm⟩ := smooth_upper θ1
  set N := 1 / (1 - Real.exp (-θ0)) with hN
  have hN1 : 0 < 1 - Real.exp (-θ0) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hθ0); linarith
  have hNp : 0 < N := by positivity
  refine ⟨N * C1 / m, by positivity, fun x hx k hk τ hτ hτ1 => ?_⟩
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hax := ax_pos hx'.1 hx'.2
  obtain ⟨s, hs, hss1, hθ0', hθ1', hB, hmF, hmρ, hρ, -⟩ := hall x hx
  set a := ax x with ha
  set θ := a * s with hθ
  have hθp : 0 < θ := hθ0.trans_le hθ0'
  -- write the event with the exponential tilt
  set φ : ℝ → ℝ≥0∞ := fun z => if 0 < z then ENNReal.ofReal (Real.exp (-(s * z))) else 0 with hφ
  have hφm : Measurable φ := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have e1 : E k τ (ev a) = E k τ (fun y H => ENNReal.ofReal (Real.exp (s * y - a * s * H)) *
      φ (y - a * H)) := by
    congr 1; ext y H
    rw [ev, hφ]; dsimp only
    by_cases h : a * H < y
    · rw [ite_eq_left h, ite_eq_left (by linarith), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, show s * y - a * s * H + -(s * (y - a * H)) = 0 by ring]; simp
    · rw [ite_eq_right h, ite_eq_right (by linarith), mul_zero]
  rw [e1, E_tilt k τ hs.le hax hφm]
  have e2 : ∀ y : ℝ, G (T θ) (k - 1) (fun t => φ (a * ((y - a) / a - t.sum))) ≤
      ENNReal.ofReal N * ENNReal.ofReal (C1 * (F θ ^ (k - 1) / √k)) := by
    intro y
    have h2 := hsm θ hθp.le hθ1' (k - 1) (fun v => φ (a * ((y - a) / a - v))) (ENNReal.ofReal N)
      (hφm.comp (by fun_prop)) ?_
    · rwa [show ((k - 1 : ℕ) : ℝ) + 1 = k by rw [Nat.cast_sub hk]; push_cast; ring] at h2
    · -- a geometric series along the integer translates
      intro z n
      have key : ∀ (n : ℕ) (v : ℝ), ∑ i ∈ Finset.range n, φ (a * (v - i)) ≤ ENNReal.ofReal N := by
        have hgeo : Real.exp (-θ) * N + 1 ≤ N := by
          have : Real.exp (-θ) ≤ Real.exp (-θ0) := Real.exp_le_exp.2 (by linarith)
          have h3 : N * (1 - Real.exp (-θ0)) = 1 := by rw [hN]; field_simp
          nlinarith
        -- a stronger bound with the position of `v`
        have strong : ∀ (n : ℕ) (v : ℝ), 0 < v - (n - 1) →
            ∑ i ∈ Finset.range n, φ (a * (v - i)) ≤
              ENNReal.ofReal (Real.exp (-(s * (a * (v - (n - 1))))) * N) := by
          intro n
          induction n with
          | zero => intro v _; simp
          | succ n ih =>
            intro v hv
            push_cast at hv ⊢
            rw [add_sub_cancel_right] at hv ⊢
            rw [Finset.sum_range_succ]
            refine (add_le_add (ih v (by linarith)) (le_refl _)).trans ?_
            have e4 : φ (a * (v - n)) = ENNReal.ofReal (Real.exp (-(s * (a * (v - n))))) := by
              rw [hφ]; exact ite_eq_left (by positivity)
            rw [e4, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            have e5 : Real.exp (-(s * (a * (v - (n - 1))))) =
                Real.exp (-(s * (a * (v - n)))) * Real.exp (-θ) := by
              rw [← Real.exp_add, hθ]; congr 1; ring
            rw [e5]
            have := Real.exp_pos (-(s * (a * (v - n))))
            nlinarith
        intro n
        induction n with
        | zero => intro v; simp
        | succ n ih =>
          intro v
          by_cases hv : 0 < v - n
          · refine (strong (n + 1) v (by push_cast; linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
            refine mul_le_of_le_one_left hNp.le (Real.exp_le_one_iff.2 ?_)
            push_cast; rw [add_sub_cancel_right]
            have : 0 < s * (a * (v - n)) := by positivity
            linarith
          · rw [Finset.sum_range_succ]
            have : φ (a * (v - n)) = 0 := by
              rw [hφ]; refine ite_eq_right ?_
              push Not at hv ⊢
              exact mul_nonpos_of_nonneg_of_nonpos hax.le hv
            rw [this, add_zero]; exact ih v
      have := key n ((y - a) / a - z)
      simpa only [sub_sub] using this
  have hBt := Mt_le hτ hτ1 hs.le hδ hB
  have hF := F_pos hθp.le
  calc _ ≤ ENNReal.ofReal (Real.exp (-θ)) * ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) *
        (ENNReal.ofReal N * ENNReal.ofReal (C1 * (F θ ^ (k - 1) / √k))) ∂rest k τ := by
        gcongr with y; exact e2 y
    _ = ENNReal.ofReal (Real.exp (-θ) * ((1 / (1 - Bt τ s)) ^ k *
        (N * (C1 * (F θ ^ (k - 1) / √k))))) := by
        rw [lintegral_mul_const _ (by fun_prop), rest_mgf hk hτ hτ1 hs.le (by linarith),
          ← ENNReal.ofReal_mul hNp.le, ← ENNReal.ofReal_mul (by have := hBt.1; positivity),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [w_eq hx'.1 hx'.2, ← hρ]
        have h3 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have h4 : (1 / (1 - Bt τ s)) ^ k ≤ (1 / (1 - B s)) ^ k :=
          pow_le_pow_left₀ hBt.1.le hBt.2 k
        have h5 : F θ ^ (k - 1) ≤ F θ ^ k / m := by
          rw [le_div_iff₀ hm]
          calc _ ≤ F θ ^ (k - 1) * F θ := by gcongr
            _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hk]
        have hp1 : 0 ≤ (1 / (1 - Bt τ s)) ^ k := by have := hBt.1; positivity
        have hp2 : 0 < 1 - B s := by linarith
        calc _ ≤ 1 * ((1 / (1 - B s)) ^ k * (N * (C1 * (F θ ^ k / m / √k)))) := by gcongr
          _ = _ := by rw [div_pow, div_pow, one_pow]; field_simp

/-- The large values of the total `H + y` contribute an exponentially small amount. -/
lemma core_far {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ C > 0, ∃ η > 0, ∀ x ∈ Icc x0 x1, ∀ k : ℕ, 1 ≤ k → ∀ τ, 0 < τ → τ < 1 → ∀ M : ℝ,
      E k τ (fun y H => if ax x * H < y ∧ M ≤ H + y then 1 else 0) ≤
        ENNReal.ofReal (rho x ^ k * Real.exp (C * k - η * M)) := by
  obtain ⟨s1, δ, e, C, θ0, θ1, m, hs1, hδ, he, hC, hθ0, hθ1, hm, hall⟩ := setup h0 h01 h1
  set η := min e (θ0 / 2) with hη
  have hη0 : 0 < η := by positivity
  set C' := |Real.log (1 / (δ * m))| + 1 with hC'
  refine ⟨C', by positivity, η, hη0, fun x hx k hk τ hτ hτ1 M => ?_⟩
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hax := ax_pos hx'.1 hx'.2
  obtain ⟨s, hs, hss1, hθ0', hθ1', hB, hmF, hmρ, hρ, hh⟩ := hall x hx
  obtain ⟨g1, g2, -⟩ := hh η (by rw [abs_of_pos hη0]; exact min_le_left _ _)
  have hθ' : 0 ≤ ax x * s - η := by
    have : η ≤ θ0 / 2 := min_le_right _ _
    linarith
  have hBt := Mt_le hτ hτ1 g1 hδ g2
  calc _ ≤ E k τ (fun y H => ENNReal.ofReal (Real.exp (-(η * M))) *
        ENNReal.ofReal (Real.exp ((s + η) * y - (ax x * s - η) * H))) := by
        refine E_mono k τ fun y H => ?_
        split_ifs with h
        · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
          nlinarith [mul_nonneg hs.le (sub_nonneg.2 h.1.le), mul_nonneg hη0.le (sub_nonneg.2 h.2)]
        · exact zero_le
    _ = ENNReal.ofReal (Real.exp (-(η * M)) * ((1 / (1 - Bt τ (s + η))) ^ k *
        (F (ax x * s - η) ^ (k - 1) * Real.exp (-(ax x * s - η))))) := by
        have hme : Measurable (Function.uncurry fun y H : ℝ =>
            ENNReal.ofReal (Real.exp ((s + η) * y - (ax x * s - η) * H))) := by
          unfold Function.uncurry; fun_prop
        rw [E_const_mul k τ _ hme, E_exp hk hτ hτ1 g1 (by linarith) hθ',
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : Real.exp (-(ax x * s - η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have h4 : F (ax x * s - η) ^ (k - 1) ≤ 1 := pow_le_one₀ (F_pos hθ').le (F_le_one hθ')
        have h5 : 1 / (1 - Bt τ (s + η)) ≤ 1 / δ :=
          hBt.2.trans (one_div_le_one_div_of_le hδ (by linarith))
        have h6 : (1 / (1 - Bt τ (s + η))) ^ k ≤ (1 / δ) ^ k := by
          have := hBt.1.le; gcongr
        have hρ0 : 0 < rho x := hm.trans_le hmρ
        have h7 : (1 / δ) ^ k ≤ rho x ^ k * Real.exp (C' * k) := by
          have e1 : 1 / δ ≤ rho x * Real.exp C' := by
            have e2 : 1 / (δ * m) ≤ Real.exp C' := by
              rw [← Real.log_le_iff_le_exp (by positivity)]
              exact (le_abs_self _).trans (by linarith)
            calc 1 / δ = m * (1 / (δ * m)) := by field_simp
              _ ≤ _ := by gcongr
          calc _ ≤ (rho x * Real.exp C') ^ k := by gcongr
            _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        have h8 : 0 ≤ F (ax x * s - η) ^ (k - 1) := pow_nonneg (F_pos hθ').le _
        have h9 : 0 ≤ (1 / (1 - Bt τ (s + η))) ^ k := pow_nonneg hBt.1.le _
        calc _ ≤ Real.exp (-(η * M)) * ((1 / δ) ^ k * (1 * 1)) := by gcongr
          _ = Real.exp (-(η * M)) * (1 / δ) ^ k := by ring
          _ ≤ Real.exp (-(η * M)) * (rho x ^ k * Real.exp (C' * k)) := by gcongr
          _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

end ExcursionCoverage
