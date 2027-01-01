import Conjectures.SphericalCapDiscrepancy.Master

/-!
# The local comparison, estimate (9)

For every interval of length at most `w / n`, the integral of `H_p` over it, times
`1 - C n / w²`, is at most the excess of `∫ H_p` over its minimum `M_n` plus `C w / n`.
-/

namespace SphericalCapDiscrepancy

open Real Polynomial Set MeasureTheory intervalIntegral

variable {n : ℕ}

/-- `M_n` of the written proof, expressed through the minimum `A_n`. -/
noncomputable def Mn (n : ℕ) : ℝ := log (Amin n) - n * (log 2 - 1 / 2)

/-- The amplitude constant of the added monomials. -/
noncomputable def lam0 : ℝ := 1 / (2 * (12 * exp 14 + 72))

lemma lam0_pos : 0 < lam0 := by unfold lam0; positivity

/-- The amplitudes of the monomials at the arcsine grid. -/
noncomputable def gamp {w : ℝ} (M : Mult w) (n i : ℕ) : ℝ := lam0 * M.ρ (gridk n i)

lemma gamp_pos {w : ℝ} (M : Mult w) (n i : ℕ) : 0 < gamp M n i := mul_pos lam0_pos (M.pos _)

lemma sum_gamp_le (hn : 1 ≤ n) {w : ℝ} (hw : √n ≤ w) (M : Mult w) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ i : Fin (gridm n + 1), gamp M n i * em n (gridk n i) t
      ≤ lam0 * (12 * exp 14) * M.ρ (n * t) := by
  have h := mul_le_mul_of_nonneg_left (sum_grid_le hn hw M ht) lam0_pos.le
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun i => lam0 * (M.ρ (gridk n i) * em n (gridk n i) t))] at h
  refine le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) (h.trans_eq (by ring))
  unfold gamp; ring

lemma exists_gamp_ge (hn : 1 ≤ n) {w : ℝ} (hw : √n ≤ w) (M : Mult w) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin (gridm n + 1), |(gridk n i : ℝ) - n * t| ≤ 4 * √n ∧
      lam0 / (75 * exp 5) * M.ρ (n * t) ≤ gamp M n i * em n (gridk n i) t := by
  obtain ⟨i, hi, h1, h2⟩ := exists_grid_ge hn hw M ht
  refine ⟨⟨i, Finset.mem_range.1 hi⟩, h1, ?_⟩
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ lam0 / (75 * exp 5) from
    div_nonneg lam0_pos.le (by positivity))
  refine this.trans_eq ?_
  unfold gamp
  field_simp

lemma Mn_le_of_poly {Z : ℂ[X]} (hZ : Z ≠ 0) (hdeg : Z.natDegree ≤ n)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n Z t φ‖ ≤ 1) :
    Mn n ≤ -∫ t in (0 : ℝ)..1, Jt n Z t := by
  obtain ⟨X, h, -⟩ := exists_tuple_log_le hZ hdeg h1
  have := log_le_log (Amin_pos n) (Amin_le X)
  unfold Mn
  linarith

lemma clamp_sub_le {x y : ℝ} (h : x ≤ y) : clamp y - clamp x ≤ y - x := by
  unfold clamp
  have a : min 1 y - min 1 x ≤ y - x := by
    rcases le_total 1 x with h1 | h1
    · rw [min_eq_left h1, min_eq_left (h1.trans h)]; linarith
    · rw [min_eq_right h1]; linarith [min_le_right 1 y]
  have b : min 1 x ≤ min 1 y := min_le_min le_rfl h
  rcases le_total (min 1 x) 0 with h1 | h1
  · rw [max_eq_left h1]
    rcases le_total (min 1 y) 0 with h2 | h2
    · rw [max_eq_left h2]; linarith
    · rw [max_eq_right h2]
      have : min 1 x = x := by
        refine min_eq_right ?_
        by_contra c
        rw [not_le] at c
        rw [min_eq_left c.le] at h1
        linarith
      linarith [min_le_right 1 y]
  · rw [max_eq_right h1, max_eq_right (h1.trans b)]; exact a

/-- Estimate (9). -/
theorem local_comparison : ∃ C K : ℝ, 0 ≤ C ∧ 100 ≤ K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p ≠ 0 → p.natDegree ≤ n →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1) →
    ∀ w : ℝ, K * √n ≤ w → w ≤ n → C * (n / w ^ 2) ≤ 1 / 2 ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a ≤ w / n →
        (1 - C * (n / w ^ 2)) * ∫ t in a..b, Hp n p t
          ≤ ((∫ t in (0 : ℝ)..1, Hp n p t) - Mn n) + C * w / n := by
  have lam_pos : 0 < lam0 / (75 * exp 5) := div_pos lam0_pos (by positivity)
  obtain ⟨C0, K0, C00, K100, E⟩ := master lam_pos
  set g : ℝ := log (lam0 / (75 * exp 5) * hp 5) with hg
  have g0 : g ≤ 0 := by
    refine log_nonpos (mul_nonneg lam_pos.le (hp_pos 5).le) ?_
    have a : lam0 / (75 * exp 5) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : lam0 ≤ 1 := by
        unfold lam0
        rw [div_le_one (by positivity)]
        linarith [exp_pos 14]
      linarith [one_le_exp (show (0 : ℝ) ≤ 5 by norm_num)]
    exact (mul_le_of_le_one_left (hp_pos 5).le a).trans (hp_five_le.trans (by norm_num))
  set C1 : ℝ := C0 - 12 * g with hC1
  have C10 : 0 ≤ C1 := by rw [hC1]; linarith
  have C01 : C0 ≤ C1 := by rw [hC1]; linarith
  refine ⟨C1, max K0 (2 * C1 + 1), C10, le_trans K100 (le_max_left _ _), ?_⟩
  intro n hn p p0 pdeg hp1' w hK hwn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  have hK0 : K0 * √n ≤ w := le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) sn.le) hK
  have hK1 : (2 * C1 + 1) * √n ≤ w :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) sn.le) hK
  have hw : 0 < w := lt_of_lt_of_le (mul_pos (by linarith) sn) hK1
  have snw : √n ≤ w := le_trans (le_mul_of_one_le_left sn.le (by linarith)) hK1
  have small : C1 * (n / w ^ 2) ≤ 1 / 2 := by
    have a := pow_le_pow_left₀ (mul_nonneg (by linarith) sn.le) hK1 2
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)] at a
    have b : 2 * C1 * n ≤ (2 * C1 + 1) ^ 2 * n :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n)
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hw 2)]
    linarith
  refine ⟨small, fun a ha b hb hab hlen => ?_⟩
  set H := Hp n p with hH
  have Hint : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, IntervalIntegrable H volume a b :=
    fun a ha b hb => intervalIntegrable_Hp p0 pdeg ha hb
  have H0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ H y := fun y hy => Hp_nonneg hp1' hy
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set V : Set ℝ := {v | ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, a ≤ b ∧ b - a ≤ w / n ∧
    v = ∫ t in a..b, H t} with hV
  have Vb : BddAbove V := by
    refine ⟨∫ t in (0 : ℝ)..1, H t, ?_⟩
    rintro v ⟨a, ha, b, hb, hab, -, rfl⟩
    refine integral_mono_interval ha.1 hab hb.2 ?_ (Hint 0 z0 1 o1)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy => ?_)
    exact H0 y (Ioc_subset_Icc_self hy)
  have V0 : (0 : ℝ) ∈ V :=
    ⟨0, z0, 0, z0, le_rfl, by rw [sub_self]; positivity, integral_same.symm⟩
  set Sv := sSup V with hSv
  have S0 : 0 ≤ Sv := le_csSup Vb V0
  have hS : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a ≤ w / n →
      ∫ t in a..b, H t ≤ Sv := fun a ha b hb h1 h2 => le_csSup Vb ⟨a, ha, b, hb, h1, h2, rfl⟩
  have main : Sv ≤ ((∫ t in (0 : ℝ)..1, H t) - Mn n) + C1 * (n / w ^ 2) * Sv + C1 * w / n := by
    refine csSup_le ⟨0, V0⟩ ?_
    rintro v ⟨a, ha, b, hb, hab, hlen, rfl⟩
    set c : ℝ := n * ((a + b) / 2) with hc
    set M := twoSided hw c w hw.le with hM
    obtain ⟨z, hz, h⟩ := E n hn p p0 pdeg hp1' w hw hK0 hwn c w hw.le Sv hS
      (Fin (gridm n + 1)) (fun i => gridk n i) (fun i => gamp M n i)
      (fun i => gridk_le n i) (fun i => gamp_pos M n i)
      (fun t ht => by
        refine (sum_gamp_le hn snw M ht).trans ?_
        have a : lam0 * (12 * exp 14) ≤ 1 / 2 := by
          unfold lam0
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith [exp_pos 14]
        refine (mul_le_mul_of_nonneg_right a (M.pos _).le).trans_eq ?_
        ring)
      (fun t ht _ => by
        obtain ⟨i, -, hi⟩ := exists_gamp_ge hn snw M (Ioo_subset_Icc_self ht)
        exact ⟨i, hi⟩)
      (fun _ => g) continuous_const
      (fun t ht => by
        have tI : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt (clamp_mem _).1 ht.1, lt_of_lt_of_le ht.2 (clamp_mem _).2⟩
        obtain ⟨i, -, hi⟩ := exists_gamp_ge hn snw M (Ioo_subset_Icc_self tI)
        refine ⟨i, log_le_log (mul_pos lam_pos (hp_pos 5))
          (le_trans (mul_le_mul_of_nonneg_left ?_ lam_pos.le) hi)⟩
        rw [twoSided_ρ]
        refine hp_antitone ?_
        rw [div_le_iff₀ hw]
        have x1 : (c - w - 5 * w) / n < t := by
          have h1 := ht.1
          unfold clamp at h1
          have h2 := lt_of_le_of_lt (le_max_right _ _) h1
          rcases min_lt_iff.1 h2 with h3 | h3
          · exact absurd h3 (not_lt.2 tI.2.le)
          · exact h3
        have x2 : t < (c + w + 5 * w) / n := by
          have h1 := ht.2
          unfold clamp at h1
          rcases lt_max_iff.1 h1 with h3 | h3
          · exact absurd h3 (not_lt.2 tI.1.le)
          · exact lt_of_lt_of_le h3 (min_le_right _ _)
        rw [div_lt_iff₀ hn'] at x1
        rw [lt_div_iff₀ hn'] at x2
        have : |n * t - c| ≤ 6 * w := abs_le.2 ⟨by linarith, by linarith⟩
        linarith)
    obtain ⟨Z0, Zdeg, Z1, hZ⟩ := h _ rfl
    have MZ := Mn_le_of_poly Z0 Zdeg Z1
    set α := clamp ((c - w - 5 * w) / n) with hα
    set β := clamp ((c + w + 5 * w) / n) with hβ
    have αI : α ∈ Icc (0 : ℝ) 1 := clamp_mem _
    have βI : β ∈ Icc (0 : ℝ) 1 := clamp_mem _
    have len : β - α ≤ 12 * (w / n) := by
      refine (clamp_sub_le (div_le_div_of_nonneg_right (by linarith) hn'.le)).trans_eq ?_
      ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hZ
    have G : -((β - α) * g) ≤ -(12 * g) * w / n := by
      have := mul_le_mul_of_nonneg_right len (neg_nonneg.2 g0)
      have e : 12 * (w / n) * -g = -(12 * g) * w / n := by ring
      linarith
    -- the interval lies between the images of the endpoints
    have half : w / n / 2 ≤ w / n := by
      have : 0 ≤ w / n := by positivity
      linarith
    have far : ∀ t : ℝ, 6 * w ≤ |n * t - c| → M.ρ (n * t) ≤ 1 / 2 := by
      intro t h
      rw [hM, twoSided_ρ]
      refine le_trans (hp_antitone ?_) hp_five_le
      rw [le_div_iff₀ hw]
      linarith
    have hw100 : 100 * √n ≤ w := le_trans (mul_le_mul_of_nonneg_right K100 sn.le) hK0
    have ea : (n : ℝ) * a = c - n * (b - a) / 2 := by rw [hc]; ring
    have eb : (n : ℝ) * b = c + n * (b - a) / 2 := by rw [hc]; ring
    have nl : n * (b - a) ≤ w := by
      rw [le_div_iff₀ hn'] at hlen
      linarith
    have Ta : Tfun M n α ≤ a := by
      rcases αI.1.eq_or_lt with h | h
      · rw [← h, Tfun_zero]; exact ha.1
      have x := le_of_clamp_pos h
      rw [← hα, le_div_iff₀ hn'] at x
      have s := far α (le_trans (by linarith) (neg_le_abs _))
      have d := (abs_le.1 (change_of_radius M hn hw100 hwn αI s).2.2.2.1).2
      refine le_of_mul_le_mul_left ?_ hn'
      linarith
    have Tb : b ≤ Tfun M n β := by
      rcases βI.2.eq_or_lt with h | h
      · rw [h, Tfun_one]; exact hb.2
      have x := le_of_clamp_lt_one h
      rw [← hβ, div_le_iff₀ hn'] at x
      have s := far β (le_trans (by linarith) (le_abs_self _))
      have d := (abs_le.1 (change_of_radius M hn hw100 hwn βI s).2.2.2.1).1
      refine le_of_mul_le_mul_left ?_ hn'
      linarith
    have Tα : Tfun M n α ∈ Icc (0 : ℝ) 1 := Tt_mem αI.1 αI.2 _
    have Tβ : Tfun M n β ∈ Icc (0 : ℝ) 1 := Tt_mem βI.1 βI.2 _
    have mono : ∫ t in a..b, H t ≤ ∫ t in Tfun M n α..Tfun M n β, H t := by
      refine integral_mono_interval Ta hab Tb ?_ (Hint _ Tα _ Tβ)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy => ?_)
      exact H0 y ⟨Tα.1.trans hy.1.le, hy.2.trans Tβ.2⟩
    have c1 : C0 * (n / w ^ 2) * Sv ≤ C1 * (n / w ^ 2) * Sv :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C01 (by positivity)) S0
    have e : C1 * w / n = C0 * w / n + -(12 * g) * w / n := by rw [hC1]; ring
    linarith
  have m := mul_le_mul_of_nonneg_left (hS a ha b hb hab hlen)
    (show 0 ≤ 1 - C1 * (n / w ^ 2) by linarith)
  linarith

end SphericalCapDiscrepancy
