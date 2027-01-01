import Conjectures.SphericalCapDiscrepancy.ConstructionBounds

/-!
# The construction

Section 5 of the written proof: starting from a minimiser, the coefficient band about
the middle degree is widened to `q` and two monomials at its edges force `⌊n/2⌋ + q`
zeros into a cap.
-/

namespace SphericalCapDiscrepancy

open Real Polynomial Set MeasureTheory intervalIntegral

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
-- one long construction
/-- The polynomial construction and its consequences for tuples. -/
theorem construction : ∃ C K : ℝ, 0 ≤ C ∧ 100 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ w q : ℕ,
    K * √n ≤ w → (w : ℝ) ≤ 2 * K * √n → 2 * w ≤ q → 4 * (q + 6 * w) ≤ n →
    ∃ X : Fin n → S2,
      log (Pmax X) - log (Amin n)
        ≤ 2 * (q : ℝ) ^ 3 / (3 * n ^ 2) + C * (q / n + (q : ℝ) ^ 5 / n ^ 4) ∧
      n / 2 + q ≤ capCount X south ((((n / 2 : ℕ) : ℝ) + w) / n) := by
  have lam_pos : 0 < lam0 / (75 * exp 5) := div_pos lam0_pos (by positivity)
  obtain ⟨Cm, Km, Cm0, Km100, E⟩ := master lam_pos
  obtain ⟨Cl, Kl, Cl0, Kl100, L⟩ := local_comparison
  obtain ⟨C13, K13, -, K16, E13⟩ := exists_estimate13
  set K : ℝ := max Km (max Kl (max K13 (5 / lam0 + 100))) with hK
  have KKm : Km ≤ K := le_max_left _ _
  have KKl : Kl ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have KK13 : K13 ≤ K :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have Klam : 5 / lam0 + 100 ≤ K :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have K100 : 100 ≤ K := Km100.trans KKm
  set g : ℝ := -log lam0 with hg
  have lam1 : lam0 ≤ 1 := by
    unfold lam0
    rw [div_le_one (by positivity)]
    linarith [exp_pos 14]
  have g0 : 0 ≤ g := neg_nonneg.2 (log_nonpos lam0_pos.le lam1)
  set C : ℝ := 14 * g + 144 * K ^ 2 + 2 * Cm * Cl + (Cm + 2 * Cm * Cl) + 100000 * (1 + K ^ 5)
    with hC
  have C0 : 0 ≤ C := by
    have : 0 ≤ Cm * Cl := mul_nonneg Cm0 Cl0
    have : 0 ≤ K ^ 5 := pow_nonneg (by linarith) 5
    have := sq_nonneg K
    rw [hC]; linarith
  refine ⟨C, K, C0, K100, fun n hn w q hw hw2 hq hqn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  have s1 : 1 ≤ √(n : ℝ) := one_le_sqrt.2 hn1
  have ssq : √(n : ℝ) ^ 2 = n := sq_sqrt hn'.le
  have wK : ∀ K' ≤ K, K' * √n ≤ w := fun K' h =>
    le_trans (mul_le_mul_of_nonneg_right h sn.le) hw
  have snw : √n ≤ w := le_trans (le_mul_of_one_le_left sn.le (by linarith)) hw
  have wR0 : (0 : ℝ) < w := lt_of_lt_of_le sn snw
  have w1 : 1 ≤ w := by exact_mod_cast (show (0 : ℝ) < w from wR0)
  have w100 : (100 : ℝ) ≤ w := le_trans (by nlinarith) hw
  have nw : (n : ℝ) ≤ (w : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ sn.le snw 2
    rwa [ssq] at this
  have w2K : (w : ℝ) ^ 2 ≤ 4 * K ^ 2 * n := by
    have := pow_le_pow_left₀ wR0.le hw2 2
    rw [mul_pow, mul_pow, ssq] at this
    linarith only [this]
  have w1R : (1 : ℝ) ≤ w := by exact_mod_cast w1
  have wn : w ≤ n := by omega
  have wnR : (w : ℝ) ≤ n := by exact_mod_cast wn
  set c := n / 2 with hcd
  have c2 : 2 * c ≤ n := by omega
  have c2' : n ≤ 2 * c + 1 := by omega
  have cq : q + 6 * w ≤ c := by omega
  have cqn : c + q + 6 * w ≤ n := by omega
  have qR : 2 * (w : ℝ) ≤ q := by exact_mod_cast hq
  have qnR : 4 * ((q : ℝ) + 6 * w) ≤ n := by exact_mod_cast hqn
  have cqR : (q : ℝ) + 6 * w ≤ c := by exact_mod_cast cq
  have cqnR : (c : ℝ) + q + 6 * w ≤ n := by exact_mod_cast cqn
  have c2R : 2 * (c : ℝ) ≤ n := by exact_mod_cast c2
  have c2R' : (n : ℝ) ≤ 2 * c + 1 := by exact_mod_cast c2'
  -- the minimiser
  obtain ⟨X0, hX0⟩ := exists_Pmax_eq_Amin n
  obtain ⟨p, pdeg, p0, hp1', hJ⟩ := exists_poly_of_tuple X0
  have Btot : ∫ t in (0 : ℝ)..1, Hp n p t = Mn n := by
    rw [integral_Hp_total hJ, hX0, Mn]
  obtain ⟨small, loc⟩ := L n hn p p0 pdeg hp1' w (wK _ KKl) wnR
  set Sv : ℝ := 2 * Cl * w / n with hSv
  have hS : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a ≤ (w : ℝ) / n →
      ∫ t in a..b, Hp n p t ≤ Sv := by
    intro a ha b hb hab hl
    have h := loc a ha b hb hab hl
    rw [Btot, sub_self, zero_add] at h
    have i0 : 0 ≤ ∫ t in a..b, Hp n p t :=
      integral_nonneg hab fun t ht => Hp_nonneg hp1' ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have m := mul_le_mul_of_nonneg_right
      (show 1 / 2 ≤ 1 - Cl * ((n : ℝ) / (w : ℝ) ^ 2) by linarith) i0
    have e : Sv = 2 * (Cl * w / n) := by rw [hSv]; ring
    linarith
  set ℓ : ℝ := (q : ℝ) + w with hℓd
  have ℓ0 : 0 ≤ ℓ := by rw [hℓd]; positivity
  set M := twoSided wR0 (c : ℝ) ℓ ℓ0 with hM
  -- the monomials
  have keep : ∀ i : Fin (gridm n + 1), Decidable ((q : ℝ) + w ≤ |(gridk n i : ℝ) - c|) :=
    fun _ => inferInstance
  set ι := {i : Fin (gridm n + 1) // (q : ℝ) + w ≤ |(gridk n i : ℝ) - c|} ⊕ Bool with hι
  set k : ι → ℕ := Sum.elim (fun i => gridk n i.1) (fun b => cond b (c + q) (c - q)) with hk
  set amp : ι → ℝ := Sum.elim (fun i => gamp M n i.1) (fun _ => lam0) with hamp
  have kn : ∀ i, k i ≤ n := by
    rintro (i | b)
    · exact gridk_le n _
    · cases b <;> simp only [hk, Sum.elim_inr, cond] <;> omega
  have amp0 : ∀ i, 0 < amp i := by
    rintro (i | b)
    · exact gamp_pos M n _
    · exact lam0_pos
  have cqm : (((c - q : ℕ)) : ℝ) = c - q := by rw [Nat.cast_sub (by omega)]
  have ρedge : ∀ z : ℝ, |z - c| = q → M.ρ z = 1 := by
    intro z hz
    rw [hM, twoSided_ρ, hz]
    refine hp_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ wR0.le)
    rw [hℓd]; linarith
  have edge : ∀ (j : ℕ), j ≤ n → |(j : ℝ) - c| = q → ∀ t ∈ Icc (0 : ℝ) 1,
      em n j t ≤ 36 * M.ρ (n * t) := by
    intro j hj hjc t ht
    set x := |(j : ℝ) - n * t| with hx
    have gr := M.growth j (n * t)
    rw [ρedge _ hjc, ← hx] at gr
    have e0 : 0 ≤ em n j t := div_nonneg (by positivity) (Nk_pos hj).le
    set y := x / √n with hy
    have y0 : 0 ≤ y := div_nonneg (abs_nonneg _) sn.le
    have xy : x / w ≤ y := div_le_div_of_nonneg_left (abs_nonneg _) sn snw
    have gau : em n j t ≤ exp (-(y ^ 2 / 5)) := by
      refine (em_le_gauss hn hj ht).trans_eq ?_
      rw [hy, div_pow, ssq, hx, sq_abs]
      congr 1
      field_simp
    have bd : (1 + x / w) ^ 2 * em n j t ≤ 12 := by
      have a : (1 + x / w) ^ 2 ≤ 12 * (y ^ 2 / 5 + 1) := by
        have := pow_le_pow_left₀ (by positivity) (show 1 + x / w ≤ 1 + y by linarith) 2
        nlinarith [sq_nonneg (y - 1)]
      have b := a.trans (mul_le_mul_of_nonneg_left (add_one_le_exp (y ^ 2 / 5)) (by norm_num))
      refine (mul_le_mul b gau e0 (by positivity)).trans_eq ?_
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    have a := mul_le_mul_of_nonneg_right gr e0
    have b := mul_le_mul_of_nonneg_left bd (M.pos (n * t)).le
    linarith
  have abs1 : |(((c + q : ℕ)) : ℝ) - c| = q := by
    push_cast; rw [add_sub_cancel_left, Nat.abs_cast]
  have abs2 : |(((c - q : ℕ)) : ℝ) - c| = q := by
    rw [cqm, sub_sub_cancel_left, abs_neg, Nat.abs_cast]
  have hsum : ∀ t ∈ Icc (0 : ℝ) 1, ∑ i, amp i * em n (k i) t ≤ M.ρ (n * t) / 2 := by
    intro t ht
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [hk, hamp, Sum.elim_inl, Sum.elim_inr, cond]
    have a : ∑ i : {i : Fin (gridm n + 1) // (q : ℝ) + w ≤ |(gridk n i : ℝ) - c|},
          gamp M n i.1 * em n (gridk n i.1) t
        ≤ ∑ i : Fin (gridm n + 1), gamp M n i * em n (gridk n i) t := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin (gridm n + 1) =>
          (q : ℝ) + w ≤ |(gridk n i : ℝ) - c|) (by simp)
        (fun i : Fin (gridm n + 1) => gamp M n i * em n (gridk n i) t)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => ?_
      exact mul_nonneg (gamp_pos M n _).le
        (div_nonneg (by positivity) (Nk_pos (gridk_le n _)).le)
    have b := a.trans (sum_gamp_le hn snw M ht)
    have e1 := mul_le_mul_of_nonneg_left (edge _ (by omega) abs1 t ht) lam0_pos.le
    have e2 := mul_le_mul_of_nonneg_left (edge _ (by omega) abs2 t ht) lam0_pos.le
    have tot : lam0 * (12 * exp 14) * M.ρ (n * t) + (lam0 * (36 * M.ρ (n * t))
        + lam0 * (36 * M.ρ (n * t))) = M.ρ (n * t) / 2 := by
      have : lam0 * (12 * exp 14 + 72) = 1 / 2 := by
        unfold lam0
        have : 12 * exp 14 + 72 ≠ 0 := by positivity
        field_simp
      linear_combination M.ρ (n * t) * this
    linarith
  set δ : ℝ := ((q : ℝ) + 6 * w + 1) / n with hδ
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 27 / 100 := by
    rw [hδ, div_le_iff₀ hn']
    linarith
  have den : 0 < 1 - 4 * δ ^ 2 := by nlinarith
  set G : ℝ → ℝ := fun t => -g - ((q : ℝ) - |n * t - c|) ^ 2 / (n * (1 - 4 * δ ^ 2)) with hG
  have Gc : Continuous G := by rw [hG]; fun_prop
  have αeq : clamp (((c : ℝ) - ℓ - 5 * w) / n) = ((c : ℝ) - q - 6 * w) / n := by
    have e : (c : ℝ) - ℓ - 5 * w = c - q - 6 * w := by rw [hℓd]; ring
    rw [e, clamp, min_eq_right, max_eq_right]
    · exact div_nonneg (by linarith) hn'.le
    · rw [div_le_one hn']; linarith
  have βeq : clamp (((c : ℝ) + ℓ + 5 * w) / n) = ((c : ℝ) + q + 6 * w) / n := by
    have e : (c : ℝ) + ℓ + 5 * w = c + q + 6 * w := by rw [hℓd]; ring
    rw [e, clamp, min_eq_right, max_eq_right]
    · positivity
    · rw [div_le_one hn']; linarith
  obtain ⟨z, hz, h⟩ := E n hn p p0 pdeg hp1' w wR0 (wK _ KKm) wnR c ℓ ℓ0 Sv hS ι k amp kn amp0
    hsum
    (fun t ht hfar => by
      obtain ⟨i, hi1, hi2⟩ := exists_gamp_ge hn snw M (Ioo_subset_Icc_self ht)
      have far : (q : ℝ) + w ≤ |(gridk n i : ℝ) - c| := by
        have a := abs_sub_abs_le_abs_sub ((n : ℝ) * t - c) (n * t - gridk n i)
        rw [sub_sub_sub_cancel_left, abs_sub_comm ((n : ℝ) * t) (gridk n i)] at a
        rw [hℓd] at hfar
        linarith
      exact ⟨Sum.inl ⟨i, far⟩, hi2⟩)
    G Gc
    (fun t ht => by
      rw [αeq, βeq] at ht
      have x1 := ht.1
      have x2 := ht.2
      rw [div_lt_iff₀ hn'] at x1
      rw [lt_div_iff₀ hn'] at x2
      have tI : t ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · refine lt_of_le_of_lt ?_ ht.1
          exact div_nonneg (by linarith) hn'.le
        · refine lt_of_lt_of_le ht.2 ?_
          rw [div_le_one hn']; linarith
      have main : ∀ (b : Bool) (j : ℕ), j = cond b (c + q) (c - q) → j ≤ n →
          ((j : ℝ) - n * t) ^ 2 = ((q : ℝ) - |n * t - c|) ^ 2 → |(j : ℝ) - c| = q →
          ∃ i, G t ≤ log (amp i * em n (k i) t) := by
        intro b j hj hjn hsq hjc
        refine ⟨Sum.inr b, ?_⟩
        have emp : 0 < em n j t := div_pos (mul_pos (pow_pos (sqrt_pos.2 tI.1) _)
          (pow_pos (sqrt_pos.2 (by linarith [tI.2])) _)) (Nk_pos hjn)
        simp only [hamp, hk, Sum.elim_inr, ← hj]
        rw [log_mul lam0_pos.ne' emp.ne', em_eq_exp hn hjn tI, log_exp]
        have r : |(j : ℝ) / n - 1 / 2| ≤ δ := by
          have e : (j : ℝ) / n - 1 / 2 = ((j : ℝ) - c + (c - n / 2)) / n := by
            field_simp; ring
          rw [e, abs_div, Nat.abs_cast, hδ]
          refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hn'.le
          have : |(c : ℝ) - n / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        have tt : |t - 1 / 2| ≤ δ := by
          have e : t - 1 / 2 = ((n * t - c) + (c - n / 2)) / n := by field_simp; ring
          rw [e, abs_div, Nat.abs_cast, hδ]
          refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hn'.le
          have a : |(c : ℝ) - n / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
          have b' : |(n : ℝ) * t - c| ≤ q + 6 * w := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        have I := Ient_le_near (by linarith : δ < 1 / 2) r tt
        have I' := mul_le_mul_of_nonneg_left I (show (0 : ℝ) ≤ n / 2 by positivity)
        have e : (n : ℝ) / 2 * (2 * ((j : ℝ) / n - t) ^ 2 / (1 - 4 * δ ^ 2))
            = ((q : ℝ) - |n * t - c|) ^ 2 / (n * (1 - 4 * δ ^ 2)) := by
          rw [← hsq]
          have := den.ne'
          field_simp
        simp only [hG, hg]
        linarith
      rcases le_total (c : ℝ) (n * t) with hs | hs
      · refine main true (c + q) rfl (by omega) ?_ abs1
        rw [abs_of_nonneg (sub_nonneg.2 hs)]; push_cast; ring
      · refine main false (c - q) rfl (by omega) ?_ abs2
        rw [abs_of_nonpos (sub_nonpos.2 hs), cqm]; ring)
  set Z := replaced M n p k amp z with hZd
  obtain ⟨Z0, Zdeg, Z1, hZ⟩ := h Z rfl
  -- the lower bound for the integral of `log |Z|`
  set α := clamp (((c : ℝ) - ℓ - 5 * w) / n) with hα
  set β := clamp (((c : ℝ) + ℓ + 5 * w) / n) with hβ
  have αI : α ∈ Icc (0 : ℝ) 1 := clamp_mem _
  have βI : β ∈ Icc (0 : ℝ) 1 := clamp_mem _
  have far : ∀ t : ℝ, (q : ℝ) + 6 * w ≤ |n * t - c| → M.ρ (n * t) ≤ 1 / 2 := by
    intro t ht
    rw [hM, twoSided_ρ]
    refine le_trans (hp_antitone ?_) hp_five_le
    rw [le_div_iff₀ wR0, hℓd]
    linarith
  have hw100 : 100 * √n ≤ (w : ℝ) := wK _ K100
  have Tα : Tfun M n α ∈ Icc (0 : ℝ) 1 := Tt_mem αI.1 αI.2 _
  have Tβ : Tfun M n β ∈ Icc (0 : ℝ) 1 := Tt_mem βI.1 βI.2 _
  have nα : (n : ℝ) * α = c - q - 6 * w := by rw [αeq]; field_simp
  have nβ : (n : ℝ) * β = c + q + 6 * w := by rw [βeq]; field_simp
  have Tab : Tfun M n α ≤ Tfun M n β := by
    have s1' := far α (by rw [nα]; refine le_trans (le_of_eq ?_) (neg_le_abs _); ring)
    have s2 := far β (by rw [nβ]; refine le_trans (le_of_eq ?_) (le_abs_self _); ring)
    have d1 := (abs_le.1 (change_of_radius M hn hw100 wnR αI s1').2.2.2.1).2
    have d2 := (abs_le.1 (change_of_radius M hn hw100 wnR βI s2).2.2.2.1).1
    have qR0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ hn'
    linarith
  have mid : 0 ≤ ∫ t in Tfun M n α..Tfun M n β, Hp n p t :=
    integral_nonneg Tab fun t ht => Hp_nonneg hp1' ⟨Tα.1.trans ht.1, ht.2.trans Tβ.2⟩
  set L' : ℝ := (q : ℝ) + 6 * w with hL'
  have L0 : 0 ≤ L' := by rw [hL']; positivity
  have intG : ∫ t in α..β, G t
      = -(g * (2 * L' / n))
          - 2 * ((q : ℝ) ^ 3 + (6 * w) ^ 3) / (3 * (n ^ 2 * (1 - 4 * δ ^ 2))) := by
    have i2 : ∫ t in α..β, ((q : ℝ) - |n * t - c|) ^ 2
        = (n : ℝ)⁻¹ * ∫ y in -L'..L', ((q : ℝ) - |y|) ^ 2 := by
      rw [intervalIntegral.integral_comp_mul_sub (fun y => ((q : ℝ) - |y|) ^ 2) hn'.ne',
        smul_eq_mul, nα, nβ]
      congr 2 <;> rw [hL'] <;> ring
    have i3 : β - α = 2 * L' / n := by rw [αeq, βeq, hL']; ring
    have c1 : Continuous fun t : ℝ => ((q : ℝ) - |n * t - c|) ^ 2 / (n * (1 - 4 * δ ^ 2)) := by
      fun_prop
    simp only [hG]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (c1.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, i2, integral_sq_abs L0, i3,
      smul_eq_mul, show L' - q = 6 * w by rw [hL']; ring]
    have := den.ne'
    field_simp
  -- the tuple
  obtain ⟨X, hX, hroots⟩ := exists_tuple_log_le Z0 Zdeg Z1
  refine ⟨X, ?_, ?_⟩
  · rw [Btot, intG] at hZ
    have Mn' : Mn n = log (Amin n) - n * (log 2 - 1 / 2) := rfl
    have main : log (Pmax X) - log (Amin n)
        ≤ g * (2 * L' / n) + 2 * ((q : ℝ) ^ 3 + (6 * w) ^ 3) / (3 * (n ^ 2 * (1 - 4 * δ ^ 2)))
          + Cm * (n / (w : ℝ) ^ 2) * Sv + Cm * w / n := by linarith
    exact main.trans (arith_bound hn' wR0 w1R nw w2K (Nat.cast_nonneg q) qR K100 g0 Cm0 Cl0
      δ0 hδ den δ1 hL' hSv hC)
  · -- the zeros
    set t1 : ℝ := ((c : ℝ) + w) / n with ht1
    have t1I : t1 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (by positivity) hn', ?_⟩
      rw [div_lt_one hn']
      exact_mod_cast (show c + w < n by omega)
    set r : ℝ := √t1 / √(1 - t1) with hr
    have t11 : 0 < 1 - t1 := by linarith [t1I.2]
    have r0 : 0 < r := div_pos (sqrt_pos.2 t1I.1) (sqrt_pos.2 t11)
    have r2 : r ^ 2 / (1 + r ^ 2) = t1 := by
      rw [hr, div_pow, sq_sqrt t1I.1.le, sq_sqrt t11.le]
      have := t11.ne'
      field_simp
      ring
    set E' : ℝ := exp (-((w : ℝ) ^ 2 / n)) with hE'
    have E1 : E' ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have E0 : 0 < E' := exp_pos _
    have K2 : K ^ 2 ≤ (w : ℝ) ^ 2 / n := by
      rw [le_div_iff₀ hn']
      have := pow_le_pow_left₀ (mul_nonneg (by linarith) sn.le) hw 2
      rwa [mul_pow, ssq] at this
    have Esmall : E' * 5 < lam0 := by
      have a : E' * (K ^ 2 + 1) ≤ 1 := by
        have b := add_one_le_exp ((w : ℝ) ^ 2 / n)
        have c' := mul_le_mul_of_nonneg_left (show K ^ 2 + 1 ≤ exp ((w : ℝ) ^ 2 / n) by
          linarith) E0.le
        rwa [hE', ← exp_add, neg_add_cancel, exp_zero] at c'
      exact small_of_mul_le lam0_pos K100 Klam a
    obtain ⟨eA, eB, eC⟩ := edge_terms hn hcd (q := q) (w := w) w1 hq hqn (le_refl E')
    rw [← ht1] at eA eB eC
    -- the two blocks
    set P := oneSided wR0 1 (c : ℝ) ℓ abs_one with hPd
    set N := oneSided wR0 (-1) (c : ℝ) ℓ (by simp) with hNd
    set J := {i : Fin (gridm n + 1) // (q : ℝ) + w ≤ |(gridk n i : ℝ) - c|} with hJd
    set term : J → ℂ[X] :=
      fun i => Polynomial.C (z (Sum.inl i))
          * (Polynomial.C (gamp M n i.1 : ℂ) * Emono n (gridk n i.1)) with hterm
    set Zp : ℂ[X] := Qpoly P n p
      + ∑ i ∈ Finset.univ.filter (fun i : J => c ≤ gridk n i.1), term i with hZp
    set Zm : ℂ[X] := Qpoly N n p
      + ∑ i ∈ Finset.univ.filter (fun i : J => ¬ c ≤ gridk n i.1), term i with hZm
    set zm : ℂ := z (Sum.inr false) with hzm
    set zp : ℂ := z (Sum.inr true) with hzp
    have Qsplit : Qpoly M n p = Qpoly P n p + Qpoly N n p := by
      ext j
      rw [coeff_add, coeff_Qpoly, coeff_Qpoly, coeff_Qpoly]
      split
      · have h := twoSided_split wR0 (c : ℝ) ℓ ℓ0 (j : ℝ)
        rw [← hM, ← hPd, ← hNd] at h
        rw [h]; push_cast; ring
      · rw [add_zero]
    have Zsplit : Z = Zp + Zm + Polynomial.C zm * (Polynomial.C (lam0 : ℂ) * Emono n (c - q))
        + Polynomial.C zp * (Polynomial.C (lam0 : ℂ) * Emono n (c + q)) := by
      have s := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : J => c ≤ gridk n i.1) term
      rw [hZd, replaced, Fintype.sum_sum_type, Fintype.sum_bool, Qsplit, hZp, hZm]
      simp only [hk, hamp, Sum.elim_inl, Sum.elim_inr, cond]
      rw [← s]
      ring
    have gridHigh : ∀ i : J, c ≤ gridk n i.1 → c + q + w ≤ gridk n i.1 := by
      intro i hi
      have a := i.2
      have b : (c : ℝ) ≤ gridk n i.1 := by exact_mod_cast hi
      rw [abs_of_nonneg (sub_nonneg.2 b)] at a
      exact_mod_cast (show (c : ℝ) + q + w ≤ gridk n i.1 by linarith)
    have gridLow : ∀ i : J, ¬ c ≤ gridk n i.1 → gridk n i.1 + q + w ≤ c := by
      intro i hi
      have a := i.2
      have b : (gridk n i.1 : ℝ) ≤ c := by exact_mod_cast (not_le.1 hi).le
      rw [abs_of_nonpos (sub_nonpos.2 b)] at a
      exact_mod_cast (show (gridk n i.1 : ℝ) + q + w ≤ c by linarith)
    have coeffTerm : ∀ (i : J) (j : ℕ), gridk n i.1 ≠ j → (term i).coeff j = 0 := by
      intro i j h
      rw [hterm]
      simp only [Emono, coeff_C_mul, coeff_monomial, ite_eq_right h, mul_zero]
    have Pρ : ∀ j : ℕ, j ≤ c + q + w → P.ρ j = 1 := by
      intro j hj
      have h : (j : ℝ) ≤ c + q + w := by exact_mod_cast hj
      show SphericalCapDiscrepancy.hp ((1 * ((j : ℝ) - c) - ℓ) / w) = 1
      refine hp_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ wR0.le)
      rw [hℓd]; linarith
    have Nρ : ∀ j : ℕ, c ≤ j + q + w → N.ρ j = 1 := by
      intro j hj
      have h : (c : ℝ) ≤ j + q + w := by exact_mod_cast hj
      show SphericalCapDiscrepancy.hp ((-1 * ((j : ℝ) - c) - ℓ) / w) = 1
      refine hp_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ wR0.le)
      rw [hℓd]; linarith
    have Zpcoeff : ∀ j < c + q + w, Zp.coeff j = 0 := by
      intro j hj
      rw [hZp, coeff_add, coeff_Qpoly, finsetSum_coeff, Finset.sum_eq_zero, add_zero]
      · rw [Pρ j hj.le]; simp
      · intro i hi
        have := gridHigh i (Finset.mem_filter.1 hi).2
        exact coeffTerm i j (by omega)
    have Zmcoeff : ∀ j, c - q - w < j → Zm.coeff j = 0 := by
      intro j hj
      rw [hZm, coeff_add, coeff_Qpoly, finsetSum_coeff, Finset.sum_eq_zero, add_zero]
      · rw [Nρ j (by omega)]; simp
      · intro i hi
        have := gridLow i (Finset.mem_filter.1 hi).2
        exact coeffTerm i j (by omega)
    have degTerm : ∀ i : J, (term i).natDegree ≤ n := fun i =>
      (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
        (natDegree_Emono_le (gridk_le n _)))
    have Zpdeg : Zp.natDegree ≤ n := (natDegree_add_le _ _).trans
      (max_le (natDegree_Qpoly_le P p) (natDegree_sum_le_of_forall_le _ _ fun i _ => degTerm i))
    have Zmdeg : Zm.natDegree ≤ n := (natDegree_add_le _ _).trans
      (max_le (natDegree_Qpoly_le N p) (natDegree_sum_le_of_forall_le _ _ fun i _ => degTerm i))
    have wsSum : ∀ (s : Finset J) (t φ : ℝ), t ∈ Icc (0 : ℝ) 1 →
        ‖ws n (∑ i ∈ s, term i) t φ‖ ≤ 1 / 2 := by
      intro s t φ ht
      have e : ws n (∑ i ∈ s, term i) t φ = ∑ i ∈ s, ws n (term i) t φ := by
        clear_value term
        classical
        induction s using Finset.induction with
        | empty => simp [ws]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ws_add, ih]
      have nt : ∀ i : J, ‖ws n (term i) t φ‖ = gamp M n i.1 * em n (gridk n i.1) t := by
        intro i
        rw [hterm]
        simp only
        rw [ws_C_mul, ws_C_mul, norm_mul, norm_mul, hz, one_mul, norm_ws_Emono (gridk_le n _),
          Complex.norm_real, Real.norm_of_nonneg (gamp_pos M n _).le]
      rw [e]
      refine (norm_sum_le _ _).trans ?_
      have b : ∑ i ∈ s, ‖ws n (term i) t φ‖ ≤ ∑ i, amp i * em n (k i) t := by
        rw [Fintype.sum_sum_type]
        refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
          mul_nonneg (amp0 _).le (div_nonneg (by positivity) (Nk_pos (kn _)).le)))
        rw [Finset.sum_congr rfl fun i _ => nt i]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ =>
          mul_nonneg (gamp_pos M n _).le
            (div_nonneg (by positivity) (Nk_pos (gridk_le n _)).le)
      have := M.le_one (n * t)
      linarith [hsum t ht]
    have est13 : ∀ (R : Mult (w : ℝ)) (t φ : ℝ), t ∈ Icc (0 : ℝ) 1 →
        ‖ws n (Qpoly R n p) t φ‖ ≤ 1 := by
      intro R t φ ht
      have := (E13 n hn p hp1' w (wK _ KK13) R t ht φ).1
      linarith [R.pos (n * t)]
    have kp : c + q + w < n := by omega
    have km : 0 < c - q - w := by omega
    have nt1 : (n : ℝ) * t1 = c + w := by rw [ht1]; field_simp
    have Zpb : ∀ φ, ‖ws n Zp t1 φ‖ ≤ 2 * em n (c + q + w) t1 := by
      intro φ
      refine norm_ws_le_of_low Zpdeg (by omega) kp Zpcoeff (fun ψ => ?_) t1I ?_ φ
      · have tI : (((c + q + w : ℕ)) : ℝ) / n ∈ Icc (0 : ℝ) 1 := frac_mem kp.le
        rw [hZp, ws_add]
        refine (norm_add_le _ _).trans ?_
        linarith [est13 P _ ψ tI, wsSum _ ψ tI (s := Finset.univ.filter
          (fun i : J => c ≤ gridk n i.1))]
      · rw [ht1]
        refine div_le_div_of_nonneg_right ?_ hn'.le
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) q]
    have Zmb : ∀ φ, ‖ws n Zm t1 φ‖ ≤ 2 * em n (c - q - w) t1 := by
      intro φ
      refine norm_ws_le_of_high km (by omega) Zmcoeff Zmdeg (fun ψ => ?_) t1I ?_ φ
      · have tI : (((c - q - w : ℕ)) : ℝ) / n ∈ Icc (0 : ℝ) 1 := frac_mem (by omega)
        rw [hZm, ws_add]
        refine (norm_add_le _ _).trans ?_
        linarith [est13 N _ ψ tI, wsSum _ ψ tI (s := Finset.univ.filter
          (fun i : J => ¬ c ≤ gridk n i.1))]
      · rw [ht1]
        refine div_le_div_of_nonneg_right ?_ hn'.le
        exact_mod_cast (show c - q - w ≤ c + w by omega)
    have cqle : c + q ≤ n := by omega
    have cqle' : c - q ≤ n := by omega
    have emq : 0 < em n (c + q) t1 := div_pos (mul_pos (pow_pos (sqrt_pos.2 t1I.1) _)
      (pow_pos (sqrt_pos.2 t11) _)) (Nk_pos cqle)
    have em0 : ∀ j, j ≤ n → 0 ≤ em n j t1 := fun j hj =>
      div_nonneg (by positivity) (Nk_pos hj).le
    set R : ℂ[X] := Zp + Zm + Polynomial.C zm * (Polynomial.C (lam0 : ℂ) * Emono n (c - q)) with hR
    have Rb : ∀ φ, ‖ws n R t1 φ‖ < lam0 * em n (c + q) t1 := by
      intro φ
      have a : ‖ws n (Polynomial.C zm * (Polynomial.C (lam0 : ℂ) * Emono n (c - q))) t1 φ‖
          = lam0 * em n (c - q) t1 := by
        rw [ws_C_mul, ws_C_mul, norm_mul, norm_mul, hzm, hz, one_mul, norm_ws_Emono cqle',
          Complex.norm_real, Real.norm_of_nonneg lam0_pos.le]
      have b : ‖ws n R t1 φ‖ ≤ 2 * em n (c + q + w) t1 + 2 * em n (c - q - w) t1
          + lam0 * em n (c - q) t1 := by
        rw [hR, ws_add, ws_add]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (Zpb φ) (Zmb φ))) a.le)
      set e0 := em n (c + q) t1 with he0
      have c1 : em n (c - q) t1 ≤ e0 * E' := eC
      have c2'' : em n (c - q - w) t1 ≤ e0 * E' := by
        refine eB.trans (le_trans (mul_le_mul_of_nonneg_right c1 E0.le) ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left E0.le E1) emq.le
      have d1 := mul_le_mul_of_nonneg_left c1 lam0_pos.le
      have d2 : lam0 * (e0 * E') ≤ e0 * E' := mul_le_of_le_one_left (by positivity) lam1
      have d3 := mul_lt_mul_of_pos_left Esmall emq
      linarith [eA]
    -- apply the zero count
    set m : ℂ := zp * ((lam0 * (Nk n (c + q))⁻¹ : ℝ) : ℂ) with hm
    have Zm' : ∀ x : ℂ, Z.eval x - m * x ^ (c + q) = R.eval x := by
      intro x
      have e : Polynomial.C zp * (Polynomial.C (lam0 : ℂ) * Emono n (c + q))
          = monomial (c + q) m := by
        rw [Emono, C_mul_monomial, C_mul_monomial, hm]
        push_cast
        rfl
      rw [Zsplit, e, eval_add, eval_monomial, add_sub_cancel_right]
    have nm : ‖m‖ = lam0 * (Nk n (c + q))⁻¹ := by
      rw [hm, norm_mul, hzp, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg lam0_pos.le (inv_nonneg.2 (Nk_pos cqle).le))]
    have Rdeg : R.natDegree ≤ n := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le Zpdeg Zmdeg)) ?_)
      exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
        (natDegree_Emono_le cqle'))
    have dom : ∀ x ∈ Metric.sphere (0 : ℂ) r,
        ‖Z.eval x - m * x ^ (c + q)‖ < ‖m‖ * r ^ (c + q) := by
      intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      have ex : (r : ℂ) * Complex.exp (x.arg * Complex.I) = x := by
        rw [← hx, Complex.norm_mul_exp_arg_mul_I]
      have s0 : 0 < √(1 - t1) := sqrt_pos.2 t11
      have v := ws_eq_eval Rdeg t1I.2 x.arg
      rw [← hr, ex] at v
      have nv : ‖ws n R t1 x.arg‖ = √(1 - t1) ^ n * ‖R.eval x‖ := by
        rw [v, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg s0.le]
      have form : √(1 - t1) ^ n * r ^ (c + q) = √t1 ^ (c + q) * √(1 - t1) ^ (n - (c + q)) := by
        have e : √(1 - t1) ^ n = √(1 - t1) ^ (n - (c + q)) * √(1 - t1) ^ (c + q) := by
          rw [← pow_add, Nat.sub_add_cancel cqle]
        rw [hr, div_pow, e]
        have := (pow_pos s0 (c + q)).ne'
        field_simp
      have rhs : √(1 - t1) ^ n * (‖m‖ * r ^ (c + q)) = lam0 * em n (c + q) t1 := by
        rw [nm, em, div_eq_inv_mul, ← form]; ring
      rw [Zm']
      refine lt_of_mul_lt_mul_left ?_ (pow_nonneg s0.le n)
      rw [← nv, rhs]
      exact Rb _
    have count := card_roots_of_dominant Z m (c + q) r0 dom
    have := hroots r r0.le
    rwa [count, r2] at this

end SphericalCapDiscrepancy
