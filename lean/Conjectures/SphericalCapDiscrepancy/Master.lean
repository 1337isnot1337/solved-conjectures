import Conjectures.SphericalCapDiscrepancy.Compare

/-!
# The replacement inequality, estimate (20)

The coefficient band of a normalised polynomial is replaced by weighted monomials, and
`master` bounds what the replacement can lose.
-/

namespace SphericalCapDiscrepancy

open Real Polynomial Set MeasureTheory intervalIntegral

variable {n : ℕ}

lemma natDegree_Qpoly_le {w : ℝ} (M : Mult w) (p : ℂ[X]) : (Qpoly M n p).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _k hk =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hk))

lemma natDegree_Emono_le {k : ℕ} (hk : k ≤ n) : (Emono n k).natDegree ≤ n :=
  (natDegree_monomial_le _).trans hk

lemma Tt_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (u : ℝ) : Tt t u ∈ Ioo (0 : ℝ) 1 := by
  have D := Tt_den_pos ht.1.le ht.2.le u
  refine ⟨div_pos (mul_pos ht.1 (exp_pos _)) D, ?_⟩
  unfold Tt
  rw [div_lt_one D]
  linarith [ht.2]

lemma Tfun_zero {w : ℝ} (M : Mult w) (n : ℕ) : Tfun M n 0 = 0 := by simp [Tfun, Tt]

lemma Tfun_one {w : ℝ} (M : Mult w) (n : ℕ) : Tfun M n 1 = 1 := by
  simp [Tfun, Tt, (exp_pos _).ne']

/-- The endpoints of the middle region. -/
noncomputable def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp_mono {x y : ℝ} (h : x ≤ y) : clamp x ≤ clamp y :=
  max_le_max le_rfl (min_le_min le_rfl h)

lemma le_of_clamp_pos {x : ℝ} (h : 0 < clamp x) : clamp x ≤ x := by
  unfold clamp at h ⊢
  rcases lt_max_iff.1 h with h' | h'
  · exact absurd h' (lt_irrefl _)
  · rw [max_eq_right h'.le]; exact min_le_right _ _

lemma le_of_clamp_lt_one {x : ℝ} (h : clamp x < 1) : x ≤ clamp x := by
  unfold clamp at h ⊢
  have h' : min 1 x < 1 := lt_of_le_of_lt (le_max_right _ _) h
  have x1 : x < 1 := by
    by_contra c
    rw [not_lt] at c
    rw [min_eq_left c] at h'
    exact lt_irrefl _ h'
  rw [min_eq_right x1.le]
  exact le_max_right _ _

/-- The polynomial obtained from `p` by removing the band and adding monomials. -/
noncomputable def replaced {ι : Type} [Fintype ι] {w : ℝ} (M : Mult w) (n : ℕ) (p : ℂ[X])
    (k : ι → ℕ) (amp : ι → ℝ) (z : ι → ℂ) : ℂ[X] :=
  Qpoly M n p + ∑ i, C (z i) * (C (amp i : ℂ) * Emono n (k i))

/-- The replacement inequality, (20) of the written proof. -/
theorem master {lam : ℝ} (lam0 : 0 < lam) : ∃ C K : ℝ, 0 ≤ C ∧ 100 ≤ K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p ≠ 0 → p.natDegree ≤ n →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1) →
    ∀ (w : ℝ) (hw : 0 < w), K * √n ≤ w → w ≤ n → ∀ (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) (S : ℝ),
    (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a ≤ w / n →
      ∫ y in a..b, Hp n p y ≤ S) →
    ∀ (ι : Type) [Fintype ι] (k : ι → ℕ) (amp : ι → ℝ), (∀ i, k i ≤ n) → (∀ i, 0 < amp i) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∑ i, amp i * em n (k i) t ≤ (twoSided hw c ℓ hℓ).ρ (n * t) / 2) →
    (∀ t ∈ Ioo (0 : ℝ) 1, ℓ + 5 * w ≤ |n * t - c| →
      ∃ i, lam * (twoSided hw c ℓ hℓ).ρ (n * t) ≤ amp i * em n (k i) t) →
    ∀ G : ℝ → ℝ, Continuous G →
    (∀ t ∈ Ioo (clamp ((c - ℓ - 5 * w) / n)) (clamp ((c + ℓ + 5 * w) / n)),
      ∃ i, G t ≤ log (amp i * em n (k i) t)) →
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ = 1) ∧ ∀ Z, Z = replaced (twoSided hw c ℓ hℓ) n p k amp z →
      Z ≠ 0 ∧ Z.natDegree ≤ n ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n Z t φ‖ ≤ 1) ∧
      (∫ t in clamp ((c - ℓ - 5 * w) / n)..clamp ((c + ℓ + 5 * w) / n), G t)
        - ((∫ t in (0 : ℝ)..1, Hp n p t)
          - ∫ t in Tfun (twoSided hw c ℓ hℓ) n (clamp ((c - ℓ - 5 * w) / n))..
              Tfun (twoSided hw c ℓ hℓ) n (clamp ((c + ℓ + 5 * w) / n)), Hp n p t)
        - C * (n / w ^ 2) * S - C * w / n
        ≤ ∫ t in (0 : ℝ)..1, Jt n Z t := by
  obtain ⟨C13, K13, C130, K16, E13⟩ := exists_estimate13
  set D : ℝ := C13 / lam with hD
  have D0 : 0 ≤ D := div_nonneg C130 lam0.le
  refine ⟨28800 + 6 * (2 + D) * 2, max K13 100, by positivity, le_max_right _ _, ?_⟩
  intro n hn p p0 pdeg hp w hw hK hwn c ℓ hℓ S hS ι _ k amp hk amp0 hsum hgrid G Gc hG
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  have hw100 : 100 * √n ≤ w :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) sn.le) hK
  have hw13 : K13 * √n ≤ w := le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) sn.le) hK
  have nw : (n : ℝ) / w ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hw 2)]
    have := pow_le_pow_left₀ (by positivity) hw100 2
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)] at this
    linarith
  set M := twoSided hw c ℓ hℓ with hM
  set α := clamp ((c - ℓ - 5 * w) / n) with hα
  set β := clamp ((c + ℓ + 5 * w) / n) with hβ
  set δ : ℝ := w / n with hδ
  have δ0 : 0 < δ := div_pos hw hn'
  have αI : α ∈ Icc (0 : ℝ) 1 := clamp_mem _
  have βI : β ∈ Icc (0 : ℝ) 1 := clamp_mem _
  have αβ : α ≤ β := clamp_mono (div_le_div_of_nonneg_right (by linarith) hn'.le)
  set H := Hp n p with hH
  have Hint : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, IntervalIntegrable H volume a b :=
    fun a ha b hb => intervalIntegrable_Hp p0 pdeg ha hb
  have H0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ H y := fun y hy => Hp_nonneg hp hy
  have S0 : 0 ≤ S := by
    have := hS 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) le_rfl
      (by linarith)
    rwa [integral_same] at this
  have ρc : Continuous fun y : ℝ => M.ρ (n * y) := continuous_iff_continuousAt.2 fun y =>
    ((M.der1 _).continuousAt).comp (f := fun y : ℝ => (n : ℝ) * y) (by fun_prop)
  have ρform : ∀ y, M.ρ (n * y) = SphericalCapDiscrepancy.hp ((|n * y - c| - ℓ) / w)
      := fun y => twoSided_ρ hw c ℓ hℓ _
  have far : ∀ (y : ℝ) (m : ℕ), ((m : ℝ) + 4) * w ≤ |n * y - c| - ℓ →
      M.ρ (n * y) ≤ 3 / (1 + (m : ℝ)) ^ 2 := by
    intro y m h
    have a : (m : ℝ) + 4 ≤ (|n * y - c| - ℓ) / w := by rwa [le_div_iff₀ hw]
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have q : pp ((|n * y - c| - ℓ) / w) = (|n * y - c| - ℓ) / w :=
      max_eq_left (by linarith)
    rw [ρform]
    refine (hp_le _).trans ?_
    rw [q, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have near : ∀ y, M.ρ (n * y) ≤ 3 := fun y => (M.le_one _).trans (by norm_num)
  have small : ∀ t : ℝ, ℓ + 5 * w ≤ |n * t - c| → M.ρ (n * t) ≤ 1 / 2 := by
    intro t h
    rw [ρform]
    refine le_trans (hp_antitone ?_) hp_five_le
    rw [le_div_iff₀ hw]
    linarith
  -- the two outer regions
  have left : ∀ t ∈ Icc (0 : ℝ) α, 0 < α → ℓ + 5 * w ≤ |n * t - c| := by
    intro t ht α0
    have a := le_of_clamp_pos α0
    rw [← hα, le_div_iff₀ hn'] at a
    have := mul_le_mul_of_nonneg_left ht.2 hn'.le
    refine le_trans ?_ (neg_le_abs _)
    linarith
  have right : ∀ t ∈ Icc β 1, β < 1 → ℓ + 5 * w ≤ |n * t - c| := by
    intro t ht β1
    have a := le_of_clamp_lt_one β1
    rw [← hβ, div_le_iff₀ hn'] at a
    have := mul_le_mul_of_nonneg_left ht.1 hn'.le
    refine le_trans ?_ (le_abs_self _)
    linarith
  have Tα : Tfun M n α ∈ Icc (0 : ℝ) 1 := Tt_mem αI.1 αI.2 _
  have Tβ : Tfun M n β ∈ Icc (0 : ℝ) 1 := Tt_mem βI.1 βI.2 _
  -- left region
  have L1 : IntervalIntegrable (fun t => H (Tfun M n t)) volume 0 α ∧
      (∫ t in (0 : ℝ)..α, H (Tfun M n t))
        ≤ (∫ y in (0 : ℝ)..Tfun M n α, H y) + 14400 * (n / w ^ 2) * S ∧
      (∫ t in (0 : ℝ)..α, M.ρ (n * t)) ≤ 6 * δ := by
    rcases αI.1.eq_or_lt with h | h
    · rw [← h, Tfun_zero]
      refine ⟨IntervalIntegrable.refl, ?_, ?_⟩
      · simp only [integral_same, zero_add]; positivity
      · rw [integral_same]; positivity
    have small' : ∀ t ∈ Icc (0 : ℝ) α, M.ρ (n * t) ≤ 1 / 2 := fun t ht => small t (left t ht h)
    obtain ⟨i1, mono, le⟩ := integral_comp_Tfun_le M hn hw100 hwn p0 pdeg hp αI.1 le_rfl αI.2
      small'
    rw [Tfun_zero] at le mono
    refine ⟨i1, ?_, ?_⟩
    · have disp : n * Tfun M n α - n * α ≤ w := (abs_le.1 (change_of_radius M hn hw100 hwn αI
        (small' α (right_mem_Icc.2 αI.1))).2.2.2.1).2
      have dec : ∀ m : ℕ, ∀ y ∈ Icc (0 : ℝ) (Tfun M n α), y ≤ Tfun M n α - m * δ →
          M.ρ (n * y) ≤ 3 / (1 + (m : ℝ)) ^ 2 := by
        intro m y _ hym
        rcases Nat.eq_zero_or_pos m with m0 | m0
        · rw [m0]; simpa using near y
        refine far y m (le_trans ?_ (sub_le_sub_right (neg_le_abs _) ℓ))
        have a := le_of_clamp_pos h
        rw [← hα, le_div_iff₀ hn'] at a
        have b := mul_le_mul_of_nonneg_left hym hn'.le
        have e : (n : ℝ) * (Tfun M n α - m * δ) = n * Tfun M n α - m * w := by
          rw [hδ]; field_simp
        linarith
      have sh := shell_left (H := H) (W := fun y => M.ρ (n * y)) ρc Hint H0 δ0 hS Tα dec
      have := mul_le_mul_of_nonneg_left sh (show (0 : ℝ) ≤ 2400 * (n / w ^ 2) by positivity)
      linarith
    · have dec : ∀ m : ℕ, ∀ y ∈ Icc (0 : ℝ) α, y ≤ α - m * δ →
          M.ρ (n * y) ≤ 3 / (1 + (m : ℝ)) ^ 2 := by
        intro m y hy hym
        refine far y m (le_trans ?_ (sub_le_sub_right (neg_le_abs _) ℓ))
        have a := le_of_clamp_pos h
        rw [← hα, le_div_iff₀ hn'] at a
        have b := mul_le_mul_of_nonneg_left hym hn'.le
        have e : (n : ℝ) * (α - m * δ) = n * α - m * w := by
          rw [hδ]; field_simp
        linarith
      have sh := shell_left (H := fun _ => (1 : ℝ)) (W := fun y => M.ρ (n * y)) ρc
        (fun _ _ _ _ => intervalIntegrable_const) (fun _ _ => zero_le_one) δ0 (S := δ)
        (fun a _ b _ _ hl => by simpa using hl) αI dec
      simpa using sh
  have R1 : IntervalIntegrable (fun t => H (Tfun M n t)) volume β 1 ∧
      (∫ t in β..1, H (Tfun M n t))
        ≤ (∫ y in Tfun M n β..1, H y) + 14400 * (n / w ^ 2) * S ∧
      (∫ t in β..1, M.ρ (n * t)) ≤ 6 * δ := by
    rcases βI.2.eq_or_lt with h | h
    · rw [h, Tfun_one]
      refine ⟨IntervalIntegrable.refl, ?_, ?_⟩
      · simp only [integral_same, zero_add]; positivity
      · rw [integral_same]; positivity
    have small' : ∀ t ∈ Icc β 1, M.ρ (n * t) ≤ 1 / 2 := fun t ht => small t (right t ht h)
    obtain ⟨i1, mono, le⟩ := integral_comp_Tfun_le M hn hw100 hwn p0 pdeg hp βI.2 βI.1 le_rfl
      small'
    rw [Tfun_one] at le mono
    have flip : ∀ x ∈ Icc (0 : ℝ) 1, 1 - x ∈ Icc (0 : ℝ) 1 := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have shr : ∀ (F : ℝ → ℝ) (S' : ℝ), (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
          IntervalIntegrable F volume a b) → (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ F y) →
        (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a ≤ δ → ∫ y in a..b, F y ≤ S') →
        ∀ a ∈ Icc (0 : ℝ) 1, (∀ m : ℕ, ∀ y ∈ Icc a 1, a + m * δ ≤ y →
          M.ρ (n * y) ≤ 3 / (1 + (m : ℝ)) ^ 2) → ∫ y in a..1, F y * M.ρ (n * y) ≤ 6 * S' :=
      fun F S' a b c x hx d => shell_right (W := fun y => M.ρ (n * y)) ρc a b δ0 c hx d
    refine ⟨i1, ?_, ?_⟩
    · have disp : -w ≤ n * Tfun M n β - n * β := (abs_le.1 (change_of_radius M hn hw100 hwn βI
        (small' β (left_mem_Icc.2 βI.2))).2.2.2.1).1
      have dec : ∀ m : ℕ, ∀ y ∈ Icc (Tfun M n β) 1, Tfun M n β + m * δ ≤ y →
          M.ρ (n * y) ≤ 3 / (1 + (m : ℝ)) ^ 2 := by
        intro m y _ hym
        rcases Nat.eq_zero_or_pos m with m0 | m0
        · rw [m0]; simpa using near y
        refine far y m (le_trans ?_ (sub_le_sub_right (le_abs_self _) ℓ))
        have a := le_of_clamp_lt_one h
        rw [← hβ, div_le_iff₀ hn'] at a
        have b := mul_le_mul_of_nonneg_left hym hn'.le
        have e : (n : ℝ) * (Tfun M n β + m * δ) = n * Tfun M n β + m * w := by
          rw [hδ]; field_simp
        linarith
      have sh := shr H S Hint H0 hS _ Tβ dec
      have := mul_le_mul_of_nonneg_left sh (show (0 : ℝ) ≤ 2400 * (n / w ^ 2) by positivity)
      linarith
    · have dec : ∀ m : ℕ, ∀ y ∈ Icc β 1, β + m * δ ≤ y →
          M.ρ (n * y) ≤ 3 / (1 + (m : ℝ)) ^ 2 := by
        intro m y _ hym
        refine far y m (le_trans ?_ (sub_le_sub_right (le_abs_self _) ℓ))
        have a := le_of_clamp_lt_one h
        rw [← hβ, div_le_iff₀ hn'] at a
        have b := mul_le_mul_of_nonneg_left hym hn'.le
        have e : (n : ℝ) * (β + m * δ) = n * β + m * w := by
          rw [hδ]; field_simp
        linarith
      have sh := shr (fun _ => (1 : ℝ)) δ (fun _ _ _ _ => intervalIntegrable_const)
        (fun _ _ => zero_le_one) (fun a _ b _ _ hl => by simpa using hl) β βI dec
      simpa using sh
  -- the terms
  set Q := Qpoly M n p with hQ
  set P : ι → ℂ[X] := fun i => C (amp i : ℂ) * Emono n (k i) with hP
  set Zf : (ι → ℂ) → ℂ[X] := fun z => Q + ∑ i, C (z i) * P i with hZf
  have nP : ∀ i t φ, ‖ws n (P i) t φ‖ = amp i * em n (k i) t := by
    intro i t φ
    rw [hP]
    simp only
    rw [ws_C_mul, norm_mul, norm_ws_Emono (hk i), Complex.norm_real,
      Real.norm_of_nonneg (amp0 i).le]
  have wsZ : ∀ z t φ, ws n (Zf z) t φ = ws n Q t φ + ∑ i, z i * ws n (P i) t φ := by
    intro z t φ
    have e : ∀ s : Finset ι, ws n (∑ i ∈ s, C (z i) * P i) t φ
        = ∑ i ∈ s, z i * ws n (P i) t φ := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp [ws]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ws_add, ws_C_mul, ih]
    rw [hZf]
    simp only
    rw [ws_add, e]
  have degZ : ∀ z, (Zf z).natDegree ≤ n := by
    intro z
    refine (natDegree_add_le _ _).trans (max_le (natDegree_Qpoly_le M p) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_C_mul_le _ _).trans (natDegree_Emono_le (hk i)))
  have est := E13 n hn p hp w hw13 M
  have leZ : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ,
      ‖ws n (Zf z) t φ‖ ≤ 1 := by
    intro z hz t ht φ
    rw [wsZ]
    refine (norm_add_le _ _).trans ?_
    have a := (est t ht φ).1
    have b : ‖∑ i, z i * ws n (P i) t φ‖ ≤ ∑ i, amp i * em n (k i) t := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [norm_mul, hz, one_mul, nP]
    have c := hsum t ht
    have := M.le_one (n * t)
    rw [← hQ] at a
    linarith [M.pos (n * t)]
  -- the lower bound for the phase average
  set L : ℕ → ℝ → ℝ := fun m t => ∫ φ in (0 : ℝ)..2 * π,
    Phi (1 / (m + 1)) (Finset.univ.toList.map fun i => ws n (P i) t φ) (ws n Q t φ) with hL
  have ε0 : ∀ m : ℕ, (0 : ℝ) < 1 / (m + 1) := fun m => by positivity
  have contPhi : ∀ m : ℕ, Continuous fun q : ℝ × ℝ => Phi (1 / (m + 1))
      (Finset.univ.toList.map fun i => ws n (P i) q.1 q.2) (ws n Q q.1 q.2) := by
    intro m
    have := continuous_Phi_ws (n := n) (ε0 m) P Finset.univ.toList Q (f := fun q : ℝ × ℝ => q.1)
      (g := fun q => q.2) (h := fun _ => 0) continuous_fst continuous_snd continuous_const
    simpa using this
  have Lc : ∀ m, Continuous (L m) := fun m =>
    continuous_parametric_intervalIntegral_of_continuous' (f := fun t φ =>
      Phi (1 / (m + 1)) (Finset.univ.toList.map fun i => ws n (P i) t φ) (ws n Q t φ))
      (contPhi m) _ _
  have term : ∀ m : ℕ, ∀ i t φ, 0 < amp i * em n (k i) t →
      log (amp i * em n (k i) t) ≤ Phi (1 / (m + 1))
        (Finset.univ.toList.map fun i => ws n (P i) t φ) (ws n Q t φ) := by
    intro m i t φ pos
    rw [← nP i t φ] at pos ⊢
    exact (le_Phi (ε0 m) _ _).2 _ (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩)
      (norm_pos_iff.1 pos)
  have mid : ∀ m, 2 * π * (∫ t in α..β, G t) ≤ ∫ t in α..β, L m t := by
    intro m
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on_of_le_Ioo αβ ((Gc.intervalIntegrable _ _).const_mul _)
      ((Lc m).intervalIntegrable _ _) fun t ht => ?_
    obtain ⟨i, hi⟩ := hG t ht
    have tI : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt αI.1 ht.1, lt_of_lt_of_le ht.2 βI.2⟩
    have emp : 0 < em n (k i) t := div_pos (mul_pos (pow_pos (sqrt_pos.2 tI.1) _)
      (pow_pos (sqrt_pos.2 (by linarith [tI.2])) _)) (Nk_pos (hk i))
    have := integral_mono_on (μ := volume) (a := 0) (b := 2 * π) (f := fun _ => G t)
      (by positivity) intervalIntegrable_const
      (((contPhi m).comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
      fun φ _ => hi.trans (term m i t φ (mul_pos (amp0 i) emp))
    simpa [hL] using this
  have outer : ∀ m : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, ℓ + 5 * w ≤ |n * t - c| →
      2 * π * (-H (Tfun M n t) - (2 + D) * M.ρ (n * t)) ≤ L m t := by
    intro m t ht hf
    have tI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    set μ := M.ρ (n * t) with hμ
    have μ0 : 0 < μ := M.pos _
    have μ2 : μ ≤ 1 / 2 := small t hf
    set T := Tfun M n t with hT
    have TI : T ∈ Ioo (0 : ℝ) 1 := Tt_mem_Ioo ht _
    obtain ⟨i, hi⟩ := hgrid t ht hf
    have ci : 0 < amp i * em n (k i) t := lt_of_lt_of_le (mul_pos lam0 μ0) hi
    have point : ∀ᵐ φ : ℝ, log ‖ws n p T φ‖ - (2 + D) * μ ≤ Phi (1 / (m + 1))
        (Finset.univ.toList.map fun i => ws n (P i) t φ) (ws n Q t φ) := by
      filter_upwards [ae_ws_ne p0 pdeg TI] with φ hφ
      set V := Phi (1 / (m + 1))
        (Finset.univ.toList.map fun i => ws n (P i) t φ) (ws n Q t φ) with hV
      set Y := max ‖ws n Q t φ‖ (amp i * em n (k i) t) with hY
      have Y0 : 0 < Y := lt_of_lt_of_le ci (le_max_right _ _)
      have YV : log Y ≤ V := by
        rcases le_total ‖ws n Q t φ‖ (amp i * em n (k i) t) with h | h
        · rw [hY, max_eq_right h]; exact term m i t φ ci
        · rw [hY, max_eq_left h]
          exact (le_Phi (ε0 m) _ _).1 (norm_pos_iff.1 (lt_of_lt_of_le ci h))
      have e13 := (est t tI φ).2 μ2
      rw [← hμ, ← hQ] at e13
      have eT : Tt t (-M.ρ₁ (n * t) / (1 - μ)) = T := rfl
      rw [eT] at e13
      have pT : 0 < ‖ws n p T φ‖ := norm_pos_iff.2 hφ
      have err : C13 * ((n : ℝ) / w ^ 2 * μ ^ 2) ≤ Y * (D * μ) := by
        have a : (n : ℝ) / w ^ 2 * μ ^ 2 ≤ μ * μ := by
          rw [sq μ]
          exact mul_le_of_le_one_left (mul_nonneg μ0.le μ0.le) nw
        have b : lam * μ ≤ Y := hi.trans (le_max_right _ _)
        have c' := mul_le_mul_of_nonneg_right b (mul_nonneg D0 μ0.le)
        have d : lam * μ * (D * μ) = C13 * (μ * μ) := by
          rw [hD]; field_simp
        linarith [mul_le_mul_of_nonneg_left a C130]
      have big : (1 - μ) * ‖ws n p T φ‖ ≤ Y * (1 + D * μ) := by
        have : ‖ws n Q t φ‖ ≤ Y := le_max_left _ _
        linarith
      have h1μ : 0 < 1 - μ := by linarith
      have h1D : 0 < 1 + D * μ := by
        have := mul_nonneg D0 μ0.le
        linarith
      have lg := log_le_log (mul_pos h1μ pT) big
      rw [log_mul h1μ.ne' pT.ne', log_mul Y0.ne' h1D.ne'] at lg
      have l1 : -(2 * μ) ≤ log (1 - μ) := by
        have a := one_sub_inv_le_log_of_pos h1μ
        have b : -(2 * μ) ≤ 1 - (1 - μ)⁻¹ := by
          have e : 1 - (1 - μ)⁻¹ = -μ / (1 - μ) := by field_simp; ring
          rw [e, le_div_iff₀ h1μ]
          nlinarith
        linarith
      have l2 := log_le_sub_one_of_pos h1D
      linarith
    have il := intervalIntegrable_log_ws p0 pdeg TI
    have eJ : ∫ φ in (0 : ℝ)..2 * π, log ‖ws n p T φ‖ = -(2 * π * H T) := by
      rw [hH, Hp, Jt]
      field_simp
    have := integral_mono_ae (μ := volume) (a := 0) (b := 2 * π) (by positivity)
      (il.sub (intervalIntegrable_const (c := (2 + D) * μ)))
      (((contPhi m).comp (Continuous.prodMk_right t)).intervalIntegrable _ _) point
    rw [intervalIntegral.integral_sub il intervalIntegrable_const, eJ] at this
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    ring
  have side : ∀ m, ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      (∀ t ∈ Ioo a b, ℓ + 5 * w ≤ |n * t - c|) →
      IntervalIntegrable (fun t => H (Tfun M n t)) volume a b →
      2 * π * (-(∫ t in a..b, H (Tfun M n t)) - (2 + D) * ∫ t in a..b, M.ρ (n * t))
        ≤ ∫ t in a..b, L m t := by
    intro m a b ha hb hab hf hi
    have ρi : IntervalIntegrable (fun t => (2 + D) * M.ρ (n * t)) volume a b :=
      (ρc.intervalIntegrable _ _).const_mul _
    have i' : IntervalIntegrable (fun t => 2 * π * (-H (Tfun M n t) - (2 + D) * M.ρ (n * t)))
        volume a b := (hi.neg.sub ρi).const_mul _
    have := integral_mono_on_of_le_Ioo hab i' ((Lc m).intervalIntegrable _ _) fun t ht =>
      outer m t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩ (hf t ht)
    have hi' : IntervalIntegrable (fun t => -H (Tfun M n t)) volume a b := hi.neg
    rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi' ρi,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at this
  set A : ℝ := 2 * π * ((∫ t in α..β, G t)
    - ((∫ t in (0 : ℝ)..α, H (Tfun M n t)) + (∫ t in β..1, H (Tfun M n t)))
    - (2 + D) * ((∫ t in (0 : ℝ)..α, M.ρ (n * t)) + ∫ t in β..1, M.ρ (n * t))) with hA
  have avg : ∀ m : ℕ, A ≤ Lavg n (1 / (m + 1)) P Finset.univ.toList Q := by
    intro m
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have a := side m 0 α z0 αI αI.1 (fun t ht => left t (Ioo_subset_Icc_self ht)
      (ht.1.trans ht.2)) L1.1
    have b := side m β 1 βI o1 βI.2 (fun t ht => right t (Ioo_subset_Icc_self ht)
      (ht.1.trans ht.2)) R1.1
    have e : Lavg n (1 / (m + 1)) P Finset.univ.toList Q
        = (∫ t in (0 : ℝ)..α, L m t) + (∫ t in α..β, L m t) + ∫ t in β..1, L m t := by
      rw [integral_add_adjacent_intervals ((Lc m).intervalIntegrable _ _)
        ((Lc m).intervalIntegrable _ _), integral_add_adjacent_intervals
        ((Lc m).intervalIntegrable _ _) ((Lc m).intervalIntegrable _ _)]
      rfl
    rw [e, hA]
    have := mid m
    linarith
  -- choose the phases and pass to the limit
  have ph : ∀ m : ℕ, ∃ z : ι → ℂ, (∀ i, ‖z i‖ = 1) ∧ A ≤ Leps n (1 / (m + 1)) (Zf z) := by
    intro m
    obtain ⟨z, hz, h⟩ := exists_phase (n := n) (ε0 m) P Finset.univ.toList
      (Finset.nodup_toList _) Q
    rw [Finset.sum_map_toList] at h
    exact ⟨z, hz, (avg m).trans h⟩
  choose z hz hA' using ph
  obtain ⟨zs, zsm, σ, σm, lim⟩ := (isCompact_univ_pi fun _ : ι =>
    isCompact_sphere (0 : ℂ) 1).tendsto_subseq (x := z)
    (fun m i _ => mem_sphere_zero_iff_norm.2 (hz m i))
  have zs1 : ∀ i, ‖zs i‖ = 1 := fun i => mem_sphere_zero_iff_norm.1 (zsm i (mem_univ i))
  have contL : ∀ ε : ℝ, 0 < ε → Continuous fun z : ι → ℂ => Leps n ε (Zf z) := by
    intro ε hε
    unfold Leps
    have c3 : Continuous fun q : ((ι → ℂ) × ℝ) × ℝ =>
        log (‖ws n (Zf q.1.1) q.1.2 q.2‖ ^ 2 + ε) / 2 := by
      refine Continuous.div_const (Continuous.log ?_ fun q => ne_of_gt (by positivity)) 2
      refine (Continuous.pow (Continuous.norm ?_) 2).add continuous_const
      simp only [wsZ]
      refine (continuous_ws_comp Q (f := fun q : ((ι → ℂ) × ℝ) × ℝ => q.1.2) (g := fun q => q.2)
        (continuous_snd.comp continuous_fst) continuous_snd).add ?_
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).mul
        (continuous_ws_comp (P i) (f := fun q : ((ι → ℂ) × ℝ) × ℝ => q.1.2) (g := fun q => q.2)
          (continuous_snd.comp continuous_fst) continuous_snd)
    have c2 : Continuous fun q : (ι → ℂ) × ℝ =>
        ∫ φ in (0 : ℝ)..2 * π, log (‖ws n (Zf q.1) q.2 φ‖ ^ 2 + ε) / 2 :=
      continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : (ι → ℂ) × ℝ) φ => log (‖ws n (Zf q.1) q.2 φ‖ ^ 2 + ε) / 2) c3 _ _
    exact continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z t => ∫ φ in (0 : ℝ)..2 * π, log (‖ws n (Zf z) t φ‖ ^ 2 + ε) / 2) c2 _ _
  have monoL : ∀ (Z : ℂ[X]) (ε ε' : ℝ), 0 < ε → ε ≤ ε' → Leps n ε Z ≤ Leps n ε' Z := by
    intro Z ε ε' hε hle
    have cc : ∀ e : ℝ, 0 < e → Continuous fun q : ℝ × ℝ => log (‖ws n Z q.1 q.2‖ ^ 2 + e) / 2 :=
      fun e he => Continuous.div_const (Continuous.log
        (((continuous_ws n Z).norm.pow 2).add continuous_const)
        fun q => (add_pos_of_nonneg_of_pos (sq_nonneg _) he).ne') 2
    have ci : ∀ e : ℝ, 0 < e → Continuous fun t =>
        ∫ φ in (0 : ℝ)..2 * π, log (‖ws n Z t φ‖ ^ 2 + e) / 2 := fun e he =>
      continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t φ => log (‖ws n Z t φ‖ ^ 2 + e) / 2) (cc e he) _ _
    unfold Leps
    refine integral_mono_on zero_le_one ((ci ε hε).intervalIntegrable _ _)
      ((ci ε' (hε.trans_le hle)).intervalIntegrable _ _) fun t _ => ?_
    refine integral_mono_on (by positivity)
      (((cc ε hε).comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
      (((cc ε' (hε.trans_le hle)).comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
      fun φ _ => ?_
    exact div_le_div_of_nonneg_right
      (log_le_log (by positivity) (by linarith)) two_pos.le
  have lower : ∀ m : ℕ, A ≤ Leps n (1 / (m + 1)) (Zf zs) := by
    intro m
    refine ge_of_tendsto (((contL _ (ε0 m)).tendsto zs).comp lim) ?_
    filter_upwards [Filter.eventually_ge_atTop m] with j hj
    refine (hA' (σ j)).trans (monoL _ _ _ (ε0 _) ?_)
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : m ≤ σ j := hj.trans (σm.id_le j)
    exact_mod_cast Nat.add_le_add_right this 1
  have Z0 : Zf zs ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := exists_nat_gt (exp ((1 - A) / π))
    have m1 : exp ((1 - A) / π) < m + 1 := hm.trans (by linarith)
    have lg := log_lt_log (exp_pos _) m1
    rw [log_exp, div_lt_iff₀ pi_pos] at lg
    have e : Leps n (1 / (m + 1)) (Zf zs) = -(π * log (m + 1)) := by
      have z : ∀ t φ : ℝ, ws n (Zf zs) t φ = 0 := fun t φ => by rw [h0]; simp [ws]
      unfold Leps
      simp only [z, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        one_div, log_inv, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have := lower m
    rw [e] at this
    linarith
  have Zle := leZ zs zs1
  refine ⟨zs, zs1, fun Z hZ => ?_⟩
  have eZ : Z = Zf zs := hZ
  rw [eZ]
  refine ⟨Z0, degZ zs, Zle, ?_⟩
  have J := le_Jt_of_le_Leps Z0 (degZ zs) Zle lower
  have J' := le_of_mul_le_mul_left J (show (0 : ℝ) < 2 * π by positivity)
  refine le_trans ?_ J'
  have split : (∫ t in (0 : ℝ)..1, H t) - ∫ t in Tfun M n α..Tfun M n β, H t
      = (∫ t in (0 : ℝ)..Tfun M n α, H t) + ∫ t in Tfun M n β..1, H t := by
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rw [← integral_add_adjacent_intervals (Hint 0 z0 _ Tα) (Hint _ Tα 1 o1),
      ← integral_add_adjacent_intervals (Hint _ Tα _ Tβ) (Hint _ Tβ 1 o1)]
    ring
  rw [split]
  have D2 : 0 ≤ 2 + D := by linarith
  have ρs := mul_le_mul_of_nonneg_left (add_le_add L1.2.2 R1.2.2) D2
  have x1 := L1.2.1
  have x2 := R1.2.1
  have nS : 0 ≤ (n : ℝ) / w ^ 2 * S := mul_nonneg (by positivity) S0
  have e1 : (28800 + 6 * (2 + D) * 2) * (n / w ^ 2) * S
      = 28800 * (n / w ^ 2 * S) + 12 * (2 + D) * (n / w ^ 2 * S) := by ring
  have e2 : (28800 + 6 * (2 + D) * 2) * w / n = 28800 * δ + (2 + D) * (6 * δ + 6 * δ) := by
    rw [hδ]; ring
  have p1 := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 12 by norm_num) D2) nS
  have p2 : (0 : ℝ) ≤ 28800 * δ := by positivity
  linarith

end SphericalCapDiscrepancy
