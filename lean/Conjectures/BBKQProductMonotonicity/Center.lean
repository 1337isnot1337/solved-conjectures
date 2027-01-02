import Conjectures.BBKQProductMonotonicity.LowDegree
import Conjectures.BBKQProductMonotonicity.Low.Part18
import Conjectures.BBKQProductMonotonicity.PhiLarge3
import Conjectures.BBKQProductMonotonicity.SaddleBound

/-!
# End of the proof for `a ≥ 37`

Section 8 of the written proof: the coefficients `y(m)` of `(1 - q ^ 3) P a b` are nonnegative in
the lower half, and near the centre they are larger than `2 Φ`. So all coefficients of `P a b` are
nonnegative.
-/

namespace BBKQProductMonotonicity

open Real Finset BbkNonnegativeNumerators

/-- **Section 8, upper half.** Here `N = (a - 1) (b - 1)`. -/
theorem nonneg_of_center {a b N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : N = (a - 1) * (b - 1))
    (hN4 : 4 ≤ N) (h0 : ∀ m ≤ N, 0 ≤ y a b m) (h1 : ∀ t ≤ 2, 2 * PhiSum a b ≤ y a b (N - t)) :
    Nonneg (P a b) := by
  set p : ℕ → ℤ := fun m => PowerSeries.coeff m (P a b) with hp
  have hy : ∀ m, y a b m = p m - if 3 ≤ m then p (m - 3) else 0 := y_eq a b
  have hp0 : ∀ m ≤ N, 0 ≤ p m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have h2 := h0 m hm
      rw [hy] at h2
      split_ifs at h2
      · linarith [ih (m - 3) (by omega) (by omega)]
      · linarith
  have hstep : ∀ m, m + 3 ≤ N → p m ≤ p (m + 3) := fun m hm => by
    have h2 := h0 (m + 3) hm
    rw [hy, ite_eq_left (by omega), Nat.add_sub_cancel] at h2
    linarith
  have hle : ∀ m ≤ N, y a b m ≤ p m := fun m hm => by
    rw [hy]
    split_ifs
    · linarith [hp0 (m - 3) (by omega)]
    · linarith
  obtain ⟨-, r2⟩ := reciprocity ha hb (by omega)
  rw [← hN] at r2
  have hs : ∀ m : ℤ, (s a b m).re ≤ cQ a b + PhiSum a b := fun m => by
    have h2 := (Complex.abs_re_le_norm _).trans (norm_s_sub_le ha b m)
    rw [Complex.sub_re, show ((cQ a b : ℚ) : ℂ).re = ((cQ a b : ℚ) : ℝ) from Complex.ratCast_re _,
      abs_le] at h2
    linarith
  have hr : ∀ m k, m + k = 2 * N - 3 → (p m : ℝ) + p k ≤ cQ a b + PhiSum a b := by
    intro m k hk
    have h3 := congrArg Complex.re (r2 m (by omega))
    rw [show 2 * N - 3 - m = k by omega, Complex.add_re, Complex.intCast_re,
      Complex.intCast_re] at h3
    linarith [hs m]
  have hlow : ∀ m ≤ N, (y a b m : ℝ) ≤ p m := fun m hm => by exact_mod_cast hle m hm
  have hc2 : (p (N - 2) : ℝ) ≤ cQ a b - PhiSum a b := by
    linarith [hr (N - 2) (N - 1) (by omega), hlow (N - 1) (by omega), h1 1 (by omega)]
  have hc3 : (p (N - 3) : ℝ) ≤ cQ a b - PhiSum a b := by
    have := h1 0 (by omega)
    rw [Nat.sub_zero] at this
    linarith [hr (N - 3) N (by omega), hlow N le_rfl]
  have hc4 : (p (N - 4) : ℝ) ≤ cQ a b - PhiSum a b := by
    have h3 : (p (N - 4) : ℝ) ≤ p (N - 1) := by
      have := hstep (N - 4) (by omega)
      rw [show N - 4 + 3 = N - 1 by omega] at this
      exact_mod_cast this
    linarith [hr (N - 1) (N - 2) (by omega), hlow (N - 2) (by omega), h1 2 le_rfl]
  have hup : ∀ k m, m + k = N - 2 → (p m : ℝ) ≤ cQ a b - PhiSum a b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro m hm
      rcases Nat.lt_or_ge k 3 with h | h
      · interval_cases k
        · rwa [show m = N - 2 by omega]
        · rwa [show m = N - 3 by omega]
        · rwa [show m = N - 4 by omega]
      · have h3 : (p m : ℝ) ≤ p (m + 3) := by exact_mod_cast hstep m (by omega)
        exact h3.trans (ih (k - 3) (by omega) (m + 3) (by omega))
  refine nonneg_of_lower_half ha hb (by omega) (L := cQ a b - PhiSum a b) (by linarith)
    (fun m hm => hp0 m (by omega)) fun m hm => hup (N - 2 - m) m (by omega)

/-! ### Low degrees -/

theorem lowTop_cases (a : ℕ) : (a ≤ 38 ∧ lowTop a = 424) ∨ (39 ≤ a ∧ a ≤ 41 ∧ lowTop a = 404) ∨
    (42 ≤ a ∧ a ≤ 45 ∧ lowTop a = 385) ∨ (46 ≤ a ∧ a ≤ 50 ∧ lowTop a = 353) ∨
    (51 ≤ a ∧ a ≤ 58 ∧ lowTop a = 322) ∨ (59 ≤ a ∧ a ≤ 80 ∧ lowTop a = 285) ∨
    (81 ≤ a ∧ a ≤ 86 ∧ lowTop a = 228) ∨ (87 ≤ a ∧ a ≤ 93 ∧ lowTop a = 220) ∨
    (94 ≤ a ∧ a ≤ 101 ∧ lowTop a = 212) ∨ (102 ≤ a ∧ a ≤ 114 ∧ lowTop a = 204) ∨
    (115 ≤ a ∧ lowTop a = 194) := by
  have h : ∀ n, Nat.ble a n = true ↔ a ≤ n := fun n => by rw [Nat.ble_eq]
  generalize hv : lowTop a = v
  rw [lowTop] at hv
  simp only [h] at hv
  clear h
  split_ifs at hv <;> omega

/-- **The third computation of Section 3**, with `6400` in place of `5264`: `y(m) ≥ 0` for `m ≤ 6400`
in the lower half. Here `a ≥ 81`, or `37 ≤ a ≤ 80` and `b ≥ 4 a - 3`. -/
theorem y_nonneg_low {a b m : ℕ} (ha : 37 ≤ a) (hab : a ≤ b) (h1 : a ≤ 80 → 4 * a - 3 ≤ b)
    (hm : m ≤ (a - 1) * (b - 1)) (hm' : m ≤ 6400) : 0 ≤ y a b m := by
  rcases Nat.lt_or_ge b (lowTop a) with hb | hb
  · have hbot : lowBottom a ≤ b := by
      rw [lowBottom]
      simp only [Nat.ble_eq]
      split_ifs <;> omega
    have key : ∀ {w G a0 n : ℕ}, checkLow w 6401 G a0 n = true → 2 ≤ w → 1 ≤ a0 → a0 ≤ a →
        a < a0 + n → b ≤ G → 0 ≤ y a b m := fun h hw h3 h4 h5 h6 =>
      lowPos_of_check h hw (by norm_num) h3 a h4 h5 b h6 hbot m (by omega)
    have htop := lowTop_cases a
    rcases Nat.lt_or_ge a 40 with h | h
    · exact key low_37 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 43 with h | h
    · exact key low_40 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 47 with h | h
    · exact key low_43 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 52 with h | h
    · exact key low_47 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 59 with h | h
    · exact key low_52 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 72 with h | h
    · exact key low_59 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 86 with h | h
    · exact key low_81 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 91 with h | h
    · exact key low_86 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 96 with h | h
    · exact key low_91 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 102 with h | h
    · exact key low_96 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 109 with h | h
    · exact key low_102 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 116 with h | h
    · exact key low_109 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 125 with h | h
    · exact key low_116 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 135 with h | h
    · exact key low_125 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 148 with h | h
    · exact key low_135 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge a 166 with h | h
    · exact key low_148 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    exact key low_166 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  · rcases Nat.lt_or_ge a 116 with h | h
    · exact lowPos_of_checkTail low_tail (by norm_num) (by norm_num) (by norm_num) a ha (by omega) a
        le_rfl b hb m (by omega)
    · refine lowPos_of_checkTail low_tail (by norm_num) (by norm_num) (by norm_num) 115 (by norm_num)
        (by norm_num) a (by omega) b (le_trans (by decide) (show 194 ≤ b from ?_)) m (by omega)
      have := lowTop_cases a
      omega

/-! ### The comparison of the centre with `Φ` -/

theorem prod_zz (A B : ℕ) : ∏ i ∈ range A, (zz i + B) / zz i = 3 * (cQ (A + 1) (B + 1) : ℝ) := by
  have e1 : ∏ j ∈ Ico 1 (A + 1), (2 * (B + 1) + 1 + 2 * j) = ∏ i ∈ range A, (2 * i + 5 + 2 * B) := by
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    exact prod_congr rfl fun i _ => by ring
  have e2 : ∏ j ∈ Icc 1 (A + 1), (2 * j + 1) = (∏ i ∈ range A, (2 * i + 5)) * 3 := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel, prod_range_succ']
    exact congrArg₂ _ (prod_congr rfl fun i _ => by ring) rfl
  rw [cQ, e1, e2]
  have h0 : (0 : ℝ) < ∏ i ∈ range A, (2 * i + 5 : ℝ) := prod_pos fun i _ => by positivity
  have e3 : ∏ i ∈ range A, (zz i + B) / zz i =
      (∏ i ∈ range A, (2 * i + 5 + 2 * B : ℝ)) / ∏ i ∈ range A, (2 * i + 5 : ℝ) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [zz]
    field_simp
  rw [e3]
  push_cast
  field_simp

/-- `2 Φ` is smaller than the central coefficients. -/
theorem two_phi_le {a b t : ℕ} {κ ε : ℝ} (h : Regime (a - 1) (b - 1)) (hN : 6402 ≤ (a - 1) * (b - 1))
    (hb : 2 * b + 4 ≤ 2 * a ^ 2 + a) (ht : t ≤ 2) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 0.3)
    (hκ' : a - 1 ≤ 80 ∨ κ ≤ 0.02) (hΦ : PhiSum a b ≤ ε * cQ a b) (hε : ε * a ^ 3 ≤ 2.79 * κ) :
    2 * PhiSum a b ≤ y a b ((a - 1) * (b - 1) - t) := by
  have h1 := y_ge h hκ0 hκ hκ' (Nat.sub_add_cancel (show t ≤ (a - 1) * (b - 1) by omega)) (by omega)
  have hA := h.1
  have hAB := h.2.1
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = B + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 hA hAB ⊢
  have hc : (0 : ℝ) < cQ (A + 1) (B + 1) := by exact_mod_cast cQ_pos _ _
  rw [prod_zz] at h1
  set c : ℝ := ((cQ (A + 1) (B + 1) : ℚ) : ℝ)
  have hA' : (36 : ℝ) ≤ A := by exact_mod_cast hA
  have hB' : (36 : ℝ) ≤ B := hA'.trans (by exact_mod_cast hAB)
  have hsA : 6 ≤ √(A : ℝ) := le_sqrt_of_sq_le (by norm_num; exact hA)
  have hsA2 : √(A : ℝ) ≤ A / 6 := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ A by linarith)]
  have hb' : 2 * ((B : ℝ) + 1) + 4 ≤ 2 * ((A : ℝ) + 1) ^ 2 + (A + 1) := by exact_mod_cast hb
  have hBA : B * √(A : ℝ) ≤ ((A : ℝ) + 1) ^ 3 / 6 := by
    have h2 : (B : ℝ) ≤ (A + 1) ^ 2 + (A + 1) / 2 := by linarith
    calc B * √(A : ℝ) ≤ ((A + 1) ^ 2 + (A + 1) / 2) * (A / 6) := by gcongr
      _ ≤ _ := by nlinarith
  have he : 0.975 ≤ exp (-((t : ℝ) / 80)) := by
    have h2 : (t : ℝ) ≤ 2 := by exact_mod_cast ht
    linarith [add_one_le_exp (-((t : ℝ) / 80))]
  have hP : 0 < B * √(A : ℝ) := by positivity
  have h3 : 3 * c * 0.975 * (κ / (((A : ℝ) + 1) ^ 3 / 6)) ≤
      y (A + 1) (B + 1) (A * B - t) * π := by
    refine le_trans ?_ h1
    gcongr
  have hπ := pi_lt_d4
  have h4 : 2 * PhiSum (A + 1) (B + 1) * π ≤ 3 * c * 0.975 * (κ / (((A : ℝ) + 1) ^ 3 / 6)) := by
    have h5 : ε ≤ 2.79 * κ / ((A : ℝ) + 1) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hε
    have h6 : PhiSum (A + 1) (B + 1) ≤ 2.79 * κ / ((A : ℝ) + 1) ^ 3 * c :=
      hΦ.trans (mul_le_mul_of_nonneg_right h5 hc.le)
    calc 2 * PhiSum (A + 1) (B + 1) * π ≤ 2 * (2.79 * κ / ((A : ℝ) + 1) ^ 3 * c) * 3.1416 := by
          gcongr
      _ = 17.529 * (κ / ((A : ℝ) + 1) ^ 3 * c) + 0.001128 * (κ / ((A : ℝ) + 1) ^ 3 * c) := by ring
      _ ≤ 17.55 * (κ / ((A : ℝ) + 1) ^ 3 * c) := by
          have : 0 ≤ κ / ((A : ℝ) + 1) ^ 3 * c := by positivity
          linarith
      _ = _ := by field_simp; ring
  exact le_of_mul_le_mul_right (h4.trans h3) pi_pos

theorem phiQ_le {a : ℕ} (h1 : 37 ≤ a) (h2 : a ≤ 50) : phiQ a (3 * a) ≤ 1 / 100000000 := by
  interval_cases a
  · exact phiQ_37
  · exact phiQ_38
  · exact phiQ_39
  · exact phiQ_40
  · exact phiQ_41
  · exact phiQ_42
  · exact phiQ_43
  · exact phiQ_44
  · exact phiQ_45
  · exact phiQ_46
  · exact phiQ_47
  · exact phiQ_48
  · exact phiQ_49
  · exact phiQ_50

/-- **Theorem 2** for `a ≥ 37` and the pairs `(a, b)` that Sections 4 to 8 treat here. -/
theorem P_nonneg_of_center {a b : ℕ} (ha : 37 ≤ a) (hab : a ≤ b) (h1 : a ≤ 80 → 4 * a - 3 ≤ b)
    (h2 : a ≤ 120 → 2 * a - 1 ≤ b) (hN : 6402 ≤ (a - 1) * (b - 1))
    (hb : 2 * b + 4 ≤ 2 * a ^ 2 + a) : Nonneg (P a b) := by
  have hR : Regime (a - 1) (b - 1) := ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
  have hc : (0 : ℝ) < cQ a b := by exact_mod_cast cQ_pos a b
  refine nonneg_of_center (by omega) (by omega) rfl (by omega) (fun m hm => ?_) fun t ht => ?_
  · rcases Nat.le_total m 6400 with h | h
    · exact y_nonneg_low ha hab h1 hm h
    · have := y_nonneg hR hm h
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
  · have ha0 : (0 : ℝ) < (a : ℝ) ^ 3 := by positivity
    rcases Nat.lt_or_ge a 51 with h | h
    · refine two_phi_le hR hN hb ht (κ := 0.3) (ε := 1 / 100000000) (by norm_num) le_rfl
        (.inl (by omega)) ?_ ?_
      · have h3 := PhiSum_le_phiQ (a := a) (b0 := 3 * a) (b := b) (by omega) (by omega)
        have h4 := (Rat.cast_le (K := ℝ)).2 (phiQ_le ha (by omega))
        push_cast at h4
        refine h3.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h4 hc.le
      · have h3 : (a : ℝ) ≤ 50 := by exact_mod_cast (show a ≤ 50 by omega)
        have h4 : (a : ℝ) ^ 3 ≤ 50 ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
        norm_num at h4 ⊢
        linarith
    · have h3 : PhiSum a b ≤ lemmaBound a * cQ a b :=
        (div_le_iff₀ hc).1 (lemma_8_1 (by omega) hab)
      have h4 := lemmaBound_cube h
      rcases Nat.lt_or_ge a 82 with h' | h'
      · refine two_phi_le hR hN hb ht (κ := 0.3) (by norm_num) le_rfl (.inl (by omega)) h3
          (h4.trans ?_)
        have : (0.9 : ℝ) ^ (a - 51) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      · refine two_phi_le hR hN hb ht (κ := 0.02) (by norm_num) (by norm_num) (.inr le_rfl) h3
          (h4.trans ?_)
        have : (0.9 : ℝ) ^ (a - 51) ≤ 0.9 ^ 31 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        norm_num at this ⊢
        linarith

end BBKQProductMonotonicity
