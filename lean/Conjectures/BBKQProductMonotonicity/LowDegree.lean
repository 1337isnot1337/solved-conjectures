import Conjectures.BBKQProductMonotonicity.LowPrograms
import Conjectures.BBKQProductMonotonicity.LowerHalf

/-!
# The coefficients of low degree

`y a b m = p_m - p_{m-3}` is nonnegative for `m < L` in the ranges needed for `a ≥ 37`. For small
`b` this is a packed computation (`checkLow`, the counterpart of `low.cpp`). For `b ≥ lowTop a` an
inclusion-exclusion bound needs only one computation for each `a` (`checkTail`).
-/

namespace BBKQProductMonotonicity

open Finset PowerSeries
open BbkNonnegativeNumerators

/-- `p_m ≥ p_{m-3}` for `m < L`. -/
def LowPos (L a b : ℕ) : Prop := ∀ m < L, 0 ≤ y a b m

/-- `1 / ((1 - X ^ 5) (1 - X ^ 7) ⋯ (1 - X ^ (2 a + 1)))`. -/
noncomputable def rest (a : ℕ) : ℤ⟦X⟧ := ∏ j ∈ Icc 2 a, geom (2 * j + 1)

theorem rest_nonneg (a : ℕ) : Nonneg (rest a) := Nonneg.prod _ fun _ _ => nonneg_geom (by omega)

theorem y_series_eq {a b : ℕ} (ha : 1 ≤ a) : (1 - X ^ 3) * P a b =
    (∏ j ∈ Ico 1 a, (1 - X ^ (2 * b + 1 + 2 * j))) * rest a := by
  have h := one_sub_mul_geom (m := 3) (by omega)
  have h2 : ∏ j ∈ Icc 1 a, geom (2 * j + 1) = geom 3 * rest a := by
    rw [rest, ← Ico_add_one_right_eq_Icc, prod_eq_prod_Ico_succ_bot (by omega),
      ← Ico_add_one_right_eq_Icc]
  rw [P, h2]
  linear_combination (∏ j ∈ Ico 1 a, (1 - X ^ (2 * b + 1 + 2 * j))) * rest a * h

theorem rest_succ {a : ℕ} (ha : 1 ≤ a) : rest (a + 1) * (1 - X ^ (2 * a + 3)) = rest a := by
  have h := one_sub_mul_geom (m := 2 * (a + 1) + 1) (by omega)
  rw [rest, rest, ← insert_Icc_right_eq_Icc_add_one (by omega), prod_insert (by simp),
    show 2 * a + 3 = 2 * (a + 1) + 1 by ring]
  linear_combination (∏ j ∈ Icc 2 a, geom (2 * j + 1)) * h

/-- Multiplication by `1 - X ^ e`. -/
theorem Enc.mulStep {w L e T N : ℕ} {F : ℤ⟦X⟧} (hw : 1 ≤ w) (h : Enc w L T F) (hLN : L ≤ N)
    (hs : small (tops w N) (mulStep w L e T) = true) :
    Enc w L (mulStep w L e T) (F * (1 - X ^ e)) := by
  have hlt : BBKQProductMonotonicity.mulStep w L e T < (2 ^ w) ^ L := by
    rw [← pow_mul]
    exact Nat.mod_lt _ (Nat.pow_pos two_pos)
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨fun _ => 0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    rw [pow_zero, Nat.lt_one_iff] at hlt
    rw [hlt]
    rfl
  have hinv : (1 - X ^ L : ℤ⟦X⟧) * invOfUnit (1 - X ^ L) 1 = 1 :=
    mul_invOfUnit _ _ (by simp [hL.ne'])
  have h1 : F * (1 - X ^ e) * invOfUnit (1 - X ^ L) 1 * (1 - X ^ L) = F * (1 - X ^ e) := by
    rw [mul_assoc _ (invOfUnit _ _), mul_comm (invOfUnit _ _), hinv, mul_one]
  have h2 : Enc w L (BBKQProductMonotonicity.mulStep w L e T)
      (F * (1 - X ^ e) * invOfUnit (1 - X ^ L) 1) := by
    refine h.of_modEq hw hL h1 hlt ?_ hLN hs
    have h3 : (BBKQProductMonotonicity.mulStep w L e T : ℤ) ≡ T * (1 - ((2 ^ w : ℕ) : ℤ) ^ e)
        [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] := by
      refine Int.ModEq.trans ?_ (numerator_modEq w L e T)
      have h4 : BBKQProductMonotonicity.mulStep w L e T = Nat.sub (Nat.add T (Nat.pow 2 (w * L)))
          (Nat.shiftLeft (Nat.mod T (Nat.pow 2 (w * (L - e)))) (w * e)) % (2 ^ w) ^ L := by
        rw [← pow_mul]
        rfl
      rw [h4, Int.natCast_mod, Nat.cast_pow]
      exact Int.mod_modEq _ _
    refine Int.ModEq.trans ?_ h3
    rw [mul_sub, mul_one]
    have h5 : (BBKQProductMonotonicity.mulStep w L e T : ℤ) * ((2 ^ w : ℕ) : ℤ) ^ L ≡ 0
        [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] := Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)
    simpa using h5.sub_left (BBKQProductMonotonicity.mulStep w L e T : ℤ)
  obtain ⟨f, hf, hT⟩ := h2
  refine ⟨f, fun m hm => ⟨(hf m hm).1, ?_⟩, hT⟩
  have h3 := congrArg (coeff m) h1
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', ite_eq_right (by omega), sub_zero,
    (hf m hm).2] at h3
  exact h3.symm

theorem descendLow_sound {w N a : ℕ} (hw : 1 ≤ w) (ha : 1 ≤ a) {n L b T : ℕ} (hnb : n ≤ b)
    (hLN : L ≤ N) (h : descendLow w (tops w N) a n L b T = true)
    (hT : Enc w L T ((1 - X ^ 3) * P a b)) :
    ∀ b' ≤ b, b < b' + n → LowPos (min L ((a - 1) * (b' - 1) + 1)) a b' := by
  induction n generalizing L b T with
  | zero => intro b' _ _; omega
  | succ n ih =>
    rw [descendLow, Bool.and_eq_true] at h
    intro b' hb' hbn
    rcases Nat.eq_or_lt_of_le hb' with rfl | hlt
    · exact fun m hm => hT.nonneg (hm.trans_le (min_le_left _ _))
    · cases n with
      | zero => omega
      | succ n =>
        have h4 := h.2
        have hmin : Nat.min L ((a - 1) * (b - 2) + 1) ≤ L := Nat.min_le_left _ _
        rw [descendLow, Bool.and_eq_true] at h4
        have h5 := ih (by omega) (hmin.trans hLN) h.2
          ((hT.trunc hw hmin).ratioStep hw (by omega) (by
            rw [mul_assoc, P_pred_right ha (by omega), mul_assoc]) (hmin.trans hLN) h4.1)
          b' (by omega) (by omega)
        intro m hm
        refine h5 m (hm.trans_le (le_min (le_min (min_le_left _ _) ?_) (min_le_right _ _)))
        refine (min_le_right _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 1)
        omega

theorem blockLow_sound {w L b : ℕ} {lo : ℕ → ℕ} (hw : 1 ≤ w) {n a T : ℕ} (ha : 1 ≤ a)
    (hlo : ∀ a' ≥ a, 1 ≤ lo a')
    (h : blockLow w L (tops w L) b lo n a T = true) (hT : Enc w L T ((1 - X ^ 3) * P a b)) :
    ∀ a' ≥ a, a' < a + n → ∀ b' ≤ b, lo a' ≤ b' →
      LowPos (min L ((a' - 1) * (b' - 1) + 1)) a' b' := by
  induction n generalizing a T with
  | zero => intro a' _ _; omega
  | succ n ih =>
    rw [blockLow, Bool.and_eq_true, Bool.and_eq_true] at h
    intro a' ha' han b' hb' hb
    rcases Nat.eq_or_lt_of_le ha' with rfl | hlt
    · have := hlo a le_rfl
      exact descendLow_sound hw ha (by omega) le_rfl h.1 hT b' hb' (by omega)
    · exact ih (by omega) (fun a' ha' => hlo a' (by omega)) h.2.2
        (hT.ratioStep hw (by omega) (by rw [mul_assoc, P_succ_left ha, mul_assoc]) le_rfl h.2.1)
        a' hlt (by omega) b' hb' hb

theorem divAll_sound {w L : ℕ} (hw : 1 ≤ w) {next : ℕ → Bool} {n j T : ℕ} (hj : 1 ≤ j)
    (h : divAll w L (tops w L) next n j T = true) (hT : Enc w L T (rest j)) :
    ∃ T', Enc w L T' (rest (j + n)) ∧ next T' = true := by
  induction n generalizing j T with
  | zero => exact ⟨T, hT, h⟩
  | succ n ih =>
    rw [divAll, Bool.and_eq_true] at h
    obtain ⟨T', h1, h2⟩ := ih (by omega) h.2 (hT.divStep hw (by omega) (rest_succ hj) le_rfl h.1)
    exact ⟨T', by rwa [show j + (n + 1) = j + 1 + n by ring], h2⟩

theorem mulAll_sound {w L c : ℕ} (hw : 1 ≤ w) {next : ℕ → Bool} {n j T : ℕ} {F : ℤ⟦X⟧}
    (hj : 1 ≤ j) (h : mulAll w L (tops w L) c next n j T = true)
    (hT : Enc w L T ((∏ i ∈ Ico 1 j, (1 - X ^ (c + 2 * i))) * F)) :
    ∃ T', Enc w L T' ((∏ i ∈ Ico 1 (j + n), (1 - X ^ (c + 2 * i))) * F) ∧ next T' = true := by
  induction n generalizing j T with
  | zero => exact ⟨T, hT, h⟩
  | succ n ih =>
    rw [mulAll, Bool.and_eq_true] at h
    have h3 := hT.mulStep hw le_rfl h.1
    obtain ⟨T', h1, h2⟩ := ih (by omega) h.2 (by
      rw [prod_Ico_succ_top hj]
      convert h3 using 1
      ring)
    exact ⟨T', by rwa [show j + (n + 1) = j + 1 + n by ring], h2⟩

/-- **Soundness of `checkLow`.** -/
theorem lowPos_of_check {w L b a0 n : ℕ} (h : checkLow w L b a0 n = true) (hw : 2 ≤ w)
    (hL : 1 ≤ L) (ha : 1 ≤ a0) : ∀ a ≥ a0, a < a0 + n → ∀ b' ≤ b, lowBottom a ≤ b' →
      LowPos (min L ((a - 1) * (b' - 1) + 1)) a b' := by
  rw [checkLow, Bool.and_eq_true] at h
  have h1 : rest 1 = 1 := by simp [rest]
  obtain ⟨T, hT, h2⟩ := divAll_sound (by omega) le_rfl h.2 (by
    rw [h1]
    exact enc_one hw hL)
  rw [show 1 + (a0 - 1) = a0 by omega] at hT
  obtain ⟨T', hT', h3⟩ := mulAll_sound (by omega) le_rfl h2 (F := rest a0) (by simpa using hT)
  rw [show 1 + (a0 - 1) = a0 by omega, ← y_series_eq ha] at hT'
  refine blockLow_sound (by omega) ha (fun a' ha' => ?_) h3 hT'
  rw [lowBottom]
  split_ifs <;> omega

/-! ### Large `b` -/

/-- If `r` dominates the sum of its shifts by the numbers `M j`, then `r ∏ (1 - X ^ (M j))` has
nonnegative coefficients below `X ^ L`. -/
theorem nonneg_of_dominates {L n : ℕ} {r : ℤ⟦X⟧} {M : ℕ → ℕ} (hr : Nonneg r)
    (h : ∀ m < L, ∑ j ∈ range n, (if M j ≤ m then coeff (m - M j) r else 0) ≤ coeff m r) :
    ∀ k ≤ n, ∀ m < L, 0 ≤ coeff m ((∏ j ∈ range k, (1 - X ^ M j)) * r) ∧
      coeff m ((∏ j ∈ range k, (1 - X ^ M j)) * r) ≤ coeff m r := by
  have step : ∀ k m, coeff m ((∏ j ∈ range (k + 1), (1 - X ^ M j)) * r) =
      coeff m ((∏ j ∈ range k, (1 - X ^ M j)) * r) -
        if M k ≤ m then coeff (m - M k) ((∏ j ∈ range k, (1 - X ^ M j)) * r) else 0 := by
    intro k m
    rw [prod_range_succ, show ∀ A : ℤ⟦X⟧, A * (1 - X ^ M k) * r = A * r - A * r * X ^ M k from
      fun A => by ring, map_sub, coeff_mul_X_pow']
  have main : ∀ k ≤ n, ∀ m < L, 0 ≤ coeff m ((∏ j ∈ range k, (1 - X ^ M j)) * r) ∧
      coeff m ((∏ j ∈ range k, (1 - X ^ M j)) * r) ≤ coeff m r ∧
      coeff m r - ∑ j ∈ range k, (if M j ≤ m then coeff (m - M j) r else 0) ≤
        coeff m ((∏ j ∈ range k, (1 - X ^ M j)) * r) := by
    intro k
    induction k with
    | zero => intro _ m _; simpa using hr m
    | succ k ih =>
      intro hk m hm
      obtain ⟨h1, h2, h3⟩ := ih (by omega) m hm
      rw [step, sum_range_succ]
      have h4 : 0 ≤ (if M k ≤ m then coeff (m - M k) ((∏ j ∈ range k, (1 - X ^ M j)) * r) else 0) ∧
          (if M k ≤ m then coeff (m - M k) ((∏ j ∈ range k, (1 - X ^ M j)) * r) else 0) ≤
          (if M k ≤ m then coeff (m - M k) r else 0) := by
        split_ifs
        · obtain ⟨h5, h6, _⟩ := ih (by omega) (m - M k) (by omega)
          exact ⟨h5, h6⟩
        · exact ⟨le_rfl, le_rfl⟩
      have h5 : ∑ j ∈ range (k + 1), (if M j ≤ m then coeff (m - M j) r else 0) ≤
          ∑ j ∈ range n, (if M j ≤ m then coeff (m - M j) r else 0) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun j _ _ => by
          split_ifs
          exacts [hr _, le_rfl]
      rw [sum_range_succ] at h5
      have h6 := h m hm
      refine ⟨by linarith, by linarith, by linarith⟩
  exact fun k hk m hm => ⟨(main k hk m hm).1, (main k hk m hm).2.1⟩

/-- The coefficient of `r / (1 - X ^ 2)` bounds sums of coefficients of `r` in steps of `2`. -/
theorem sum_le_coeff {r c : ℤ⟦X⟧} (hr : Nonneg r) (hc : c * (1 - X ^ 2) = r) (n : ℕ) :
    ∀ i k : ℕ, ∑ j ∈ range n, (if 2 * (i + j) ≤ k then coeff (k - 2 * (i + j)) r else 0) ≤
      coeff k c := by
  have h1 : ∀ k, coeff k c = coeff k r + if 2 ≤ k then coeff (k - 2) c else 0 := by
    intro k
    rw [← hc, mul_sub, mul_one, map_sub, coeff_mul_X_pow']
    ring
  have h2 : ∀ k, 0 ≤ coeff k c := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rw [h1]
      split_ifs
      · exact add_nonneg (hr _) (ih _ (by omega))
      · simpa using hr k
  induction n with
  | zero => intro i k; simpa using h2 k
  | succ n ih =>
    intro i k
    rcases Nat.lt_or_ge k (2 * i) with h | h
    · rw [sum_eq_zero fun j _ => ite_eq_right (by omega)]
      exact h2 k
    · have e1 : ∀ i k : ℕ, 2 * i ≤ k → coeff (k - 2 * i) c ≤ coeff k c := by
        intro i
        induction i with
        | zero => intro k _; simp
        | succ i ihi =>
          intro k hk
          refine le_trans ?_ (ihi k (by omega))
          rw [h1 (k - 2 * i), ite_eq_left (by omega), show k - 2 * i - 2 = k - 2 * (i + 1) by omega]
          linarith [hr (k - 2 * i)]
      refine le_trans ?_ (e1 i k h)
      rw [sum_range_succ', h1]
      have e2 : ∑ j ∈ range n, (if 2 * (i + (j + 1)) ≤ k then coeff (k - 2 * (i + (j + 1))) r
          else 0) = ∑ j ∈ range n, (if 2 * (1 + j) ≤ k - 2 * i then
            coeff (k - 2 * i - 2 * (1 + j)) r else 0) := by
        refine sum_congr rfl fun j _ => ?_
        rw [show k - 2 * (i + (j + 1)) = k - 2 * i - 2 * (1 + j) by omega]
        exact if_congr (by omega) rfl rfl
      rw [e2, add_zero, ite_eq_left h, add_comm]
      refine add_le_add_right ?_ _
      have e3 := ih 0 (k - 2 * i - 2)
      split_ifs with h3
      · refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) e3
        rw [show k - 2 * i - 2 * (1 + j) = k - 2 * i - 2 - 2 * (0 + j) by omega]
        exact if_congr (by omega) rfl rfl
      · rw [sum_eq_zero fun j _ => ite_eq_right (by omega)]

theorem Enc.dominates {w L s T U : ℕ} {F G : ℤ⟦X⟧} (hw : 1 ≤ w) (hF : Enc w L T F)
    (hG : Enc w L U G) (h : dominates w L (tops w L) s T U = true) :
    ∀ m < L, (if s ≤ m then coeff (m - s) G else 0) ≤ coeff m F := by
  rw [BBKQProductMonotonicity.dominates, Bool.and_eq_true] at h
  obtain ⟨f, hf, rfl⟩ := hF
  obtain ⟨g, hg, rfl⟩ := hG
  set S := Nat.shiftLeft (Nat.mod (∑ m ∈ range L, g m * (2 ^ w) ^ m) (Nat.pow 2 (w * (L - s))))
    (w * s) with hS
  set Z := Nat.sub (∑ m ∈ range L, f m * (2 ^ w) ^ m) S with hZ
  have h2 : Z + S = ∑ m ∈ range L, f m * (2 ^ w) ^ m := Nat.eq_of_beq_eq_true h.2
  have hp := pow_half_add hw
  have hp0 : 0 < 2 ^ (w - 1) := by positivity
  have hflt := sum_digits_lt fun m (hm : m < L) => (hf m hm).1.trans (pow_half_lt hw)
  obtain ⟨z, hz, hzs⟩ := exists_digits (B := 2 ^ w) (L := L) (T := Z) (by positivity) (by omega)
  have hz' := small_digits hw le_rfl (fun m _ => hz m) (by rw [← hzs]; exact h.1)
  have hS' : S = (∑ m ∈ range L, g m * (2 ^ w) ^ m) % (2 ^ w) ^ (L - s) * (2 ^ w) ^ s := by
    rw [hS, ← pow_mul, ← pow_mul, ← Nat.shiftLeft_eq]
    rfl
  have key : ∀ m < L, z m + (if s ≤ m then g (m - s) else 0) = f m := by
    have b1 : ∀ m < L, z m + (if s ≤ m then g (m - s) else 0) < 2 ^ w := fun m hm => by
      have h1 := hz' m hm
      split_ifs with h
      · have := (hg (m - s) (by omega)).1
        omega
      · omega
    refine digits_unique b1 (fun m hm => (hf m hm).1.trans (pow_half_lt hw)) ?_
    refine Nat.ModEq.eq_of_lt_of_lt (m := (2 ^ w) ^ L) ?_ (sum_digits_lt b1) hflt
    rw [← Int.natCast_modEq_iff, ← h2, hzs, hS']
    simp only [add_mul, sum_add_distrib]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow]
    exact Int.ModEq.add_left _ ((shift_digits (2 ^ w) L s g).trans (shift_mod _ _ _ _).symm)
  intro m hm
  have h3 := key m hm
  rw [(hf m hm).2]
  split_ifs at h3 ⊢ with h4
  · rw [(hg (m - s) (by omega)).2]
    exact_mod_cast (show g (m - s) ≤ f m by omega)
  · positivity

theorem tailLow_sound {w L : ℕ} {s : ℕ → ℕ} (hw : 1 ≤ w) {n a T U : ℕ} (ha : 1 ≤ a)
    (h : tailLow w L (tops w L) s n a T U = true) (hT : Enc w L T (rest a))
    (hU : Enc w L U (rest a * geom 2)) : ∀ a' ≥ a, a' < a + n →
      ∀ m < L, (if s a' ≤ m then coeff (m - s a') (rest a' * geom 2) else 0) ≤
        coeff m (rest a') := by
  induction n generalizing a T U with
  | zero => intro a' _ _; omega
  | succ n ih =>
    rw [tailLow, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    intro a' ha' han
    rcases Nat.eq_or_lt_of_le ha' with rfl | hlt
    · exact hT.dominates hw hU h.1
    · exact ih (by omega) h.2.2.2 (hT.divStep hw (by omega) (rest_succ ha) le_rfl h.2.1)
        (hU.divStep hw (by omega) (by rw [← rest_succ ha]; ring) le_rfl h.2.2.1) a' hlt (by omega)

theorem tailStart_sound {w L : ℕ} (hw : 1 ≤ w) {next : ℕ → ℕ → Bool} {n j T U : ℕ} (hj : 1 ≤ j)
    (h : tailStart w L (tops w L) next n j T U = true) (hT : Enc w L T (rest j))
    (hU : Enc w L U (rest j * geom 2)) :
    ∃ T' U', Enc w L T' (rest (j + n)) ∧ Enc w L U' (rest (j + n) * geom 2) ∧
      next T' U' = true := by
  induction n generalizing j T U with
  | zero => exact ⟨T, U, hT, hU, h⟩
  | succ n ih =>
    rw [tailStart, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨T', U', h1, h2, h3⟩ := ih (by omega) h.2.2
      (hT.divStep hw (by omega) (rest_succ hj) le_rfl h.1)
      (hU.divStep hw (by omega) (by rw [← rest_succ hj]; ring) le_rfl h.2.1)
    exact ⟨T', U', by rwa [show j + (n + 1) = j + 1 + n by ring],
      by rwa [show j + (n + 1) = j + 1 + n by ring], h3⟩

/-- The inequality behind `checkTail` passes from `a1` to all larger `a`. -/
theorem dominates_of_le {L s a1 : ℕ} (ha : 1 ≤ a1)
    (h : ∀ m < L, (if s ≤ m then coeff (m - s) (rest a1 * geom 2) else 0) ≤ coeff m (rest a1)) :
    ∀ a ≥ a1, ∀ m < L, (if s ≤ m then coeff (m - s) (rest a * geom 2) else 0) ≤
      coeff m (rest a) := by
  intro a haa
  induction a, haa using Nat.le_induction with
  | base => exact h
  | succ a haa ih =>
    intro m hm
    have h1 := one_sub_mul_geom (m := 2 * a + 3) (by omega)
    have h2 : rest (a + 1) = rest a * geom (2 * a + 3) := by
      rw [← rest_succ (show 1 ≤ a by omega), mul_assoc, h1, mul_one]
    have h3 : rest (a + 1) - rest (a + 1) * geom 2 * X ^ s =
        (rest a - rest a * geom 2 * X ^ s) * geom (2 * a + 3) := by rw [h2]; ring
    have h4 : 0 ≤ coeff m (rest (a + 1) - rest (a + 1) * geom 2 * X ^ s) := by
      rw [h3, coeff_mul]
      refine sum_nonneg fun p hp => mul_nonneg ?_ (nonneg_geom (by omega) _)
      have := ih p.1 (by have := mem_antidiagonal.1 hp; omega)
      rw [map_sub, coeff_mul_X_pow']
      linarith
    rw [map_sub, coeff_mul_X_pow'] at h4
    linarith

/-- **Soundness of `checkTail`.** -/
theorem lowPos_of_checkTail {w L a0 n : ℕ} (h : checkTail w L a0 n = true) (hw : 2 ≤ w)
    (hL : 1 ≤ L) (ha : 1 ≤ a0) :
    ∀ a1 ≥ a0, a1 < a0 + n → ∀ a ≥ a1, ∀ b ≥ lowTop a1, LowPos L a b := by
  rw [checkTail, Bool.and_eq_true] at h
  have h1 : rest 1 = 1 := by simp [rest]
  have h2 := one_sub_mul_geom (m := 2) (by omega)
  have hone := enc_one (w := w) (L := L) hw hL
  obtain ⟨T, U, hT, hU, h3⟩ := tailStart_sound (by omega) le_rfl h.2 (by rwa [h1])
    (hone.divStep (by omega) (by omega) (by rw [h1, one_mul, mul_comm, h2]) le_rfl h.1)
  rw [show 1 + (a0 - 1) = a0 by omega] at hT hU
  intro a1 ha' han a haa b hb m hm
  have h4 := dominates_of_le (by omega) (tailLow_sound (by omega) ha h3 hT hU a1 ha' han) a haa
  rw [y, y_series_eq (by omega), prod_Ico_eq_prod_range]
  refine (nonneg_of_dominates (L := L) (n := a - 1) (rest_nonneg a) (fun m hm => ?_) (a - 1) le_rfl
    m hm).1
  refine le_trans ?_ (h4 m hm)
  have h5 := sum_le_coeff (rest_nonneg a) (c := rest a * geom 2)
    (by rw [mul_assoc, mul_comm (geom 2), h2, mul_one]) (a - 1) (b - lowTop a1) (m - (2 * lowTop a1 + 3))
  split_ifs with h6
  · refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) h5
    rw [show m - (2 * b + 1 + 2 * (1 + j)) =
      m - (2 * lowTop a1 + 3) - 2 * (b - lowTop a1 + j) by omega]
    exact if_congr (by omega) rfl rfl
  · rw [sum_eq_zero fun j _ => ite_eq_right (by omega)]

end BBKQProductMonotonicity
