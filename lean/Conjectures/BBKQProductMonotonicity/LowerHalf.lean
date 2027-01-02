import Conjectures.BBKQProductMonotonicity.PackedSeries
import Conjectures.BBKQProductMonotonicity.PhiBound
import Conjectures.BBKQProductMonotonicity.Reduction

/-!
# The packed check of the lower half

`checkRange w a b n` computes the coefficients `p_m` of `P a b'`, `m ≤ (a-1)(b'-1) - 2`, for the
`n` values `b' = b, b - 1, …`, and tests `0 ≤ p_m ≤ 0.61 c`. This is the computation of `rect.cpp`
in the written proof, with the constant `0.61` in place of `0.6`.
-/

namespace BBKQProductMonotonicity

open Finset PowerSeries
open BbkNonnegativeNumerators

/-- The coefficients of `P a b` in the lower half are between `0` and `0.61 c`. -/
def LowerHalf (a b : ℕ) : Prop := ∀ m ≤ (a - 1) * (b - 1) - 2,
  0 ≤ coeff m (P a b) ∧ ((coeff m (P a b) : ℤ) : ℚ) ≤ 0.61 * cQ a b

theorem prodBelow_eq (f : ℕ → ℕ) (n : ℕ) : prodBelow f n = ∏ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodBelow, ih, prod_range_succ]

theorem P_succ_left {j b : ℕ} (hj : 1 ≤ j) :
    P (j + 1) b * (1 - X ^ (2 * j + 3)) = P j b * (1 - X ^ (2 * b + 1 + 2 * j)) := by
  have h := one_sub_mul_geom (m := 2 * (j + 1) + 1) (by omega)
  rw [P, P, prod_Ico_succ_top hj, ← insert_Icc_right_eq_Icc_add_one (by omega),
    prod_insert (by simp), show 2 * j + 3 = 2 * (j + 1) + 1 by ring]
  linear_combination (∏ j ∈ Ico 1 j, (1 - X ^ (2 * b + 1 + 2 * j))) *
    (1 - X ^ (2 * b + 1 + 2 * j)) * (∏ j ∈ Icc 1 j, geom (2 * j + 1)) * h

theorem P_pred_right {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    P a (b - 1) * (1 - X ^ (2 * a + 2 * b - 1)) = P a b * (1 - X ^ (2 * b + 1)) := by
  have h1 : ∏ j ∈ Ico 1 a, (1 - X ^ (2 * (b - 1) + 1 + 2 * j) : ℤ⟦X⟧) =
      ∏ j ∈ range (a - 1), (1 - X ^ (2 * b + 1 + 2 * j)) := by
    rw [prod_Ico_eq_prod_range]
    exact prod_congr rfl fun j _ => by rw [show 2 * (b - 1) + 1 + 2 * (1 + j) = 2 * b + 1 + 2 * j by
      omega]
  have h2 : ∏ j ∈ Ico 1 a, (1 - X ^ (2 * b + 1 + 2 * j) : ℤ⟦X⟧) =
      ∏ j ∈ range (a - 1), (1 - X ^ (2 * b + 1 + 2 * (j + 1))) := by
    rw [prod_Ico_eq_prod_range]
    exact prod_congr rfl fun j _ => by rw [add_comm 1 j]
  have h3 := prod_range_succ (fun j => (1 - X ^ (2 * b + 1 + 2 * j) : ℤ⟦X⟧)) (a - 1)
  have h4 := prod_range_succ' (fun j => (1 - X ^ (2 * b + 1 + 2 * j) : ℤ⟦X⟧)) (a - 1)
  rw [h3, mul_zero, add_zero] at h4
  rw [P, P, h1, h2, show 2 * a + 2 * b - 1 = 2 * b + 1 + 2 * (a - 1) by omega]
  linear_combination (∏ j ∈ Icc 1 a, geom (2 * j + 1)) * h4

theorem raise_sound {w L b : ℕ} (hw : 1 ≤ w) {next : ℕ → Bool} (M : ℤ⟦X⟧) {n j T : ℕ} (hj : 1 ≤ j)
    (h : raise w L (tops w L) b next n j T = true) (hT : Enc w L T (M * P j b)) :
    ∃ T', Enc w L T' (M * P (j + n) b) ∧ next T' = true := by
  induction n generalizing j T with
  | zero => exact ⟨T, hT, h⟩
  | succ n ih =>
    rw [raise, Bool.and_eq_true] at h
    have := hT.ratioMul hw (show 0 < 2 * j + 3 by omega) (e := 2 * b + 1 + 2 * j)
      (G := M * P (j + 1) b) (by rw [mul_assoc, P_succ_left hj, mul_assoc]) le_rfl h.1
    obtain ⟨T', h1, h2⟩ := ih (by omega) h.2 this
    exact ⟨T', by rwa [show j + (n + 1) = j + 1 + n by ring], h2⟩

theorem descend_sound {w N a : ℕ} (hw : 1 ≤ w) (ha : 2 ≤ a) {n b num T : ℕ}
    (hN : (a - 1) * (b - 1) - 1 ≤ N) (hnb : n ≤ b)
    (hnum : num = ∏ j ∈ Ico 1 a, (2 * b + 1 + 2 * j))
    (h : descend w (ones w N) (tops w N) a (∏ j ∈ Icc 1 a, (2 * j + 1)) n b num T = true)
    (hT : Enc w ((a - 1) * (b - 1) - 1) T (P a b)) :
    ∀ b', 3 ≤ b' → b' ≤ b → b < b' + n → 3 ≤ (a - 1) * (b' - 1) → LowerHalf a b' := by
  induction n generalizing b num T with
  | zero => intro b' _ h1 h2; omega
  | succ n ih =>
    rw [descend, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    intro b' hb3 hb' hbn hab
    rcases Nat.eq_or_lt_of_le hb' with rfl | hlt
    · intro m hm
      have hm' : m < (a - 1) * (b' - 1) - 1 := by omega
      have hp : 0 < 2 ^ (w - 1) := by positivity
      refine ⟨hT.nonneg hm', ?_⟩
      have h4 := hT.le_of_small hw hN ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) h2 hm'
      have hD : 0 < ∏ j ∈ Icc 1 a, (2 * j + 1) := prod_pos fun _ _ => by omega
      have h5 : coeff m (P a b') ≤ (61 * num / (100 * ∏ j ∈ Icc 1 a, (2 * j + 1)) : ℕ) := by
        rcases Nat.lt_or_ge (61 * num / (100 * ∏ j ∈ Icc 1 a, (2 * j + 1))) (2 ^ (w - 1)) with h | h
        · have : ((2 ^ (w - 1) - 1 - 61 * num / (100 * ∏ j ∈ Icc 1 a, (2 * j + 1)) : ℕ) : ℤ) =
              2 ^ (w - 1) - 1 - (61 * num / (100 * ∏ j ∈ Icc 1 a, (2 * j + 1)) : ℕ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [this] at h4
          linarith
        · have h6 : ((2 ^ (w - 1) : ℕ) : ℤ) ≤
              (61 * num / (100 * ∏ j ∈ Icc 1 a, (2 * j + 1)) : ℕ) := by exact_mod_cast h
          push_cast at h6 h4 ⊢
          have h7 : (0 : ℤ) ≤
            ((2 ^ (w - 1) - 1 - 61 * num / (100 * ∏ j ∈ Icc 1 a, (2 * j + 1)) : ℕ) : ℤ) := by
            positivity
          linarith
      have h6 : ((coeff m (P a b') : ℤ) : ℚ) ≤
          ((61 * num / (100 * ∏ j ∈ Icc 1 a, (2 * j + 1)) : ℕ) : ℚ) := by
        have := (Int.cast_le (R := ℚ)).2 h5
        rwa [Int.cast_natCast] at this
      refine h6.trans (Nat.cast_div_le.trans (le_of_eq ?_))
      rw [cQ, ← hnum, Nat.cast_mul, Nat.cast_mul]
      push_cast
      ring
    · have hb1 : 1 ≤ b := by omega
      have hsub : (a - 1) * (b - 2) - 1 ≤ (a - 1) * (b - 1) - 1 :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) 1
      have hT1 := hT.trunc hw hsub
      have hnum' : num * (2 * b + 1) / (2 * b + 2 * a - 1) =
          ∏ j ∈ Ico 1 a, (2 * (b - 1) + 1 + 2 * j) := by
        refine Nat.div_eq_of_eq_mul_left (by omega) ?_
        have e1 : ∏ j ∈ Ico 1 a, (2 * (b - 1) + 1 + 2 * j) =
            ∏ j ∈ range (a - 1), (2 * b + 1 + 2 * j) := by
          rw [prod_Ico_eq_prod_range]
          exact prod_congr rfl fun j _ => by omega
        have e2 : ∏ j ∈ Ico 1 a, (2 * b + 1 + 2 * j) =
            ∏ j ∈ range (a - 1), (2 * b + 1 + 2 * (j + 1)) := by
          rw [prod_Ico_eq_prod_range]
          exact prod_congr rfl fun j _ => by omega
        have h4 := prod_range_succ' (fun j => 2 * b + 1 + 2 * j) (a - 1)
        rw [prod_range_succ, mul_zero, add_zero] at h4
        rw [hnum, e1, e2, ← h4, show 2 * b + 2 * a - 1 = 2 * b + 1 + 2 * (a - 1) by omega]
      cases n with
      | zero => omega
      | succ n =>
        have h4 := h3
        rw [descend, Bool.and_eq_true] at h4
        have hT2 := hT1.ratioStep hw (by omega) (P_pred_right (by omega) hb1) (hsub.trans hN) h4.1
        rw [show b - 2 = b - 1 - 1 by omega] at hT2 h3
        exact ih ((Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) 1).trans hN)
          (by omega) hnum' h3 hT2 b' hb3 (by omega) (by omega) hab

/-- **Soundness of the check.** -/
theorem lowerHalf_of_check {w a b n : ℕ} (h : checkRange w a b n = true) (hw : 2 ≤ w) (ha : 2 ≤ a)
    (hnb : n ≤ b) (h3 : 3 ≤ (a - 1) * (b - 1)) :
    ∀ b', 3 ≤ b' → b' ≤ b → b < b' + n → 3 ≤ (a - 1) * (b' - 1) → LowerHalf a b' := by
  rw [checkRange, Bool.and_eq_true] at h
  have hP : P 1 b * (1 - X ^ 3) = 1 := by
    have := one_sub_mul_geom (m := 3) (by omega)
    rw [mul_comm] at this
    simpa [P] using this
  have h1 := (enc_one (w := w) (L := (a - 1) * (b - 1) - 1) hw (by omega)).divStep (by omega)
    (by omega) hP le_rfl h.1
  obtain ⟨T, hT, h2⟩ := raise_sound (by omega) 1 le_rfl h.2 (by rwa [one_mul])
  rw [one_mul, show 1 + (a - 1) = a by omega] at hT
  refine descend_sound (by omega) ha le_rfl hnb rfl ?_ hT
  convert h2 using 2
  · rw [prodBelow_eq, ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    exact prod_congr rfl fun j _ => by ring
  · rw [prodBelow_eq, prod_Ico_eq_prod_range]
    exact prod_congr rfl fun j _ => by ring

/-- The lower half and the bound for the residues give all coefficients. -/
theorem nonneg_of_lowerHalf {a b : ℕ} (ha : 16 ≤ a) (hab : a ≤ b) (h : LowerHalf a b) :
    Nonneg (P a b) := by
  have h2 : 2 ≤ (a - 1) * (b - 1) :=
    le_trans (by norm_num) (Nat.mul_le_mul (show 15 ≤ a - 1 by omega) (show 15 ≤ b - 1 by omega))
  refine nonneg_of_lower_half (by omega) (by omega) h2 (L := 0.61 * cQ a b) ?_
    (fun m hm => (h m hm).1) fun m hm => ?_
  · have := phi_le ha hab
    linarith
  · have := (Rat.cast_le (K := ℝ)).2 (h m hm).2
    push_cast at this
    exact this

end BBKQProductMonotonicity
