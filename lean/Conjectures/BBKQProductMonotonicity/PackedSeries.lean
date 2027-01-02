import Conjectures.BBKQProductMonotonicity.Programs
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Packed arithmetic with power series

The first `L` coefficients of a power series with small nonnegative integer coefficients are stored
as the digits of one natural number in base `2 ^ w`. Multiplication by `(1 - X ^ e) / (1 - X ^ d)`
then takes a few shifts and additions, which the kernel carries out with big-number arithmetic
(the functions in `Programs.lean`).
The result is certified by its digits: if the top bit of every digit is zero, then the digits are
the coefficients of the new series. No bound for the coefficients is needed in advance.
-/

namespace BBKQProductMonotonicity

open Finset PowerSeries

/-! ### Digits -/

theorem digits_unique {B L : ℕ} {f g : ℕ → ℕ} (hf : ∀ m < L, f m < B) (hg : ∀ m < L, g m < B)
    (h : ∑ m ∈ range L, f m * B ^ m = ∑ m ∈ range L, g m * B ^ m) : ∀ m < L, f m = g m := by
  induction L generalizing f g with
  | zero => intro m hm; omega
  | succ L ih =>
    have hB : 0 < B := (Nat.zero_le _).trans_lt (hf 0 (by omega))
    rw [sum_range_succ', sum_range_succ'] at h
    have e : ∀ f : ℕ → ℕ, ∑ m ∈ range L, f (m + 1) * B ^ (m + 1) =
        B * ∑ m ∈ range L, f (m + 1) * B ^ m := fun f => by
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
    rw [e, e, pow_zero, mul_one, mul_one] at h
    have h0 : f 0 = g 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hf 0 (by omega)),
        Nat.mod_eq_of_lt (hg 0 (by omega))] using this
    have h1 : ∑ m ∈ range L, f (m + 1) * B ^ m = ∑ m ∈ range L, g (m + 1) * B ^ m := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_right_cancel h)
    intro m hm
    cases m with
    | zero => exact h0
    | succ m => exact ih (fun m hm => hf _ (by omega)) (fun m hm => hg _ (by omega)) h1 m (by omega)

theorem sum_digits_lt {B L : ℕ} {f : ℕ → ℕ} (hf : ∀ m < L, f m < B) :
    ∑ m ∈ range L, f m * B ^ m < B ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih fun m hm => hf m (by omega)
    have h2 : (f L + 1) * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right _ (hf L (by omega))
    linarith

theorem exists_digits {B L T : ℕ} (hB : 0 < B) (hT : T < B ^ L) :
    ∃ f : ℕ → ℕ, (∀ m, f m < B) ∧ T = ∑ m ∈ range L, f m * B ^ m := by
  induction L generalizing T with
  | zero => exact ⟨fun _ => 0, fun _ => hB, by simpa using hT⟩
  | succ L ih =>
    obtain ⟨f, hf, h⟩ := ih (T := T / B) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hT))
    refine ⟨fun m => if m = 0 then T % B else f (m - 1), fun m => ?_, ?_⟩
    · dsimp only
      split_ifs
      exacts [Nat.mod_lt _ hB, hf _]
    · rw [sum_range_succ']
      have : ∑ m ∈ range L, f m * B ^ (m + 1) = B * ∑ m ∈ range L, f m * B ^ m := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by ring
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, ite_true,
        pow_zero, mul_one]
      rw [this, ← h, Nat.div_add_mod]

/-- The digits of a number given by its digits. -/
theorem div_mod_digit {B L : ℕ} {f : ℕ → ℕ} (hf : ∀ m < L, f m < B) {m : ℕ} (hm : m < L) :
    (∑ m ∈ range L, f m * B ^ m) / B ^ m % B = f m := by
  induction m generalizing L f with
  | zero =>
    obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
    rw [sum_range_succ', pow_zero, Nat.div_one, Nat.mul_one, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_sum fun m _ => ⟨f (m + 1) * B ^ m, by ring⟩), zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt (hf 0 hm)]
  | succ m ih =>
    obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
    have hB : 0 < B := (Nat.zero_le _).trans_lt (hf 0 (by omega))
    have e : ∑ m ∈ range L, f (m + 1) * B ^ (m + 1) = B * ∑ m ∈ range L, f (m + 1) * B ^ m := by
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
    rw [sum_range_succ', e, pow_zero, mul_one, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div hB, Nat.div_eq_of_lt (hf 0 (by omega)), add_zero]
    exact ih (f := fun m => f (m + 1)) (fun m hm => hf _ (by omega)) (by omega)

theorem ones_eq {w : ℕ} (hw : 1 ≤ w) (L : ℕ) : ones w L = ∑ m ∈ range L, (2 ^ w) ^ m := by
  rw [ones, Nat.geomSum_eq (Nat.pow_le_pow_right two_pos hw), ← pow_mul]

theorem testBit_digit {w : ℕ} (hw : 1 ≤ w) {L : ℕ} {f : ℕ → ℕ} (hf : ∀ m < L, f m < 2 ^ w) {m : ℕ}
    (hm : m < L) : (∑ m ∈ range L, f m * (2 ^ w) ^ m).testBit (w * m + (w - 1)) =
      (f m).testBit (w - 1) := by
  conv_rhs => rw [← div_mod_digit hf hm]
  rw [Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow, add_comm]
  simp [show w - 1 < w by omega]

theorem digit_small_iff {w x : ℕ} (hw : 1 ≤ w) (hx : x < 2 ^ w) :
    x.testBit (w - 1) = false → x < 2 ^ (w - 1) := by
  intro h
  by_contra hlt
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
  have h1 : 1 ≤ x / 2 ^ (w - 1) := (Nat.one_le_div_iff (by positivity)).2 (not_lt.1 hlt)
  have h2 : x / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by
    rwa [← pow_succ, show w - 1 + 1 = w by omega])
  omega

theorem small_digits {w : ℕ} (hw : 1 ≤ w) {N L : ℕ} (hL : L ≤ N) {f : ℕ → ℕ}
    (hf : ∀ m < L, f m < 2 ^ w)
    (h : small (tops w N) (∑ m ∈ range L, f m * (2 ^ w) ^ m) = true) :
    ∀ m < L, f m < 2 ^ (w - 1) := by
  intro m hm
  refine digit_small_iff hw (hf m hm) ?_
  have h0 := Nat.eq_of_beq_eq_true h
  have h1 : tops w N = ∑ m ∈ range N, 2 ^ (w - 1) * (2 ^ w) ^ m := by
    rw [tops, ones_eq hw, ← mul_sum, mul_comm]
    exact Nat.shiftLeft_eq _ _
  have h2 : (tops w N).testBit (w * m + (w - 1)) = true := by
    rw [h1, testBit_digit hw (fun _ _ => Nat.pow_lt_pow_right (by norm_num) (by omega))
      (show m < N by omega), Nat.testBit_two_pow_self]
  have h3 := congrArg (fun x => Nat.testBit x (w * m + (w - 1))) h0
  simp only [Nat.zero_testBit] at h3
  have h4 : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  rw [h4, Nat.testBit_and, h2, Bool.and_true, testBit_digit hw hf hm] at h3
  exact h3

/-! ### Encoded series -/

/-- `T` stores the coefficients of `F` below `X ^ L`. -/
def Enc (w L T : ℕ) (F : ℤ⟦X⟧) : Prop :=
  ∃ f : ℕ → ℕ, (∀ m < L, f m < 2 ^ (w - 1) ∧ coeff m F = f m) ∧
    T = ∑ m ∈ range L, f m * (2 ^ w) ^ m

theorem Enc.nonneg {w L T : ℕ} {F : ℤ⟦X⟧} (h : Enc w L T F) {m : ℕ} (hm : m < L) :
    0 ≤ coeff m F := by
  obtain ⟨f, hf, _⟩ := h
  rw [(hf m hm).2]
  positivity

theorem pow_half_lt {w : ℕ} (hw : 1 ≤ w) : 2 ^ (w - 1) < 2 ^ w :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem pow_half_add {w : ℕ} (hw : 1 ≤ w) : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
  rw [← two_mul, ← pow_succ', show w - 1 + 1 = w by omega]

theorem Enc.trunc {w L L' T : ℕ} {F : ℤ⟦X⟧} (hw : 1 ≤ w) (h : Enc w L T F) (hL : L' ≤ L) :
    Enc w L' (Nat.mod T (Nat.pow 2 (w * L'))) F := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨f, fun m hm => hf m (by omega), ?_⟩
  have h1 : ∀ m < L', f m < 2 ^ w := fun m hm => (hf m (by omega)).1.trans (pow_half_lt hw)
  have h2 := sum_digits_lt h1
  change _ % 2 ^ (w * L') = _
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le L') hL, ← range_eq_Ico, pow_mul,
    add_comm, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_sum fun m hm => ?_), zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt h2]
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (mem_Ico.1 hm).1) _

/-- An upper bound for the coefficients from a second test. -/
theorem Enc.le_of_small {w L N T K : ℕ} {F : ℤ⟦X⟧} (hw : 1 ≤ w) (h : Enc w L T F) (hL : L ≤ N)
    (hK : K ≤ 2 ^ (w - 1))
    (hs : small (tops w N) (Nat.add T (Nat.mul K (ones w N))) = true) {m : ℕ} (hm : m < L) :
    coeff m F + K < 2 ^ (w - 1) := by
  obtain ⟨f, hf, rfl⟩ := h
  have hp := pow_half_add hw
  have h1 : Nat.add (∑ m ∈ range L, f m * (2 ^ w) ^ m) (Nat.mul K (ones w N)) =
      ∑ m ∈ range N, ((if m < L then f m else 0) + K) * (2 ^ w) ^ m := by
    change _ + K * ones w N = _
    rw [ones_eq hw, mul_sum]
    simp only [add_mul, ite_mul, zero_mul, sum_add_distrib]
    congr 1
    rw [← sum_filter]
    congr 1
    ext m
    simp only [mem_range, mem_filter]
    omega
  rw [h1] at hs
  have h2 := small_digits hw le_rfl (fun m _ => ?_) hs m (by omega)
  · rw [ite_eq_left hm] at h2
    rw [(hf m hm).2]
    exact_mod_cast h2
  · split_ifs with h
    · have := (hf m h).1
      omega
    · have : 0 < 2 ^ (w - 1) := by positivity
      omega

/-! ### Soundness of one step -/

theorem shift_mod (B L e T : ℕ) :
    (((T % B ^ (L - e)) * B ^ e : ℕ) : ℤ) ≡ T * (B : ℤ) ^ e [ZMOD (B : ℤ) ^ L] := by
  rcases Nat.lt_or_ge L e with h | h
  · rw [Nat.sub_eq_zero_of_le h.le, pow_zero, Nat.mod_one, zero_mul]
    exact (Int.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left (pow_dvd_pow _ h.le) _)).symm
  · have h1 := Nat.div_add_mod T (B ^ (L - e))
    refine Int.modEq_iff_dvd.2 ⟨(T / B ^ (L - e) : ℕ), ?_⟩
    have h2 : (B : ℤ) ^ L = B ^ (L - e) * B ^ e := by rw [← pow_add, Nat.sub_add_cancel h]
    have h3 : (T : ℤ) = B ^ (L - e) * (T / B ^ (L - e) : ℕ) + (T % B ^ (L - e) : ℕ) := by
      exact_mod_cast h1.symm
    rw [h2]
    push_cast at h3 ⊢
    linear_combination (B : ℤ) ^ e * h3

theorem geomStep_modEq (w L k d S : ℕ) :
    ∃ Q : ℤ, Q * (1 - ((2 ^ w : ℕ) : ℤ) ^ d) = 1 - ((2 ^ w : ℕ) : ℤ) ^ (d * 2 ^ k) ∧
      (geomStep w L k d S : ℤ) ≡ S * Q [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] := by
  induction k generalizing d S with
  | zero => exact ⟨1, by simp, by simp [geomStep, Int.ModEq.refl]⟩
  | succ k ih =>
    rw [geomStep]
    set S' := Nat.add S (Nat.shiftLeft (Nat.mod S (Nat.pow 2 (w * (L - d)))) (w * d)) with hS
    obtain ⟨Q, hQ, h⟩ := ih (2 * d) S'
    have h1 : (S' : ℤ) ≡ S * (1 + ((2 ^ w : ℕ) : ℤ) ^ d) [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] := by
      have h2 : S' = S + (S % (2 ^ w) ^ (L - d)) * (2 ^ w) ^ d := by
        rw [hS, ← pow_mul, ← pow_mul, ← Nat.shiftLeft_eq]
        rfl
      have h3 := shift_mod (2 ^ w) L d S
      rw [h2, mul_add, mul_one, Nat.cast_add]
      exact h3.add_left _
    refine ⟨(1 + ((2 ^ w : ℕ) : ℤ) ^ d) * Q, ?_, ?_⟩
    · rw [show d * 2 ^ (k + 1) = 2 * d * 2 ^ k by ring, ← hQ]
      ring
    · rw [← mul_assoc]
      exact h.trans (h1.mul_right _)

theorem divStep_modEq {w L d : ℕ} (hd : 0 < d) (S : ℕ) :
    (divStep w L d S : ℤ) * (1 - ((2 ^ w : ℕ) : ℤ) ^ d) ≡ S [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] := by
  obtain ⟨Q, hQ, h⟩ := geomStep_modEq w L (Nat.log2 (L / d) + 1) d S
  have h1 : (divStep w L d S : ℤ) ≡ S * Q [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] := by
    refine Int.ModEq.trans ?_ h
    have : divStep w L d S = geomStep w L (Nat.log2 (L / d) + 1) d S % (2 ^ w) ^ L := by
      rw [← pow_mul]
      rfl
    rw [this, Int.natCast_mod, Nat.cast_pow]
    exact Int.mod_modEq _ _
  refine (h1.mul_right _).trans ?_
  rw [mul_assoc, hQ, mul_sub, mul_one]
  have h2 : L ≤ d * 2 ^ (Nat.log2 (L / d) + 1) := by
    have h3 : L / d < 2 ^ (Nat.log2 (L / d) + 1) := Nat.lt_log2_self
    exact ((Nat.div_lt_iff_lt_mul hd).1 h3).le.trans (le_of_eq (mul_comm _ _))
  have h4 : (S : ℤ) * ((2 ^ w : ℕ) : ℤ) ^ (d * 2 ^ (Nat.log2 (L / d) + 1)) ≡ 0
      [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] :=
    Int.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left (pow_dvd_pow _ h2) _)
  simpa using h4.sub_left (S : ℤ)

theorem divStep_lt (w L d S : ℕ) : divStep w L d S < (2 ^ w) ^ L := by
  rw [← pow_mul]
  exact Nat.mod_lt _ (Nat.pow_pos two_pos)

theorem numerator_modEq (w L e T : ℕ) :
    ((Nat.sub (Nat.add T (Nat.pow 2 (w * L)))
      (Nat.shiftLeft (Nat.mod T (Nat.pow 2 (w * (L - e)))) (w * e)) : ℕ) : ℤ) ≡
      T * (1 - ((2 ^ w : ℕ) : ℤ) ^ e) [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] := by
  have h1 : Nat.sub (Nat.add T (Nat.pow 2 (w * L)))
      (Nat.shiftLeft (Nat.mod T (Nat.pow 2 (w * (L - e)))) (w * e)) =
      T + (2 ^ w) ^ L - (T % (2 ^ w) ^ (L - e)) * (2 ^ w) ^ e := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← Nat.shiftLeft_eq]
    rfl
  have h2 : (T % (2 ^ w) ^ (L - e)) * (2 ^ w) ^ e ≤ T + (2 ^ w) ^ L := by
    rcases Nat.lt_or_ge L e with h | h
    · rw [Nat.sub_eq_zero_of_le h.le, pow_zero, Nat.mod_one, zero_mul]
      exact Nat.zero_le _
    · have h3 : (T % (2 ^ w) ^ (L - e)) * (2 ^ w) ^ e ≤ (2 ^ w) ^ (L - e) * (2 ^ w) ^ e :=
        Nat.mul_le_mul_right _ (Nat.mod_lt _ (by positivity)).le
      rw [← pow_add, Nat.sub_add_cancel h] at h3
      omega
  rw [h1, Nat.cast_sub h2, mul_sub, mul_one, Nat.cast_add]
  refine Int.ModEq.sub ?_ (shift_mod _ _ _ _)
  rw [Nat.cast_pow]
  simp

theorem ratioStep_modEq {w L e d : ℕ} (hd : 0 < d) (T : ℕ) :
    (ratioStep w L e d T : ℤ) * (1 - ((2 ^ w : ℕ) : ℤ) ^ d) ≡
      T * (1 - ((2 ^ w : ℕ) : ℤ) ^ e) [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] :=
  (divStep_modEq hd _).trans (numerator_modEq w L e T)

theorem ratioMul_lt (w L e d T : ℕ) : ratioMul w L e d T < (2 ^ w) ^ L := by
  rw [← pow_mul]
  exact Nat.mod_lt _ (Nat.pow_pos two_pos)

theorem ratioMul_modEq {w L e d : ℕ} (hw : 1 ≤ w) (hd : 0 < d) (T : ℕ) :
    (ratioMul w L e d T : ℤ) * (1 - ((2 ^ w : ℕ) : ℤ) ^ d) ≡
      T * (1 - ((2 ^ w : ℕ) : ℤ) ^ e) [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] := by
  set U := Nat.sub (Nat.add T (Nat.pow 2 (w * L)))
    (Nat.shiftLeft (Nat.mod T (Nat.pow 2 (w * (L - e)))) (w * e)) with hU
  have h1 : ratioMul w L e d T = (U % (2 ^ w) ^ L * ones (w * d) (L / d + 1)) % (2 ^ w) ^ L := by
    rw [← pow_mul]
    rfl
  have h2 : (ones (w * d) (L / d + 1) : ℤ) * (1 - ((2 ^ w : ℕ) : ℤ) ^ d) =
      1 - ((2 ^ w : ℕ) : ℤ) ^ (d * (L / d + 1)) := by
    rw [ones_eq (Nat.mul_pos hw hd), pow_mul (2 : ℕ) w d, Nat.cast_sum]
    simp only [Nat.cast_pow]
    rw [pow_mul _ d, ← neg_inj, ← mul_neg, neg_sub, neg_sub]
    exact geom_sum_mul _ _
  have h3 : (ratioMul w L e d T : ℤ) ≡ U * ones (w * d) (L / d + 1)
      [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] := by
    rw [h1, Int.natCast_mod, Nat.cast_mul, Int.natCast_mod, Nat.cast_pow]
    exact (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).mul_right _)
  refine (h3.mul_right _).trans (Int.ModEq.trans ?_ (numerator_modEq w L e T))
  rw [mul_assoc, h2, mul_sub, mul_one, ← hU]
  have h4 : L ≤ d * (L / d + 1) := by
    have h5 := Nat.div_add_mod L d
    have h6 := Nat.mod_lt L hd
    rw [mul_add, mul_one]
    omega
  have h5 : (U : ℤ) * ((2 ^ w : ℕ) : ℤ) ^ (d * (L / d + 1)) ≡ 0 [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] :=
    Int.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left (pow_dvd_pow _ h4) _)
  simpa using h5.sub_left (U : ℤ)

/-- The digits of a shifted number. -/
theorem shift_digits (B L e : ℕ) (f : ℕ → ℕ) :
    ((∑ m ∈ range L, (if e ≤ m then f (m - e) else 0) * B ^ m : ℕ) : ℤ) ≡
      (∑ m ∈ range L, f m * B ^ m : ℕ) * (B : ℤ) ^ e [ZMOD (B : ℤ) ^ L] := by
  rcases Nat.lt_or_ge L e with h | h
  · rw [sum_eq_zero fun m hm => ?_]
    · exact (Int.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left (pow_dvd_pow _ h.le) _)).symm
    · rw [mem_range] at hm
      rw [ite_eq_right (by omega), zero_mul]
  · have h1 : ∑ m ∈ range L, (if e ≤ m then f (m - e) else 0) * B ^ m =
        (∑ m ∈ range (L - e), f m * B ^ m) * B ^ e := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le e) h, sum_eq_zero, zero_add,
        sum_Ico_eq_sum_range, sum_mul]
      · refine sum_congr rfl fun m _ => ?_
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
        ring
      · intro m hm
        rw [mem_Ico] at hm
        rw [ite_eq_right (by omega), zero_mul]
    have h2 : ∑ m ∈ range L, f m * B ^ m = (∑ m ∈ range (L - e), f m * B ^ m) +
        (∑ m ∈ range e, f (L - e + m) * B ^ m) * B ^ (L - e) := by
      conv_lhs => rw [show L = L - e + e by omega, sum_range_add]
      rw [sum_mul]
      congr 1
      exact sum_congr rfl fun m _ => by ring
    rw [h1, h2]
    refine Int.modEq_iff_dvd.2 ⟨(∑ m ∈ range e, f (L - e + m) * B ^ m : ℕ), ?_⟩
    have h3 : (B : ℤ) ^ L = B ^ (L - e) * B ^ e := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [h3]
    push_cast
    ring

/-- **Soundness of a step**: if the digits of the result are small, it stores the coefficients of
`F (1 - X ^ e) / (1 - X ^ d)`. -/
theorem Enc.of_modEq {w L e d T T' N : ℕ} {F G : ℤ⟦X⟧} (hw : 1 ≤ w) (hd : 0 < d)
    (h : Enc w L T F) (hG : G * (1 - X ^ d) = F * (1 - X ^ e)) (hlt : T' < (2 ^ w) ^ L)
    (hmod : (T' : ℤ) * (1 - ((2 ^ w : ℕ) : ℤ) ^ d) ≡ T * (1 - ((2 ^ w : ℕ) : ℤ) ^ e)
      [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L]) (hLN : L ≤ N) (hs : small (tops w N) T' = true) :
    Enc w L T' G := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨g, hg, rfl⟩ := exists_digits (B := 2 ^ w) (by positivity) hlt
  have hg' := small_digits hw hLN (fun m _ => hg m) hs
  have hp := pow_half_add hw
  have hp0 : 0 < 2 ^ (w - 1) := by positivity
  have key : ∀ m < L, g m + (if e ≤ m then f (m - e) else 0) =
      f m + (if d ≤ m then g (m - d) else 0) := by
    have b1 : ∀ m < L, g m + (if e ≤ m then f (m - e) else 0) < 2 ^ w := fun m hm => by
      have h1 := hg' m hm
      split_ifs with h
      · have := (hf (m - e) (by omega)).1
        omega
      · omega
    have b2 : ∀ m < L, f m + (if d ≤ m then g (m - d) else 0) < 2 ^ w := fun m hm => by
      have h1 := (hf m hm).1
      split_ifs with h
      · have := hg' (m - d) (by omega)
        omega
      · omega
    refine digits_unique b1 b2 ?_
    have h1 := shift_digits (2 ^ w) L e f
    have h2 := shift_digits (2 ^ w) L d g
    have c1 := sum_digits_lt b1
    have c2 := sum_digits_lt b2
    refine Nat.ModEq.eq_of_lt_of_lt (m := (2 ^ w) ^ L) ?_ c1 c2
    rw [← Int.natCast_modEq_iff]
    simp only [add_mul, sum_add_distrib]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow]
    have h3 := (hmod.add (h1.add h2.symm)).sub_right 0
    have h4 := h1.add_left ((∑ m ∈ range L, g m * (2 ^ w) ^ m : ℕ) : ℤ)
    have h5 := h2.add_left ((∑ m ∈ range L, f m * (2 ^ w) ^ m : ℕ) : ℤ)
    refine h4.trans (Int.ModEq.trans ?_ h5.symm)
    have h6 := hmod.add_right (((∑ m ∈ range L, f m * (2 ^ w) ^ m : ℕ) : ℤ) *
      ((2 ^ w : ℕ) : ℤ) ^ e + ((∑ m ∈ range L, g m * (2 ^ w) ^ m : ℕ) : ℤ) *
      ((2 ^ w : ℕ) : ℤ) ^ d)
    convert h6 using 1 <;> ring
  refine ⟨g, fun m hm => ⟨hg' m hm, ?_⟩, rfl⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := congrArg (coeff m) hG
    rw [mul_sub, mul_sub, mul_one, mul_one, map_sub, map_sub, coeff_mul_X_pow',
      coeff_mul_X_pow'] at h1
    have h2 := key m hm
    have h3 := (hf m hm).2
    split_ifs at h1 h2 with h4 h5 h5
    · rw [ih (m - d) (by omega) (by omega), (hf (m - e) (by omega)).2] at h1
      have : (g m : ℤ) + f (m - e) = f m + g (m - d) := by exact_mod_cast h2
      linarith
    · rw [ih (m - d) (by omega) (by omega)] at h1
      have : (g m : ℤ) + 0 = f m + g (m - d) := by exact_mod_cast h2
      linarith
    · rw [(hf (m - e) (by omega)).2] at h1
      have : (g m : ℤ) + f (m - e) = f m + 0 := by exact_mod_cast h2
      linarith
    · have : (g m : ℤ) + 0 = f m + 0 := by exact_mod_cast h2
      linarith

theorem Enc.ratioStep {w L e d T N : ℕ} {F G : ℤ⟦X⟧} (hw : 1 ≤ w) (hd : 0 < d)
    (h : Enc w L T F) (hG : G * (1 - X ^ d) = F * (1 - X ^ e)) (hLN : L ≤ N)
    (hs : small (tops w N) (ratioStep w L e d T) = true) : Enc w L (ratioStep w L e d T) G :=
  h.of_modEq hw hd hG (divStep_lt _ _ _ _) (ratioStep_modEq hd T) hLN hs

theorem Enc.ratioMul {w L e d T N : ℕ} {F G : ℤ⟦X⟧} (hw : 1 ≤ w) (hd : 0 < d)
    (h : Enc w L T F) (hG : G * (1 - X ^ d) = F * (1 - X ^ e)) (hLN : L ≤ N)
    (hs : small (tops w N) (ratioMul w L e d T) = true) : Enc w L (ratioMul w L e d T) G :=
  h.of_modEq hw hd hG (ratioMul_lt _ _ _ _ _) (ratioMul_modEq hw hd T) hLN hs

/-- Division by `1 - X ^ d`. -/
theorem Enc.divStep {w L d T N : ℕ} {F G : ℤ⟦X⟧} (hw : 1 ≤ w) (hd : 0 < d)
    (h : Enc w L T F) (hG : G * (1 - X ^ d) = F) (hLN : L ≤ N)
    (hs : small (tops w N) (divStep w L d T) = true) : Enc w L (divStep w L d T) G := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨fun _ => 0, fun m hm => absurd hm (Nat.not_lt_zero m), by
      have := divStep_lt w 0 d T
      rw [pow_zero, Nat.lt_one_iff] at this
      rw [this]
      rfl⟩
  have hinv : (1 - X ^ L : ℤ⟦X⟧) * invOfUnit (1 - X ^ L) 1 = 1 :=
    mul_invOfUnit _ _ (by simp [hL.ne'])
  set F' := F * invOfUnit (1 - X ^ L) 1 with hF'
  have h1 : F' * (1 - X ^ L) = F := by rw [hF', mul_assoc, mul_comm (invOfUnit _ _), hinv, mul_one]
  have h2 : Enc w L T F' := by
    obtain ⟨f, hf, hT⟩ := h
    refine ⟨f, fun m hm => ⟨(hf m hm).1, ?_⟩, hT⟩
    have h3 := congrArg (coeff m) h1
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', ite_eq_right (by omega), sub_zero,
      (hf m hm).2] at h3
    exact h3
  refine h2.of_modEq (e := L) hw hd (by rw [hG, h1]) (divStep_lt _ _ _ _) ?_ hLN hs
  refine (divStep_modEq hd T).trans ?_
  rw [mul_sub, mul_one]
  have h3 : (T : ℤ) * ((2 ^ w : ℕ) : ℤ) ^ L ≡ 0 [ZMOD ((2 ^ w : ℕ) : ℤ) ^ L] :=
    Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)
  simpa using (h3.sub_left (T : ℤ)).symm

/-- The number `1` stores the series `1`. -/
theorem enc_one {w L : ℕ} (hw : 2 ≤ w) (hL : 1 ≤ L) : Enc w L 1 1 := by
  refine ⟨fun m => if m = 0 then 1 else 0, fun m _ => ⟨?_, ?_⟩, ?_⟩
  · have : 1 < 2 ^ (w - 1) := Nat.one_lt_two_pow (by omega)
    dsimp only
    split_ifs <;> omega
  · rw [coeff_one]
    split_ifs <;> simp_all
  · obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
    rw [sum_range_succ']
    simp

end BBKQProductMonotonicity
