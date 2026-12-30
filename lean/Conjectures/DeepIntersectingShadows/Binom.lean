import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Binomial coefficients with integer lower index
-/

namespace DeepIntersectingShadows

/-- The binomial coefficient, zero for a negative lower index. -/
def ch (N : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then (N.choose j.toNat : ℤ) else 0

@[simp] lemma ch_natCast (N j : ℕ) : ch N (j : ℤ) = N.choose j := by simp [ch]

lemma ch_of_neg (N : ℕ) {j : ℤ} (h : j < 0) : ch N j = 0 := by rw [ch, ite_eq_right (by omega)]

lemma ch_of_gt {N : ℕ} {j : ℤ} (h : (N : ℤ) < j) : ch N j = 0 := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (a := j) (by omega)
  rw [ch_natCast, Nat.choose_eq_zero_of_lt (by omega)]; rfl

lemma ch_nonneg (N : ℕ) (j : ℤ) : 0 ≤ ch N j := by rw [ch]; split_ifs <;> positivity

lemma ch_pos {N : ℕ} {j : ℤ} (h0 : 0 ≤ j) (h1 : j ≤ N) : 0 < ch N j := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [ch_natCast]
  exact_mod_cast Nat.choose_pos (by omega)

lemma ch_succ (N : ℕ) (j : ℤ) : ch (N + 1) j = ch N j + ch N (j - 1) := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [ch_of_neg _ h, ch_of_neg _ h, ch_of_neg _ (by omega)]; rfl
  · simp [ch]
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = (i + 1 : ℕ) := ⟨(j - 1).toNat, by omega⟩
    rw [show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℕ) by push_cast; ring]
    simp only [ch_natCast]
    rw [Nat.choose_succ_succ]; push_cast; ring

lemma ch_symm (N : ℕ) (j : ℤ) : ch N (N - j) = ch N j := by
  rcases lt_or_ge j 0 with h | h
  · rw [ch_of_neg _ h, ch_of_gt (by omega)]
  rcases lt_or_ge (N : ℤ) j with h' | h'
  · rw [ch_of_gt h', ch_of_neg _ (by omega)]
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [show (N : ℤ) - (i : ℕ) = ((N - i : ℕ) : ℤ) by omega]
  simp only [ch_natCast]
  rw [Nat.choose_symm (by omega)]

lemma ch_symm' {N : ℕ} {i j : ℤ} (h : i + j = N) : ch N i = ch N j := by
  rw [← ch_symm N j]; congr 1; omega

/-- The ratio of consecutive binomial coefficients. -/
lemma ch_mul (N : ℕ) (j : ℤ) : j * ch N j = (N - j + 1) * ch N (j - 1) := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [ch_of_neg _ h, ch_of_neg _ (by omega)]; ring
  · rw [ch_of_neg _ (by omega : (0 : ℤ) - 1 < 0)]; ring
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = (i + 1 : ℕ) := ⟨(j - 1).toNat, by omega⟩
  rw [show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℕ) by push_cast; ring]
  simp only [ch_natCast]
  rcases lt_or_ge N i with h' | h'
  · rw [Nat.choose_eq_zero_of_lt h', Nat.choose_eq_zero_of_lt (by omega)]; simp
  have := Nat.choose_succ_right_eq N i
  have h2 : ((N.choose (i + 1) * (i + 1) : ℕ) : ℤ) = (N.choose i * (N - i) : ℕ) := by rw [this]
  push_cast [Nat.cast_sub h'] at h2 ⊢
  linarith

/-- Log-concavity. -/
lemma ch_logconcave (N : ℕ) {x y : ℤ} (h : x ≤ y + 1) :
    ch N (x - 1) * ch N (y + 1) ≤ ch N x * ch N y := by
  have hnn := mul_nonneg (ch_nonneg N x) (ch_nonneg N y)
  rcases lt_or_ge (x - 1) 0 with h1 | h1
  · rw [ch_of_neg _ h1]; simpa using hnn
  rcases lt_or_ge (N : ℤ) (y + 1) with h2 | h2
  · rw [ch_of_gt h2]; simpa using hnn
  have e1 := ch_mul N x
  have e2 := ch_mul N (y + 1)
  rw [show y + 1 - 1 = y by ring] at e2
  have hp : 0 < x * (y + 1) := by apply mul_pos <;> omega
  refine le_of_mul_le_mul_left ?_ hp
  have h3 : x * (y + 1) * (ch N x * ch N y) - x * (y + 1) * (ch N (x - 1) * ch N (y + 1))
      = ((N + 1) * (y + 1 - x)) * (ch N (x - 1) * ch N y) := by
    linear_combination (y + 1) * ch N y * e1 - x * ch N (x - 1) * e2
  have h4 : 0 ≤ ((N + 1) * (y + 1 - x)) * (ch N (x - 1) * ch N y) := by
    apply mul_nonneg
    · apply mul_nonneg <;> omega
    · exact mul_nonneg (ch_nonneg _ _) (ch_nonneg _ _)
  linarith

lemma ch_mono_step {N : ℕ} {j : ℤ} (h : 2 * j ≤ N + 1) : ch N (j - 1) ≤ ch N j := by
  rcases lt_or_ge (j - 1) 0 with h1 | h1
  · rw [ch_of_neg _ h1]; exact ch_nonneg _ _
  have e := ch_mul N j
  have hj : 0 < j := by omega
  have h2 := ch_nonneg N (j - 1)
  refine le_of_mul_le_mul_left ?_ hj
  rw [e]
  exact mul_le_mul_of_nonneg_right (by omega) h2

lemma ch_anti_step {N : ℕ} {j : ℤ} (h : (N : ℤ) ≤ 2 * j + 1) : ch N (j + 1) ≤ ch N j := by
  rw [← ch_symm N (j + 1), ← ch_symm N j]
  have := ch_mono_step (N := N) (j := N - j) (by omega)
  rwa [show (N : ℤ) - j - 1 = N - (j + 1) by ring] at this

lemma ch_anti_of_mid {N : ℕ} {i j : ℤ} (hij : i ≤ j) (h : (N : ℤ) ≤ 2 * i + 1) :
    ch N j ≤ ch N i := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + d := ⟨(j - i).toNat, by omega⟩
  clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ ih
    rw [show i + ((d + 1 : ℕ) : ℤ) = i + d + 1 by push_cast; ring]
    exact ch_anti_step (by omega)

/-- Moving away from the middle does not increase a binomial coefficient. -/
lemma ch_anti {N : ℕ} {i j : ℤ} (hij : i ≤ j) (h : (N : ℤ) ≤ i + j) : ch N j ≤ ch N i := by
  by_cases h' : (N : ℤ) ≤ 2 * i + 1
  · exact ch_anti_of_mid hij h'
  · rw [← ch_symm N i]
    exact ch_anti_of_mid (by omega) (by omega)

end DeepIntersectingShadows
