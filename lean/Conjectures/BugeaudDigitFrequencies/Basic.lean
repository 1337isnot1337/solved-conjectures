import Conjectures.BugeaudDigitFrequencies.Folding
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.Real.Irrational

/-!
# Digits, digit counts and prefixes

Digits are Mathlib's `Real.digits`, computed from floors, so a base `b` rational gets the expansion
that does not end in an infinite string of `b - 1`. Positions are indexed from zero.
-/

namespace BugeaudDigitFrequencies

open Filter Topology Finset

/-- The number of occurrences of the digit `i` among the first `n` base-`b` digits of `x`. -/
noncomputable def digitCount (b : ℕ) [NeZero b] (x : ℝ) (i : Fin b) (n : ℕ) : ℕ :=
  #{j ∈ range n | Real.digits x b j = i}

/-- The points of `[0,1)` whose base-`b` digits have limiting frequencies `p`. -/
def freqSet (b : ℕ) [NeZero b] (p : Fin b → ℝ) : Set ℝ :=
  {x | x ∈ Set.Ico (0 : ℝ) 1 ∧
    ∀ i, Tendsto (fun n : ℕ => (digitCount b x i n : ℝ) / n) atTop (𝓝 (p i))}

/-- The badly approximable numbers, with a constant that can depend on the number. -/
def badSet : Set ℝ := {x | ∃ c : ℝ, 0 < c ∧ Bad c x}

/-- The entropy `-∑ pᵢ log pᵢ`, with natural logarithms and `0 log 0 = 0`. -/
noncomputable def entropy {b : ℕ} (p : Fin b → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

theorem Bad.irrational {c x : ℝ} (hc : 0 < c) (h : Bad c x) : Irrational x := by
  rintro ⟨r, rfl⟩
  have := h r.den r.pos r.num
  have e : (r.den : ℝ) * (r : ℝ) - r.num = 0 := by
    have : (r.den : ℚ) * r = r.num := Rat.den_mul_eq_num r
    rw [sub_eq_zero]; exact_mod_cast this
  rw [e, abs_zero, mul_zero] at this
  linarith

/-- The integer whose base-`b` digits are the first `n` terms of `f`. -/
def pref {b : ℕ} (f : ℕ → Fin b) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b * pref f n + f n

theorem pref_congr {b : ℕ} {f g : ℕ → Fin b} {n : ℕ} (h : ∀ i < n, f i = g i) :
    pref f n = pref g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pref, pref, ih fun i hi => h i (by omega), h n (by omega)]

theorem pref_lt {b : ℕ} (f : ℕ → Fin b) (n : ℕ) : pref f n < b ^ n := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have := (f n).isLt
    calc b * pref f n + f n < b * pref f n + b := by omega
      _ = b * (pref f n + 1) := by ring
      _ ≤ b * b ^ n := Nat.mul_le_mul_left _ ih
      _ = b ^ (n + 1) := by ring

theorem pref_inj {b : ℕ} {f g : ℕ → Fin b} {n : ℕ} (h : pref f n = pref g n) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hf := (f n).isLt
    have hg := (g n).isLt
    have h1 : (f n : ℕ) = g n := by
      have := congrArg (· % b) h
      simpa [pref, Nat.mul_add_mod, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hg] using this
    have h2 : pref f n = pref g n := by
      have : b * pref f n = b * pref g n := by rw [pref, pref, h1] at h; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact ih h2 i h'
    · exact Fin.ext h1

theorem pref_add {b : ℕ} (f : ℕ → Fin b) (m n : ℕ) :
    pref f (m + n) = pref f m * b ^ n + pref (fun i => f (m + i)) n := by
  induction n with
  | zero => simp [pref]
  | succ n ih => rw [← add_assoc, pref, ih, pref, pow_succ]; ring

theorem ofDigits_mul_pow {b : ℕ} (hb : 2 ≤ b) (f : ℕ → Fin b) (n : ℕ) :
    Real.ofDigits f * (b : ℝ) ^ n = pref f n + Real.ofDigits (fun i => f (i + n)) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  rw [Real.ofDigits_eq_sum_add_ofDigits f n, add_mul, mul_right_comm, inv_mul_cancel₀ (by positivity),
    one_mul]
  congr 1
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [sum_range_succ, add_mul, pow_succ, ← mul_assoc, ih, Real.ofDigitsTerm, pref]
    push_cast
    field_simp
    ring

theorem ofDigits_mem_box {b : ℕ} (hb : 2 ≤ b) (f : ℕ → Fin b) (n : ℕ) :
    (pref f n : ℝ) ≤ Real.ofDigits f * (b : ℝ) ^ n ∧
      Real.ofDigits f * (b : ℝ) ^ n ≤ pref f n + 1 := by
  rw [ofDigits_mul_pow hb]
  have h1 := Real.ofDigits_nonneg (fun i => f (i + n))
  have h2 := Real.ofDigits_le_one (fun i => f (i + n))
  constructor <;> linarith

theorem ofDigits_lt_one {b : ℕ} (hb : 2 ≤ b) (f : ℕ → Fin b) (h : ∃ i, (f i : ℕ) ≠ b - 1) :
    Real.ofDigits f < 1 := by
  obtain ⟨i, hi⟩ := h
  have hb' : 1 < b := hb
  rw [← Real.ofDigits_const_last_eq_one' hb']
  refine Summable.tsum_lt_tsum (i := i) (fun n => ?_) ?_ Real.summable_ofDigitsTerm
    Real.summable_ofDigitsTerm
  · have : ((f n : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : (f n : ℕ) ≤ b - 1)
    simp only [Real.ofDigitsTerm]; gcongr
  · have : ((f i : ℕ) : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : (f i : ℕ) < b - 1)
    simp only [Real.ofDigitsTerm]; gcongr

/-- A digit string that is not eventually `b - 1` is recovered by `Real.digits`. -/
theorem digits_ofDigits {b : ℕ} [NeZero b] (hb : 2 ≤ b) (f : ℕ → Fin b)
    (h : ∀ n, ∃ i, n ≤ i ∧ (f i : ℕ) ≠ b - 1) : Real.digits (Real.ofDigits f) b = f := by
  funext n
  have hfl : ⌊Real.ofDigits f * (b : ℝ) ^ (n + 1)⌋₊ = pref f (n + 1) := by
    rw [ofDigits_mul_pow hb]
    have h1 := Real.ofDigits_nonneg (fun i => f (i + (n + 1)))
    have h2 : Real.ofDigits (fun i => f (i + (n + 1))) < 1 := by
      refine ofDigits_lt_one hb _ ?_
      obtain ⟨i, hi, hi'⟩ := h (n + 1)
      exact ⟨i - (n + 1), by rwa [Nat.sub_add_cancel hi]⟩
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  apply Fin.ext
  rw [Real.digits, hfl, Fin.val_ofNat, pref, Nat.mul_add_mod, Nat.mod_eq_of_lt (f n).isLt]

/-- An eventually constant digit string gives a rational number. -/
theorem not_irrational_of_eventually_last {b : ℕ} (hb : 2 ≤ b) (f : ℕ → Fin b) {n : ℕ}
    (h : ∀ i, n ≤ i → (f i : ℕ) = b - 1) : ¬ Irrational (Real.ofDigits f) := by
  have e : Real.ofDigits f * (b : ℝ) ^ n = pref f n + 1 := by
    rw [ofDigits_mul_pow hb]
    congr 1
    rw [← Real.ofDigits_const_last_eq_one' (show 1 < b from hb)]
    congr 1
    funext i
    exact Fin.ext (h _ (by omega))
  have hb0 : (b : ℝ) ^ n ≠ 0 := by positivity
  rw [eq_div_of_mul_eq hb0 e]
  intro hi
  exact hi ⟨((pref f n : ℚ) + 1) / (b : ℚ) ^ n, by push_cast; rfl⟩

theorem digits_ofDigits_of_irrational {b : ℕ} [NeZero b] (hb : 2 ≤ b) (f : ℕ → Fin b)
    (h : Irrational (Real.ofDigits f)) :
    Real.digits (Real.ofDigits f) b = f ∧ Real.ofDigits f ∈ Set.Ico (0 : ℝ) 1 := by
  have h' : ∀ n, ∃ i, n ≤ i ∧ (f i : ℕ) ≠ b - 1 := by
    intro n
    by_contra hc
    push Not at hc
    exact not_irrational_of_eventually_last hb f hc h
  exact ⟨digits_ofDigits hb f h', Real.ofDigits_nonneg _,
    ofDigits_lt_one hb f ⟨_, (h' 0).choose_spec.2⟩⟩

end BugeaudDigitFrequencies
