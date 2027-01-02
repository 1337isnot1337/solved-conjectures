import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Erdős #400: Legendre's formula for `(a!)^h b!` and carry counts

Section 1 of `general.md`, the Kummer form of Section 1 of `two-factors/README.md`, the signed
digit budget (condition (1) of `general.md`), and the exact arithmetic of Section 5 of
`general.md` (growing primes).  The level count at modulus `P = p^j` is
`⌊T/P⌋ - h⌊a/P⌋ - ⌊b/P⌋ = ⌈(h (a mod P) - (T mod P))/P⌉`, written `level h P a T`.
-/

namespace Erdos400FactorialExcess

open Nat Finset

/-- The number of carry units at modulus `P`: `⌈(h (a mod P) - (T mod P)) / P⌉`, written with
integer division as `(h (a mod P) - (T mod P) + P - 1) / P`. -/
def level (h P a T : ℕ) : ℤ :=
  ((h : ℤ) * ((a : ℤ) % (P : ℤ)) - (T : ℤ) % (P : ℤ) + (P : ℤ) - 1) / (P : ℤ)

/-- For `P > 0`, `-(x / P) = (-x + P - 1) / P` (integer division rounds down). -/
theorem neg_ediv_eq (x : ℤ) {P : ℤ} (hP : 0 < P) : -(x / P) = (-x + P - 1) / P := by
  have h1 := Int.emod_nonneg x hP.ne'
  have h2 := Int.emod_lt_of_pos x hP
  have h3 := Int.emod_add_mul_ediv x P
  symm
  refine ((Int.ediv_emod_unique hP).2 ⟨(?_ : P - 1 - x % P + P * -(x / P) = -x + P - 1), ?_, ?_⟩).1
  · linarith
  · linarith
  · linarith

/-- Integer form of the level identity. -/
theorem level_eq_int (h a T P : ℤ) (hP : 0 < P) :
    T / P - h * (a / P) - (T - h * a) / P = (h * (a % P) - T % P + P - 1) / P := by
  have eT := Int.emod_add_mul_ediv T P
  have ea := Int.emod_add_mul_ediv a P
  have : T - h * a = (T % P - h * (a % P)) + P * (T / P - h * (a / P)) := by
    linear_combination h * ea - eT
  rw [this, Int.add_mul_ediv_left _ _ hP.ne']
  have := neg_ediv_eq (T % P - h * (a % P)) hP
  rw [show -(T % P - h * (a % P)) = h * (a % P) - T % P by ring] at this
  linarith

/-- **Level identity.** `⌊T/P⌋ - h⌊a/P⌋ - ⌊(T - h a)/P⌋ = level h P a T` when `h a ≤ T`. -/
theorem level_eq (h P a T : ℕ) (hP : 0 < P) (hT : h * a ≤ T) :
    ((T / P : ℕ) : ℤ) - h * ((a / P : ℕ) : ℤ) - (((T - h * a) / P : ℕ) : ℤ) = level h P a T := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  unfold level
  push_cast [hT]
  exact level_eq_int h a T P hP'

theorem level_bounds (h P a T : ℕ) (hP : 0 < P) :
    (h : ℤ) * ((a : ℤ) % P) - (T : ℤ) % P ≤ level h P a T * P ∧
      level h P a T * P < (h : ℤ) * ((a : ℤ) % P) - (T : ℤ) % P + P := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  set x : ℤ := (h : ℤ) * ((a : ℤ) % P) - (T : ℤ) % P + P - 1
  have e := Int.emod_add_ediv_mul x P
  have h1 := Int.emod_nonneg x hP'.ne'
  have h2 := Int.emod_lt_of_pos x hP'
  have : level h P a T = x / P := rfl
  rw [this]
  constructor <;> linarith

theorem mod_bounds (a P : ℕ) (hP : 0 < P) : 0 ≤ (a : ℤ) % P ∧ (a : ℤ) % P < P := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  exact ⟨Int.emod_nonneg _ hP'.ne', Int.emod_lt_of_pos _ hP'⟩

/-- The level count is nonnegative. -/
theorem level_nonneg (h P a T : ℕ) (hP : 0 < P) : 0 ≤ level h P a T := by
  obtain ⟨_, h1⟩ := level_bounds h P a T hP
  obtain ⟨ha0, _⟩ := mod_bounds a P hP
  obtain ⟨hT0, _⟩ := mod_bounds T P hP
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have : (0 : ℤ) ≤ (h : ℤ) * ((a : ℤ) % P) := mul_nonneg (by positivity) ha0
  by_contra hneg
  push Not at hneg
  have : level h P a T * P ≤ -P := by nlinarith
  obtain ⟨_, hT1⟩ := mod_bounds T P hP
  obtain ⟨hlo, _⟩ := level_bounds h P a T hP
  linarith

/-- A strict comparison `a mod P > T mod P` gives at least one carry unit (`h ≥ 1`). -/
theorem one_le_level {h P a T : ℕ} (hP : 0 < P) (hh : 1 ≤ h) (hlt : T % P < a % P) :
    1 ≤ level h P a T := by
  obtain ⟨h1, _⟩ := level_bounds h P a T hP
  obtain ⟨ha0, _⟩ := mod_bounds a P hP
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hlt' : (T : ℤ) % P + 1 ≤ (a : ℤ) % P := by
    have : ((T % P : ℕ) : ℤ) < ((a % P : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this; omega
  have : (a : ℤ) % P ≤ (h : ℤ) * ((a : ℤ) % P) := by nlinarith
  by_contra hc
  push Not at hc
  have : level h P a T ≤ 0 := by omega
  nlinarith

/-- For `h = 1` the level is the carry indicator of `a + (T - a)` at modulus `P`. -/
theorem level_one (P a T : ℕ) (hP : 0 < P) :
    level 1 P a T = if T % P < a % P then 1 else 0 := by
  obtain ⟨h1, h2⟩ := level_bounds 1 P a T hP
  obtain ⟨ha0, ha1⟩ := mod_bounds a P hP
  obtain ⟨hT0, hT1⟩ := mod_bounds T P hP
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  push_cast at h1 h2
  simp only [one_mul] at h1 h2
  split_ifs with hlt
  · have : (T : ℤ) % P < (a : ℤ) % P := by
      have : ((T % P : ℕ) : ℤ) < ((a % P : ℕ) : ℤ) := by exact_mod_cast hlt
      push_cast at this; exact this
    have l1 : 0 < level 1 P a T := by
      by_contra hc; push Not at hc; nlinarith
    have l2 : level 1 P a T < 2 := by
      by_contra hc; push Not at hc; nlinarith
    omega
  · have : (a : ℤ) % P ≤ (T : ℤ) % P := by
      have : ((a % P : ℕ) : ℤ) ≤ ((T % P : ℕ) : ℤ) := by push Not at hlt; exact_mod_cast hlt
      push_cast at this; exact this
    have l2 : level 1 P a T < 1 := by
      by_contra hc; push Not at hc; nlinarith
    have l1 : -1 < level 1 P a T := by
      by_contra hc; push Not at hc; nlinarith
    omega

/-- The multinomial divisibility `(a!)^h b! ∣ (h a + b)!`. -/
theorem pow_factorial_mul_dvd (h a b : ℕ) : (a !) ^ h * b ! ∣ (h * a + b)! := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : (h + 1) * a + b = a + (h * a + b) := by ring
    rw [e, pow_succ, mul_comm ((a !) ^ h) (a !), mul_assoc]
    exact dvd_trans (mul_dvd_mul_left _ ih) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- **Legendre's formula for `T!/((a!)^h b!)`** (`general.md`, Section 1): for `1 ≤ h`,
`h a ≤ T`, `b = T - h a` and any `B > log_p T`, the `p`-adic valuation of
`T!/((a!)^h b!)` is `∑_{1 ≤ j < B} ⌈(h (a mod p^j) - (T mod p^j))/p^j⌉`. -/
theorem factorization_quotient {p h a T B : ℕ} (hp : p.Prime) (hh : 1 ≤ h) (hT : h * a ≤ T)
    (hB : Nat.log p T < B) :
    (((T ! / ((a !) ^ h * (T - h * a)!)).factorization p : ℕ) : ℤ) =
      ∑ j ∈ Ico 1 B, level h (p ^ j) a T := by
  have hdvd : (a !) ^ h * (T - h * a)! ∣ T ! := by
    have := pow_factorial_mul_dvd h a (T - h * a)
    rwa [Nat.add_sub_cancel' hT] at this
  have haT : a ≤ T := le_trans (Nat.le_mul_of_pos_left a hh) hT
  have hbT : T - h * a ≤ T := Nat.sub_le _ _
  have hfa := Nat.factorization_factorial hp
    (lt_of_le_of_lt (Nat.log_mono_right haT) hB)
  have hfb := Nat.factorization_factorial hp
    (lt_of_le_of_lt (Nat.log_mono_right hbT) hB)
  have hfT := Nat.factorization_factorial hp hB
  have hle : ((a !) ^ h * (T - h * a)!).factorization p ≤ (T !).factorization p :=
    (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 hdvd p
  have hR : ∑ j ∈ Ico 1 B, level h (p ^ j) a T = ∑ j ∈ Ico 1 B,
      (((T / p ^ j : ℕ) : ℤ) - h * ((a / p ^ j : ℕ) : ℤ) - (((T - h * a) / p ^ j : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun j _ => (level_eq h (p ^ j) a T (pow_pos hp.pos j) hT).symm
  rw [hR, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Nat.factorization_div hdvd, Finsupp.coe_tsub, Pi.sub_apply,
    Nat.cast_sub hle, Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hfa, hfb, hfT]
  push_cast
  ring

/-- **Kummer's theorem in the form of `two-factors/README.md`, Section 1**: for `a ≤ T`, the
`p`-adic valuation of `binom(T, a)` is the number of `1 ≤ j < B` with
`a mod p^j > T mod p^j`. -/
theorem factorization_choose_eq_card {p a T B : ℕ} (hp : p.Prime) (haT : a ≤ T)
    (hB : Nat.log p T < B) :
    (T.choose a).factorization p = #{j ∈ Ico 1 B | T % p ^ j < a % p ^ j} := by
  have h := factorization_quotient (h := 1) (a := a) hp le_rfl (by simpa using haT) hB
  have hc : T ! / ((a !) ^ 1 * (T - 1 * a)!) = T.choose a := by
    rw [pow_one, one_mul, Nat.choose_eq_factorial_div_factorial haT]
  rw [hc] at h
  have : ∑ j ∈ Ico 1 B, level 1 (p ^ j) a T =
      ((#{j ∈ Ico 1 B | T % p ^ j < a % p ^ j} : ℕ) : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun j _ => level_one _ _ _ (pow_pos hp.pos j)
  exact_mod_cast h.trans this

/-- Digit-sum form of Legendre's formula in `ℤ`: `(p - 1) ν_p(u!) = u - s_p(u)`. -/
theorem sub_one_mul_factorization_factorial_int {p : ℕ} (hp : p.Prime) (u : ℕ) :
    ((p : ℤ) - 1) * ((u !).factorization p : ℤ) = u - ((p.digits u).sum : ℤ) := by
  have h := Nat.sub_one_mul_factorization_factorial (n := u) hp
  have h1 : (p.digits u).sum ≤ u := Nat.digit_sum_le p u
  have hp1 : 1 ≤ p := hp.one_lt.le
  have := congrArg (Nat.cast : ℕ → ℤ) h
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hp1, Nat.cast_one] at this
  exact this

/-- **Signed digit budget** (`general.md`, condition (1); `check.py`, `check_demand`): if
`h a + b = n + m`, then `(p - 1)(ν_p(n!) - ν_p((a!)^h b!)) = h s_p(a) + s_p(b) - s_p(n) - m`. -/
theorem digit_budget {p : ℕ} (hp : p.Prime) (h a b n m : ℕ) (hsum : h * a + b = n + m) :
    ((p : ℤ) - 1) * (((n !).factorization p : ℤ) - (((a !) ^ h * b !).factorization p : ℤ)) =
      h * ((p.digits a).sum : ℤ) + (p.digits b).sum - (p.digits n).sum - m := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
  have hn := sub_one_mul_factorization_factorial_int hp n
  have ha := sub_one_mul_factorization_factorial_int hp a
  have hb := sub_one_mul_factorization_factorial_int hp b
  have hs : (h : ℤ) * a + b = n + m := by exact_mod_cast hsum
  linear_combination hn - (h : ℤ) * ha - hb - hs

/-- **Condition (1) of `general.md` in digit form**: for `h a + b = n + m`,
`(a!)^h b! ∣ n!` iff for every prime `p`, `s_p(n) + m ≤ h s_p(a) + s_p(b)`. -/
theorem dvd_iff_digit_budget (h a b n m : ℕ) (hsum : h * a + b = n + m) :
    (a !) ^ h * b ! ∣ n ! ↔
      ∀ p : ℕ, p.Prime → (p.digits n).sum + m ≤ h * (p.digits a).sum + (p.digits b).sum := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  constructor
  · intro hle p hp
    have := digit_budget hp h a b n m hsum
    have h1 : (((a !) ^ h * b !).factorization p : ℤ) ≤ ((n !).factorization p : ℤ) := by
      exact_mod_cast hle p
    have hp1 : (0 : ℤ) ≤ (p : ℤ) - 1 := by have := hp.one_lt; omega
    have : (0 : ℤ) ≤ h * ((p.digits a).sum : ℤ) + (p.digits b).sum - (p.digits n).sum - m := by
      rw [← this]; exact mul_nonneg hp1 (by linarith)
    omega
  · intro hd p
    by_cases hp : p.Prime
    · have := digit_budget hp h a b n m hsum
      have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
      have h2 := hd p hp
      have h3 : (0 : ℤ) ≤ h * ((p.digits a).sum : ℤ) + (p.digits b).sum - (p.digits n).sum - m := by
        have : (((p.digits n).sum + m : ℕ) : ℤ) ≤ ((h * (p.digits a).sum + (p.digits b).sum : ℕ) : ℤ) :=
          by exact_mod_cast h2
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul] at this; linarith
      rw [← this] at h3
      have : (0 : ℤ) ≤ ((n !).factorization p : ℤ) - (((a !) ^ h * b !).factorization p : ℤ) :=
        nonneg_of_mul_nonneg_right (by linarith) hp1
      have : (((a !) ^ h * b !).factorization p : ℤ) ≤ ((n !).factorization p : ℤ) := by linarith
      exact_mod_cast this
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### The real carry score `f_s(r) = ⌈h r - s⌉ / h` -/

/-- The carry score of `general.md`, Section 1. -/
noncomputable def f (h : ℕ) (s r : ℝ) : ℝ := (⌈(h : ℝ) * r - s⌉ : ℝ) / h

/-- `f_s` is nondecreasing. -/
theorem f_mono (h : ℕ) (s : ℝ) : Monotone (f h s) := by
  intro r r' hr
  unfold f
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg h)
  exact_mod_cast Int.ceil_mono (by nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])

/-- **Decomposition behind (6)**: for `0 ≤ s < 1`, `⌈h r - s⌉ = ⌊h r⌋ + [s < {h r}]`.  For
uniform `r` the first term is a uniform integer in `0, …, h-1` and the second an independent
Bernoulli variable of mean `1 - s`. -/
theorem ceil_decomp (h : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (r : ℝ) :
    ⌈(h : ℝ) * r - s⌉ = ⌊(h : ℝ) * r⌋ + if s < Int.fract ((h : ℝ) * r) then 1 else 0 := by
  have e : (h : ℝ) * r - s = (⌊(h : ℝ) * r⌋ : ℝ) + (Int.fract ((h : ℝ) * r) - s) := by
    rw [Int.fract]; ring
  rw [e, Int.ceil_intCast_add]
  congr 1
  have f0 := Int.fract_nonneg ((h : ℝ) * r)
  have f1 := Int.fract_lt_one ((h : ℝ) * r)
  split_ifs with hlt
  · rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  · rw [Int.ceil_eq_iff]; push_cast; push Not at hlt; constructor <;> linarith

/-- `f_s(r) ∈ [0,1]` for `0 ≤ s < 1`, `0 ≤ r < 1`, `h ≥ 1`. -/
theorem f_mem_Icc {h : ℕ} (hh : 1 ≤ h) {s r : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : 0 ≤ f h s r ∧ f h s r ≤ 1 := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have d := ceil_decomp h hs0 hs1 r
  have fl0 : 0 ≤ ⌊(h : ℝ) * r⌋ := Int.floor_nonneg.2 (by positivity)
  have fl1 : ⌊(h : ℝ) * r⌋ ≤ h - 1 := by
    have : (h : ℝ) * r < h := by nlinarith
    have := Int.floor_lt.2 (show (h : ℝ) * r < ((h : ℤ) : ℝ) by exact_mod_cast this)
    omega
  have c0 : 0 ≤ ⌈(h : ℝ) * r - s⌉ := by rw [d]; split_ifs <;> omega
  have c1 : ⌈(h : ℝ) * r - s⌉ ≤ h := by rw [d]; split_ifs <;> omega
  unfold f
  constructor
  · exact div_nonneg (by exact_mod_cast c0) hpos.le
  · rw [div_le_one hpos]; exact_mod_cast c1

/-- **The identity before (1)**: with `s = {T/P}`, `r = {a/P}` and `b = T - h a`,
`h f_s(r) = h r - s + {b/P}`, i.e. `f_s(r) + s/h = r + {b/P}/h`. -/
theorem ceil_fract_identity (h : ℕ) (T a : ℤ) (P : ℝ) :
    (⌈(h : ℝ) * Int.fract (a / P) - Int.fract (T / P)⌉ : ℝ) =
      h * Int.fract (a / P) - Int.fract (T / P) + Int.fract ((T - h * a : ℝ) / P) := by
  set x : ℝ := (h : ℝ) * Int.fract (a / P) - Int.fract (T / P)
  have hx : ((T - h * a : ℝ) / P) = -x + ((⌊(T : ℝ) / P⌋ - h * ⌊(a : ℝ) / P⌋ : ℤ) : ℝ) := by
    simp only [x, Int.fract]; push_cast; ring
  rw [hx, Int.fract_add_intCast]
  have : (⌈x⌉ : ℝ) = x + Int.fract (-x) := by
    rw [Int.fract, Int.floor_neg]; push_cast; ring
  rw [this]

/-- **Lower score on a child interval** (`general.md`, Section 3; `check.py`, `check_interval`):
if a point lies `u ∈ [0, U]` below `c`, with `U ≤ 1`, then its fractional part is at least
`max(0, {c} - U)`; hence `f_s(max(0, {c} - U)) ≤ f_s({c - u})`. -/
theorem child_lower_score (h : ℕ) (s : ℝ) {c u U : ℝ} (hu0 : 0 ≤ u) (huU : u ≤ U) (hU : U ≤ 1) :
    max 0 (Int.fract c - U) ≤ Int.fract (c - u) ∧
      f h s (max 0 (Int.fract c - U)) ≤ f h s (Int.fract (c - u)) := by
  have key : max 0 (Int.fract c - U) ≤ Int.fract (c - u) := by
    have hf0 := Int.fract_nonneg c
    have hf1 := Int.fract_lt_one c
    rcases le_or_gt u (Int.fract c) with hle | hlt
    · have : Int.fract (c - u) = Int.fract c - u := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊c⌋, ?_⟩
        rw [Int.fract]; ring
      rw [this]; exact max_le (by linarith) (by linarith)
    · have : Int.fract (c - u) = Int.fract c - u + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊c⌋ - 1, ?_⟩
        rw [Int.fract]; push_cast; ring
      rw [this]; exact max_le (by linarith) (by linarith)
  exact ⟨key, f_mono h s key⟩

/-! ### Growing primes (`general.md`, Section 5; `two-factors/README.md`, Section 6) -/

theorem mod_le_mod_pow {p a j : ℕ} (hj : 1 ≤ j) : a % p ≤ a % p ^ j := by
  have : a % p ^ j % p = a % p := Nat.mod_mod_of_dvd a (dvd_pow_self p (by omega))
  rw [← this]
  exact Nat.mod_le _ _

/-- Legendre's formula for `T!/n!`. -/
theorem factorization_descFactorial {p n m B : ℕ} (hp : p.Prime) (hB : Nat.log p (n + m) < B) :
    (((n + m)! / n !).factorization p : ℤ) =
      ∑ j ∈ Ico 1 B, (((n + m) / p ^ j : ℕ) - (n / p ^ j : ℕ) : ℤ) := by
  have hdvd : n ! ∣ (n + m)! := Nat.factorial_dvd_factorial (Nat.le_add_right n m)
  have hle : (n !).factorization p ≤ ((n + m)!).factorization p :=
    (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 hdvd p
  rw [Nat.factorization_div hdvd, Finsupp.coe_tsub, Pi.sub_apply, Nat.cast_sub hle,
    Nat.factorization_factorial hp hB,
    Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_right n m)) hB)]
  push_cast
  rw [Finset.sum_sub_distrib]

/-- **Large primes.** Let `p` be a prime with `m < p`, `T = n + m`, `1 ≤ h`, `h a ≤ T` and
`a mod p ≥ m`.  Then at every level the count of multiples of `p^j` in `(n, T]` is at most the
carry count, so `ν_p(T!/n!) ≤ ν_p(T!/((a!)^h b!))` with `b = T - h a`. -/
theorem large_prime_demand {p h a n m : ℕ} (hp : p.Prime) (hmp : m < p) (hh : 1 ≤ h)
    (hT : h * a ≤ n + m) (ham : m ≤ a % p) :
    ((n + m)! / n !).factorization p ≤
      ((n + m)! / ((a !) ^ h * (n + m - h * a)!)).factorization p := by
  set B := Nat.log p (n + m) + 1
  have hB : Nat.log p (n + m) < B := Nat.lt_succ_self _
  suffices hz : (((n + m)! / n !).factorization p : ℤ) ≤
      (((n + m)! / ((a !) ^ h * (n + m - h * a)!)).factorization p : ℤ) by exact_mod_cast hz
  rw [factorization_descFactorial hp hB, factorization_quotient hp hh hT hB]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
  set P := p ^ j
  have hP : 0 < P := pow_pos hp.pos j
  have hpP : p ≤ P := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  have hmP : m < P := lt_of_lt_of_le hmp hpP
  have hup : (n + m) / P ≤ n / P + 1 := by
    have : (n + m) / P < n / P + 2 := (Nat.div_lt_iff_lt_mul hP).2
      (by nlinarith [Nat.lt_div_mul_add (a := n) hP])
    omega
  by_cases hcase : (n + m) / P = n / P
  · rw [hcase, sub_self]; exact level_nonneg _ _ _ _ hP
  · have heq : (n + m) / P = n / P + 1 := by
      have : n / P ≤ (n + m) / P := Nat.div_le_div_right (Nat.le_add_right n m)
      omega
    have hTmod : (n + m) % P < m := by
      have e1 := Nat.div_add_mod (n + m) P
      have e2 := Nat.div_add_mod n P
      have := Nat.mod_lt n hP
      rw [heq] at e1
      nlinarith
    have : (n + m) % P < a % P :=
      lt_of_lt_of_le hTmod (le_trans ham (mod_le_mod_pow hj1))
    have := one_le_level hP hh this
    rw [heq]; push_cast; linarith

/-- **Extra carries near a high power** (`general.md`, Section 5; `check.py`,
`check_extra_carries`): if `h ≥ 2` and `10 (a mod P) ≥ 9P`, then `4 · level ≥ h`; if moreover
`10 (T mod P) < P`, then `4 · level ≥ 4 + h`. -/
theorem extra_carries {h P a T : ℕ} (hP : 0 < P) (hh : 2 ≤ h) (ha : 9 * P ≤ 10 * (a % P)) :
    (h : ℤ) ≤ 4 * level h P a T ∧ (10 * (T % P) < P → 4 + (h : ℤ) ≤ 4 * level h P a T) := by
  obtain ⟨h1, _⟩ := level_bounds h P a T hP
  obtain ⟨hT0, hT1⟩ := mod_bounds T P hP
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have ha' : 9 * (P : ℤ) ≤ 10 * ((a : ℤ) % P) := by
    have : 9 * (P : ℤ) ≤ 10 * ((a % P : ℕ) : ℤ) := by exact_mod_cast ha
    push_cast at this; exact this
  have hh' : (2 : ℤ) ≤ h := by exact_mod_cast hh
  constructor
  · have : ((36 : ℤ) * h - 40) * P < 40 * level h P a T * P := by nlinarith
    have := lt_of_mul_lt_mul_right this hP'.le
    omega
  · intro hs
    have hs' : 10 * ((T : ℤ) % P) < P := by
      have : 10 * ((T % P : ℕ) : ℤ) < P := by exact_mod_cast hs
      push_cast at this; exact this
    have : ((36 : ℤ) * h - 4) * P < 40 * level h P a T * P := by nlinarith
    have := lt_of_mul_lt_mul_right this hP'.le
    omega

/-- **Counting multiples** (`general.md`, Section 5: `D_p ≤ m/(p-1) + H_p`): if none of the `m`
new factors `n+1, …, n+m` is divisible by `p^(H+1)`, then `(p - 1) ν_p(T!/n!) ≤ m + (p - 1) H`. -/
theorem demand_le {p n m H : ℕ} (hp : p.Prime)
    (hH : ∀ i < m, ¬ p ^ (H + 1) ∣ n + 1 + i) :
    (p - 1) * ((n + m)! / n !).factorization p ≤ m + (p - 1) * H := by
  set B := Nat.log p (n + m) + 1 + H
  have hB : Nat.log p (n + m) < B := by omega
  have key : (((n + m)! / n !).factorization p : ℤ) ≤
      ∑ j ∈ Ico 1 B, (((m / p ^ j : ℕ) : ℤ) + if j ≤ H then 1 else 0) := by
    rw [factorization_descFactorial hp hB]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
    set P := p ^ j
    have hP : 0 < P := pow_pos hp.pos j
    have hup : (n + m) / P ≤ n / P + m / P + 1 := by
      have : (n + m) / P < n / P + m / P + 2 := (Nat.div_lt_iff_lt_mul hP).2
        (by nlinarith [Nat.lt_div_mul_add (a := n) hP, Nat.lt_div_mul_add (a := m) hP])
      omega
    split_ifs with hjH
    · omega
    · have hzero : (n + m) / P = n / P := by
        by_contra hne
        have hge : n / P + 1 ≤ (n + m) / P := by
          have : n / P ≤ (n + m) / P := Nat.div_le_div_right (Nat.le_add_right n m)
          omega
        obtain ⟨x, hxdef⟩ : ∃ x, x = P * (n / P + 1) := ⟨_, rfl⟩
        have hx1 : n < x := by
          have := Nat.lt_div_mul_add (a := n) hP
          rw [hxdef]; nlinarith
        have hx2 : x ≤ n + m := by
          have := Nat.div_mul_le_self (n + m) P
          have : P * (n / P + 1) ≤ P * ((n + m) / P) := Nat.mul_le_mul_left _ hge
          rw [hxdef]; nlinarith
        have hdiv : p ^ (H + 1) ∣ x :=
          hxdef ▸ dvd_trans (Nat.pow_dvd_pow p (by omega)) (dvd_mul_right _ _)
        exact hH (x - n - 1) (by omega) (by rwa [show n + 1 + (x - n - 1) = x by omega])
      rw [hzero, sub_self, add_zero]; positivity
  have hsplit : ∑ j ∈ Ico 1 B, (((m / p ^ j : ℕ) : ℤ) + if j ≤ H then 1 else 0) ≤
      ((m !).factorization p : ℤ) + H := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Ico 1 B, ((m / p ^ j : ℕ) : ℤ) ≤ ((m !).factorization p : ℤ) := by
      rw [Nat.factorization_factorial hp (b := B + Nat.log p m + 1) (by omega)]
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (by omega)) (fun _ _ _ => by positivity)
    have h2 : ∑ j ∈ Ico 1 B, (if j ≤ H then (1 : ℤ) else 0) ≤ H := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have : (Finset.filter (fun j => j ≤ H) (Ico 1 B)) ⊆ Ico 1 (H + 1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
        omega
      have := Finset.card_le_card this
      simp at this
      exact_mod_cast this
    linarith
  have hm := Nat.sub_one_mul_factorization_factorial (n := m) hp
  have hm' : (p - 1) * (m !).factorization p ≤ m := by rw [hm]; exact Nat.sub_le _ _
  have hz : (((n + m)! / n !).factorization p) ≤ (m !).factorization p + H := by
    have := key.trans hsplit
    exact_mod_cast this
  calc (p - 1) * ((n + m)! / n !).factorization p
      ≤ (p - 1) * ((m !).factorization p + H) := Nat.mul_le_mul_left _ hz
    _ = (p - 1) * (m !).factorization p + (p - 1) * H := by ring
    _ ≤ m + (p - 1) * H := by omega

end Erdos400FactorialExcess
