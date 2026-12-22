import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Erdős #1194: exact algebraic components of the power-saving construction

This module formalizes exact (deterministic) arithmetic and algebraic steps of the primary
construction (proof.md §3, codes.md) of `results/erdos-1194-perfect-differences/`.  The
replacement step, the final selection and the main reduction are in
`Erdos1194PerfectDifferences.Reduction` and `Erdos1194PerfectDifferences.Assembly`.  The primary
construction lemma is proved in `Erdos1194PerfectDifferences.Construct` (`primaryOf`) by a
deterministic variant with finite counting.  Only the random-field version of codes.md and
`counts.md` is not constructed: items 7-10 below are stated for given rows, fields, stored data
and good levels.

The main theorem uses items 1-3 and the digit lemmas `lowPart_extend`, `sum_digits_eq_mod` and
`endpoint_extend`.  It does not use items 4, 5, 7, 8, 10, the tags and projections of item 6, or
`close_levels_no_repeated_difference` of item 9.

Contents.
1. `sidonCode_add_eq_add`: the identifier code `v_i = (4J²+1)i + i²` of proof.md §2.
2. `four_endpoint_digits_eq`: the small-digit separation principle of proof.md §2.
3. `lowPart`, `lowPart_one_sub_lowPart_neg_one`, `signed_digits_of_lowPart_eq`:
   the balanced-digit low parts with parity bits and the digit relation of codes.md §4.
4. `sign_pattern_iff_of_residue_class`: the odd-modulus sign-pattern step of codes.md §4.
5. `three_tests_same_level`, `tests_AB_force_trivial`, `tests_AC_force_trivial`,
   `tests_BC_force_trivial`: abstract algebra of the three tests `A = U², B = V², C = UV`.
6. Balanced expansions, level tags (`tag_independent`) and tagged projections.
7. `close_levels_core`: the algebra of codes.md §4 for the tagged field inputs, including
   the orientation of the signs and the cancellation of the tags.
8. `Layout.Holds.*`: recovery of field coordinates, parity bits and identifiers from the
   packed digits of codes.md §3.
9. `close_levels_no_repeated_difference`: codes.md §4 for the integer endpoints, given the
   stored data and a good level.
10. `high_part_injective`: distinct labels of a good level have distinct high parts.
-/

open Finset

namespace Erdos1194PerfectDifferences

/-! ## 1. The Sidon identifier code -/

/-- The identifier code `v_i = (4J²+1) i + i²` of proof.md §2. -/
def sidonCode (J i : ℕ) : ℕ := (4 * J ^ 2 + 1) * i + i ^ 2

/-- proof.md §2: for indices `0 ≤ a,b,c,d ≤ J`, equal sums of codes force equal
unordered pairs of indices. -/
theorem sidonCode_add_eq_add {J a b c d : ℕ} (ha : a ≤ J) (hb : b ≤ J) (hc : c ≤ J)
    (hd : d ≤ J) (h : sidonCode J a + sidonCode J b = sidonCode J c + sidonCode J d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold sidonCode at h
  have hz : ((4 * (J : ℤ) ^ 2 + 1)) * ((a : ℤ) + b - c - d) =
      (c : ℤ) ^ 2 + d ^ 2 - a ^ 2 - b ^ 2 := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at this
    linarith
  have ha' : (a : ℤ) ≤ J := by exact_mod_cast ha
  have hb' : (b : ℤ) ≤ J := by exact_mod_cast hb
  have hc' : (c : ℤ) ≤ J := by exact_mod_cast hc
  have hd' : (d : ℤ) ≤ J := by exact_mod_cast hd
  have a0 : (0 : ℤ) ≤ a := by positivity
  have b0 : (0 : ℤ) ≤ b := by positivity
  have c0 : (0 : ℤ) ≤ c := by positivity
  have d0 : (0 : ℤ) ≤ d := by positivity
  have hs : (a : ℤ) + b - c - d = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |(a : ℤ) + b - c - d| := Int.one_le_abs hne
    have hpos : (0 : ℤ) < 4 * (J : ℤ) ^ 2 + 1 := by positivity
    have h2 : 4 * (J : ℤ) ^ 2 + 1 ≤ |(4 * (J : ℤ) ^ 2 + 1) * ((a : ℤ) + b - c - d)| := by
      rw [abs_mul, abs_of_pos hpos]
      nlinarith
    rw [hz] at h2
    have hA : (a : ℤ) ^ 2 ≤ (J : ℤ) ^ 2 := by nlinarith
    have hB : (b : ℤ) ^ 2 ≤ (J : ℤ) ^ 2 := by nlinarith
    have hC : (c : ℤ) ^ 2 ≤ (J : ℤ) ^ 2 := by nlinarith
    have hD : (d : ℤ) ^ 2 ≤ (J : ℤ) ^ 2 := by nlinarith
    have h3 : |(c : ℤ) ^ 2 + d ^ 2 - a ^ 2 - b ^ 2| ≤ 2 * (J : ℤ) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a : ℤ), sq_nonneg (b : ℤ),
        sq_nonneg (c : ℤ), sq_nonneg (d : ℤ)]
    nlinarith [sq_nonneg (J : ℤ)]
  have e2 : (c : ℤ) ^ 2 + d ^ 2 - a ^ 2 - b ^ 2 = 0 := by rw [← hz, hs, mul_zero]
  have h2 : 2 * (((a : ℤ) - c) * ((a : ℤ) - d)) = 0 := by
    linear_combination (2 * (a : ℤ) - (a + b + c + d)) * hs - e2
  have h3 : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · left; constructor <;> omega
  · right; constructor <;> omega

/-! ## 2. Separation of small digits -/

/-- Digits of absolute value at most `(p-1)/4` give a sum below `p^n / 4`. -/
theorem four_mul_abs_sum_le (p : ℤ) (hp : 1 ≤ p) (e : ℕ → ℤ)
    (he : ∀ i, 4 * |e i| ≤ p - 1) (n : ℕ) :
    4 * |∑ i ∈ range n, e i * p ^ i| ≤ p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hpn : 0 ≤ p ^ n := pow_nonneg (by linarith) n
    have h1 := abs_add_le (∑ i ∈ range n, e i * p ^ i) (e n * p ^ n)
    have h2 : |e n * p ^ n| = |e n| * p ^ n := by rw [abs_mul, abs_of_nonneg hpn]
    have h3 := he n
    have h4 : 4 * (|e n| * p ^ n) ≤ (p - 1) * p ^ n := by nlinarith
    rw [pow_succ]
    nlinarith

/-- If a digit sum with digits of absolute value at most `(p-1)/4` equals a number `Λ`
with `2|Λ| < p^j`, then every digit at position `≥ j` vanishes. -/
theorem digits_vanish_of_sum_eq (p : ℤ) (hp : 2 ≤ p) (e : ℕ → ℤ)
    (he : ∀ i, 4 * |e i| ≤ p - 1) (Λ : ℤ) (j : ℕ) (hΛ : 2 * |Λ| < p ^ j) :
    ∀ H, ∑ i ∈ range H, e i * p ^ i = Λ → ∀ i, j ≤ i → i < H → e i = 0 := by
  intro H
  induction H with
  | zero => intro _ i _ hi; exact absurd hi (Nat.not_lt_zero _)
  | succ H ih =>
    intro hsum i hji hiH
    rw [sum_range_succ] at hsum
    by_cases hjH : j ≤ H
    · have heH : e H = 0 := by
        by_contra hne
        have h1 : 1 ≤ |e H| := Int.one_le_abs hne
        have hS := four_mul_abs_sum_le p (by linarith) e he H
        have hpH : 0 < p ^ H := pow_pos (by linarith) H
        have hpj : p ^ j ≤ p ^ H := pow_le_pow_right₀ (by linarith) hjH
        have h2 : e H * p ^ H = Λ - ∑ i ∈ range H, e i * p ^ i := by linarith
        have h3 : |e H * p ^ H| ≤ |Λ| + |∑ i ∈ range H, e i * p ^ i| := by
          rw [h2]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos hpH] at h3
        nlinarith
      rcases Nat.lt_or_ge i H with h | h
      · rw [heH, zero_mul, add_zero] at hsum
        exact ih hsum i hji h
      · have : i = H := by omega
        subst this; exact heH
    · omega

/-- An integer of the form `L + Σ_{i<H} d_i p^i`: a signed low part plus base-`p` digits. -/
def endpoint (p H : ℕ) (L : ℤ) (d : ℕ → ℕ) : ℤ :=
  L + ∑ i ∈ range H, (d i : ℤ) * (p : ℤ) ^ i

/-- **Separation principle** (proof.md §2).  Four integers, each a low part of absolute
value below `2p^k` plus digits in `[0, p/8)`, satisfying `a + d = b + c`, agree digit by
digit (`a_i + d_i = b_i + c_i`) at every position `i ≥ k + 2`. -/
theorem four_endpoint_digits_eq (p k H : ℕ) (hp : 8 < p) (La Lb Lc Ld : ℤ)
    (da db dc dd : ℕ → ℕ)
    (hLa : |La| < 2 * (p : ℤ) ^ k) (hLb : |Lb| < 2 * (p : ℤ) ^ k)
    (hLc : |Lc| < 2 * (p : ℤ) ^ k) (hLd : |Ld| < 2 * (p : ℤ) ^ k)
    (hda : ∀ i, 8 * da i < p) (hdb : ∀ i, 8 * db i < p)
    (hdc : ∀ i, 8 * dc i < p) (hdd : ∀ i, 8 * dd i < p)
    (h : endpoint p H La da + endpoint p H Ld dd = endpoint p H Lb db + endpoint p H Lc dc) :
    ∀ i, k + 2 ≤ i → i < H → da i + dd i = db i + dc i := by
  set e : ℕ → ℤ := fun i => (da i : ℤ) + dd i - db i - dc i with he_def
  have hpZ : (8 : ℤ) < p := by exact_mod_cast hp
  have he : ∀ i, 4 * |e i| ≤ (p : ℤ) - 1 := by
    intro i
    have h1 : 8 * (da i : ℤ) < p := by exact_mod_cast hda i
    have h2 : 8 * (db i : ℤ) < p := by exact_mod_cast hdb i
    have h3 : 8 * (dc i : ℤ) < p := by exact_mod_cast hdc i
    have h4 : 8 * (dd i : ℤ) < p := by exact_mod_cast hdd i
    have z1 : (0 : ℤ) ≤ da i := by positivity
    have z2 : (0 : ℤ) ≤ db i := by positivity
    have z3 : (0 : ℤ) ≤ dc i := by positivity
    have z4 : (0 : ℤ) ≤ dd i := by positivity
    have : |e i| ≤ ((p : ℤ) - 1) / 4 := by
      rw [abs_le]; simp only [he_def]; constructor <;> omega
    omega
  have hsum : ∑ i ∈ range H, e i * (p : ℤ) ^ i = Lb + Lc - La - Ld := by
    unfold endpoint at h
    simp only [he_def, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    linarith
  have hpk : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by linarith) k
  have hΛ : 2 * |Lb + Lc - La - Ld| < (p : ℤ) ^ (k + 2) := by
    have h1 : |Lb + Lc - La - Ld| ≤ |Lb| + |Lc| + |La| + |Ld| := by
      have := abs_add_le (Lb + Lc - La) (-Ld)
      have := abs_add_le (Lb + Lc) (-La)
      have := abs_add_le Lb Lc
      simp only [abs_neg] at *
      rw [show Lb + Lc - La - Ld = Lb + Lc - La + -Ld by ring,
        show Lb + Lc - La = Lb + Lc + -La by ring] at *
      linarith
    have h2 : (p : ℤ) ^ (k + 2) = (p : ℤ) ^ k * ((p : ℤ) * p) := by ring
    rw [h2]
    have hpp : (16 : ℤ) ≤ (p : ℤ) * p := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hpp hpk.le]
  intro i hi hiH
  have := digits_vanish_of_sum_eq (p : ℤ) (by linarith) e he _ (k + 2) hΛ H hsum i hi hiH
  simp only [he_def] at this
  omega

/-! ## 3. Low parts in balanced base `p` with parity bits -/

/-- Parity bit `e_i ∈ {0,1}` of a digit. -/
def par (x : ℤ) : ℤ := x % 2

/-- Value of a digit vector: `Σ_{i<k} t_i p^i`. -/
def digitValue (p : ℤ) (k : ℕ) (t : ℕ → ℤ) : ℤ := ∑ i ∈ range k, t i * p ^ i

/-- The parity integer `e(n) = Σ_{i<k} e_i p^i`. -/
def parityValue (p : ℤ) (k : ℕ) (t : ℕ → ℤ) : ℤ := ∑ i ∈ range k, par (t i) * p ^ i

/-- Low part `L^σ = Σ_{i<k} ((σ t_i + e_i)/2) p^i` of codes.md §1 (each numerator is even). -/
def lowPart (p : ℤ) (k : ℕ) (σ : ℤ) (t : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range k, ((σ * t i + par (t i)) / 2) * p ^ i

theorem two_dvd_signed_add_par {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : ℤ) :
    2 ∣ σ * x + par x := by
  have h := Int.mul_ediv_add_emod x 2
  unfold par
  rcases hσ with rfl | rfl
  · exact ⟨x / 2 + x % 2, by linarith⟩
  · exact ⟨-(x / 2), by linarith⟩

theorem two_mul_term {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : ℤ) :
    2 * ((σ * x + par x) / 2) = σ * x + par x :=
  Int.mul_ediv_cancel' (two_dvd_signed_add_par hσ x)

/-- `2 L^σ = σ n + e(n)`, i.e. `L^σ = (σ n + e(n))/2` as in codes.md §1. -/
theorem two_mul_lowPart (p : ℤ) (k : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (t : ℕ → ℤ) :
    2 * lowPart p k σ t = σ * digitValue p k t + parityValue p k t := by
  unfold lowPart digitValue parityValue
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, two_mul_term hσ]
  ring

/-- The two endpoints of a row differ by its label: `L^+ - L^- = n`. -/
theorem lowPart_one_sub_lowPart_neg_one (p : ℤ) (k : ℕ) (t : ℕ → ℤ) :
    lowPart p k 1 t - lowPart p k (-1) t = digitValue p k t := by
  have h1 := two_mul_lowPart p k (Or.inl rfl) t
  have h2 := two_mul_lowPart p k (Or.inr rfl) t
  linarith

/-- An even digit sequence with entries below `2p` in absolute value, `p` odd, whose
base-`p` value vanishes, is identically zero. -/
theorem even_digits_eq_zero (p : ℤ) (hp : 3 ≤ p) (hodd : p % 2 = 1) :
    ∀ (k : ℕ) (T : ℕ → ℤ), (∀ i < k, 2 ∣ T i) → (∀ i < k, |T i| < 2 * p) →
      ∑ i ∈ range k, T i * p ^ i = 0 → ∀ i < k, T i = 0 := by
  intro k
  induction k with
  | zero => intro T _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro T hev hbd hsum
    rw [sum_range_succ'] at hsum
    have hsplit : ∑ i ∈ range k, T (i + 1) * p ^ (i + 1) =
        p * ∑ i ∈ range k, T (i + 1) * p ^ i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
    rw [hsplit, pow_zero, mul_one] at hsum
    have hT0 : T 0 = 0 := by
      have hdvd : p ∣ T 0 := ⟨-(∑ i ∈ range k, T (i + 1) * p ^ i), by linarith⟩
      obtain ⟨m, hm⟩ := hdvd
      have hb := hbd 0 (Nat.succ_pos k)
      rw [hm, abs_mul, abs_of_pos (by linarith : (0 : ℤ) < p)] at hb
      have hm2 : |m| < 2 := by nlinarith
      rw [abs_lt] at hm2
      have he := hev 0 (Nat.succ_pos k)
      rw [hm] at he
      have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl | rfl
      · exfalso; omega
      · simp [hm]
      · exfalso; omega
    rw [hT0, add_zero] at hsum
    have hrest : ∑ i ∈ range k, T (i + 1) * p ^ i = 0 := by
      rcases mul_eq_zero.mp hsum with h | h
      · omega
      · exact h
    have ih' := ih (fun i => T (i + 1)) (fun i hi => hev (i + 1) (by omega))
      (fun i hi => hbd (i + 1) (by omega)) hrest
    intro i hi
    rcases i with _ | i
    · exact hT0
    · exact ih' i (by omega)

theorem par_sub_self_dvd {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : ℤ) : 2 ∣ σ * x - par x := by
  have h := two_dvd_signed_add_par hσ x
  have h2 : 2 ∣ 2 * par x := dvd_mul_right 2 _
  have := dvd_sub h h2
  rwa [show σ * x + par x - 2 * par x = σ * x - par x by ring] at this

/-- codes.md §4: equality of differences of low parts, together with equality of the
differences of the parity vectors, forces the digit relation `t₁ - t₂ = t₃ - t₄` on the
signed balanced digit vectors. -/
theorem signed_digits_of_lowPart_eq (p : ℤ) (hp : 3 ≤ p) (hodd : p % 2 = 1) (k : ℕ)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1) (t₁ t₂ t₃ t₄ : ℕ → ℤ)
    (b₁ : ∀ i, 2 * |t₁ i| ≤ p - 1) (b₂ : ∀ i, 2 * |t₂ i| ≤ p - 1)
    (b₃ : ∀ i, 2 * |t₃ i| ≤ p - 1) (b₄ : ∀ i, 2 * |t₄ i| ≤ p - 1)
    (hlow : lowPart p k σ₁ t₁ - lowPart p k σ₂ t₂ = lowPart p k σ₃ t₃ - lowPart p k σ₄ t₄)
    (hpar : ∀ i < k, par (t₁ i) - par (t₂ i) = par (t₃ i) - par (t₄ i)) :
    ∀ i < k, σ₁ * t₁ i - σ₂ * t₂ i = σ₃ * t₃ i - σ₄ * t₄ i := by
  set T : ℕ → ℤ := fun i => σ₁ * t₁ i - σ₂ * t₂ i - σ₃ * t₃ i + σ₄ * t₄ i with hT
  have hsum : ∑ i ∈ range k, T i * p ^ i = 0 := by
    have e1 := two_mul_lowPart p k h₁ t₁
    have e2 := two_mul_lowPart p k h₂ t₂
    have e3 := two_mul_lowPart p k h₃ t₃
    have e4 := two_mul_lowPart p k h₄ t₄
    have hP : parityValue p k t₁ - parityValue p k t₂ - parityValue p k t₃ +
        parityValue p k t₄ = 0 := by
      unfold parityValue
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_eq_zero fun i hi => ?_
      have := hpar i (mem_range.mp hi)
      linear_combination p ^ i * this
    have hval : ∑ i ∈ range k, T i * p ^ i = σ₁ * digitValue p k t₁ -
        σ₂ * digitValue p k t₂ - σ₃ * digitValue p k t₃ + σ₄ * digitValue p k t₄ := by
      unfold digitValue
      simp only [hT, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_; ring
    rw [hval]
    linarith
  have habs : ∀ {σ : ℤ}, (σ = 1 ∨ σ = -1) → ∀ x : ℤ, |σ * x| = |x| := by
    intro σ hσ x; rcases hσ with rfl | rfl <;> simp
  have hev : ∀ i < k, 2 ∣ T i := by
    intro i hi
    have d1 := par_sub_self_dvd h₁ (t₁ i)
    have d2 := par_sub_self_dvd h₂ (t₂ i)
    have d3 := par_sub_self_dvd h₃ (t₃ i)
    have d4 := par_sub_self_dvd h₄ (t₄ i)
    have hp' := hpar i hi
    have : T i = (σ₁ * t₁ i - par (t₁ i)) - (σ₂ * t₂ i - par (t₂ i)) -
        (σ₃ * t₃ i - par (t₃ i)) + (σ₄ * t₄ i - par (t₄ i)) := by
      simp only [hT]; linarith
    rw [this]
    exact dvd_add (dvd_sub (dvd_sub d1 d2) d3) d4
  have hbd : ∀ i < k, |T i| < 2 * p := by
    intro i _
    have a1 := habs h₁ (t₁ i); have a2 := habs h₂ (t₂ i)
    have a3 := habs h₃ (t₃ i); have a4 := habs h₄ (t₄ i)
    have c1 := b₁ i; have c2 := b₂ i; have c3 := b₃ i; have c4 := b₄ i
    have tri : |T i| ≤ |σ₁ * t₁ i| + |σ₂ * t₂ i| + |σ₃ * t₃ i| + |σ₄ * t₄ i| := by
      simp only [hT]
      have := abs_add_le (σ₁ * t₁ i - σ₂ * t₂ i - σ₃ * t₃ i) (σ₄ * t₄ i)
      have := abs_sub (σ₁ * t₁ i - σ₂ * t₂ i) (σ₃ * t₃ i)
      have := abs_sub (σ₁ * t₁ i) (σ₂ * t₂ i)
      linarith
    linarith
  have hz := even_digits_eq_zero p hp hodd k T hev hbd hsum
  intro i hi
  have := hz i hi
  simp only [hT] at this
  linarith

/-! ## 4. Residue classes modulo an odd `q` fix the sign pattern -/

theorem two_mul_eq_zero_of_odd {q : ℕ} (hq : Odd q) {x : ZMod q} (h : 2 * x = 0) : x = 0 := by
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  have hu : IsUnit ((2 : ℕ) : ZMod q) := (ZMod.unitOfCoprime 2 hcop).isUnit
  have hu' : IsUnit (2 : ZMod q) := by exact_mod_cast hu
  exact (hu'.mul_right_eq_zero).mp h

/-- codes.md §4.  Suppose the labels of the first pair share a nonzero residue vector `r`
of their digits modulo an odd `q`, those of the second pair share a nonzero residue vector
`r'`, and the signed digit relation `σ₁t₁ - σ₂t₂ = σ₃t₃ - σ₄t₄` holds.  Then the first pair
has equal signs iff the second pair does. -/
theorem sign_pattern_iff_of_residue_class {q : ℕ} (hq : Odd q) {ι : Type*}
    (r r' : ι → ZMod q) (hr : r ≠ 0) (hr' : r' ≠ 0)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1) (t₁ t₂ t₃ t₄ : ι → ℤ)
    (c₁ : ∀ i, (t₁ i : ZMod q) = r i) (c₂ : ∀ i, (t₂ i : ZMod q) = r i)
    (c₃ : ∀ i, (t₃ i : ZMod q) = r' i) (c₄ : ∀ i, (t₄ i : ZMod q) = r' i)
    (hrel : ∀ i, σ₁ * t₁ i - σ₂ * t₂ i = σ₃ * t₃ i - σ₄ * t₄ i) :
    (σ₁ = σ₂ ↔ σ₃ = σ₄) := by
  have key : ∀ i, ((σ₁ - σ₂ : ℤ) : ZMod q) * r i = ((σ₃ - σ₄ : ℤ) : ZMod q) * r' i := by
    intro i
    have := congrArg (fun z : ℤ => (z : ZMod q)) (hrel i)
    push_cast at this
    rw [c₁, c₂, c₃, c₄] at this
    push_cast
    linear_combination this
  constructor
  · intro he
    by_contra hne
    apply hr'
    funext i
    have k := key i
    rw [he, sub_self] at k
    have : (σ₃ - σ₄ = 2 ∨ σ₃ - σ₄ = -2) := by
      rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> simp_all
    have h2 : 2 * r' i = 0 := by
      rcases this with h | h
      · rw [h] at k; push_cast at k; linear_combination -k
      · rw [h] at k; push_cast at k; linear_combination k
    simpa using two_mul_eq_zero_of_odd hq h2
  · intro he
    by_contra hne
    apply hr
    funext i
    have k := key i
    rw [he, sub_self] at k
    have : (σ₁ - σ₂ = 2 ∨ σ₁ - σ₂ = -2) := by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all
    have h2 : 2 * r i = 0 := by
      rcases this with h | h
      · rw [h] at k; push_cast at k; linear_combination k
      · rw [h] at k; push_cast at k; linear_combination -k
    simpa using two_mul_eq_zero_of_odd hq h2

/-! ## 5. The three field tests -/

section Tests

variable {E F : Type*} [AddCommGroup E] [Field F]

/-- A square test `A = U²`: equality of the differences of test values on two pairs with
the same difference `D` gives `U(D) U(W) = 0`, where `W` is the difference of pair sums. -/
theorem square_test_eq (u : E →+ F) (w₁ w₂ w₃ w₄ : E) (hD : w₁ - w₂ = w₃ - w₄)
    (h : u w₁ ^ 2 - u w₂ ^ 2 = u w₃ ^ 2 - u w₄ ^ 2) :
    u (w₁ - w₂) * u ((w₁ + w₂) - (w₃ + w₄)) = 0 := by
  have hd : u w₁ - u w₂ = u w₃ - u w₄ := by rw [← map_sub, ← map_sub, hD]
  simp only [map_sub, map_add]
  linear_combination h - (u w₃ + u w₄) * hd

/-- A product test `C = U V`: `U(D) V(W) + V(D) U(W) = 0`. -/
theorem product_test_eq (u v : E →+ F) (w₁ w₂ w₃ w₄ : E) (hD : w₁ - w₂ = w₃ - w₄)
    (h : u w₁ * v w₁ - u w₂ * v w₂ = u w₃ * v w₃ - u w₄ * v w₄) :
    u (w₁ - w₂) * v ((w₁ + w₂) - (w₃ + w₄)) + v (w₁ - w₂) * u ((w₁ + w₂) - (w₃ + w₄)) = 0 := by
  have ha : u w₁ - u w₂ = u w₃ - u w₄ := by rw [← map_sub, ← map_sub, hD]
  have hb : v w₁ - v w₂ = v w₃ - v w₄ := by rw [← map_sub, ← map_sub, hD]
  simp only [map_sub, map_add]
  linear_combination 2 * h - (v w₃ + v w₄) * ha - (u w₃ + u w₄) * hb

variable {FA FB FC G : Type*} [Field FA] [Field FB] [Field FC] [AddCommGroup G]

/-- **Same level** (codes.md §4; the same algebra appears in nearby.md §1).  With the prefix properties
`ker U_A ⊆ ker U_C`, `ker V_B ⊆ ker V_C` and the injectivity `ker U_C ∩ ker V_C = 0`,
each test having its own field, agreement of all three tests on two pairs with the same nonzero difference forces equal
pair sums. -/
theorem three_tests_same_level (uA : E →+ FA) (vB : E →+ FB) (uC vC : E →+ FC)
    (hAC : ∀ x, uA x = 0 → uC x = 0) (hBC : ∀ x, vB x = 0 → vC x = 0)
    (hCinj : ∀ x, uC x = 0 → vC x = 0 → x = 0)
    (w₁ w₂ w₃ w₄ : E) (hD : w₁ - w₂ = w₃ - w₄) (hne : w₁ ≠ w₂)
    (hA : uA w₁ ^ 2 - uA w₂ ^ 2 = uA w₃ ^ 2 - uA w₄ ^ 2)
    (hB : vB w₁ ^ 2 - vB w₂ ^ 2 = vB w₃ ^ 2 - vB w₄ ^ 2)
    (hC : uC w₁ * vC w₁ - uC w₂ * vC w₂ = uC w₃ * vC w₃ - uC w₄ * vC w₄) :
    w₁ + w₂ = w₃ + w₄ := by
  set D := w₁ - w₂ with hDdef
  set W := (w₁ + w₂) - (w₃ + w₄) with hWdef
  have eA := square_test_eq uA w₁ w₂ w₃ w₄ hD hA
  have eB := square_test_eq vB w₁ w₂ w₃ w₄ hD hB
  have eC := product_test_eq uC vC w₁ w₂ w₃ w₄ hD hC
  rw [← hDdef, ← hWdef] at eA eB eC
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  suffices hW : W = 0 from sub_eq_zero.mp hW
  by_cases hUA : uA D = 0
  · have hUC : uC D = 0 := hAC D hUA
    have hVC : vC D ≠ 0 := fun h => hD0 (hCinj D hUC h)
    have hVB : vB D ≠ 0 := fun h => hVC (hBC D h)
    have hVBW : vB W = 0 := (mul_eq_zero.mp eB).resolve_left hVB
    have hVCW : vC W = 0 := hBC W hVBW
    rw [hUC, zero_mul, zero_add] at eC
    have hUCW : uC W = 0 := (mul_eq_zero.mp eC).resolve_left hVC
    exact hCinj W hUCW hVCW
  · by_cases hVB : vB D = 0
    · have hVC : vC D = 0 := hBC D hVB
      have hUC : uC D ≠ 0 := fun h => hD0 (hCinj D h hVC)
      have hUAW : uA W = 0 := (mul_eq_zero.mp eA).resolve_left hUA
      have hUCW : uC W = 0 := hAC W hUAW
      rw [hVC, zero_mul, add_zero] at eC
      have hVCW : vC W = 0 := (mul_eq_zero.mp eC).resolve_left hUC
      exact hCinj W hUCW hVCW
    · have hUAW : uA W = 0 := (mul_eq_zero.mp eA).resolve_left hUA
      have hVBW : vB W = 0 := (mul_eq_zero.mp eB).resolve_left hVB
      exact hCinj W (hAC W hUAW) (hBC W hVBW)

/-- **Different levels, tests `A,B` shared** (codes.md §4): if both shared projections of
`W` are nonzero, agreement of the two tests forces `D = 0`. -/
theorem tests_AB_force_trivial (uA : E →+ FA) (vB : E →+ FB) (uC vC : E →+ G)
    (hAC : ∀ x, uA x = 0 → uC x = 0) (hBC : ∀ x, vB x = 0 → vC x = 0)
    (hCinj : ∀ x, uC x = 0 → vC x = 0 → x = 0)
    (w₁ w₂ w₃ w₄ : E) (hD : w₁ - w₂ = w₃ - w₄)
    (hA : uA w₁ ^ 2 - uA w₂ ^ 2 = uA w₃ ^ 2 - uA w₄ ^ 2)
    (hB : vB w₁ ^ 2 - vB w₂ ^ 2 = vB w₃ ^ 2 - vB w₄ ^ 2)
    (hWA : uA ((w₁ + w₂) - (w₃ + w₄)) ≠ 0) (hWB : vB ((w₁ + w₂) - (w₃ + w₄)) ≠ 0) :
    w₁ = w₂ := by
  have eA := square_test_eq uA w₁ w₂ w₃ w₄ hD hA
  have eB := square_test_eq vB w₁ w₂ w₃ w₄ hD hB
  have h1 := (mul_eq_zero.mp eA).resolve_right hWA
  have h2 := (mul_eq_zero.mp eB).resolve_right hWB
  exact sub_eq_zero.mp (hCinj _ (hAC _ h1) (hBC _ h2))

/-- **Different levels, tests `A,C` shared** (codes.md §4). -/
theorem tests_AC_force_trivial (uA : E →+ FA) (uC vC : E →+ FC)
    (hAC : ∀ x, uA x = 0 → uC x = 0) (hCinj : ∀ x, uC x = 0 → vC x = 0 → x = 0)
    (w₁ w₂ w₃ w₄ : E) (hD : w₁ - w₂ = w₃ - w₄)
    (hA : uA w₁ ^ 2 - uA w₂ ^ 2 = uA w₃ ^ 2 - uA w₄ ^ 2)
    (hC : uC w₁ * vC w₁ - uC w₂ * vC w₂ = uC w₃ * vC w₃ - uC w₄ * vC w₄)
    (hWA : uA ((w₁ + w₂) - (w₃ + w₄)) ≠ 0) (hWC : uC ((w₁ + w₂) - (w₃ + w₄)) ≠ 0) :
    w₁ = w₂ := by
  have eA := square_test_eq uA w₁ w₂ w₃ w₄ hD hA
  have eC := product_test_eq uC vC w₁ w₂ w₃ w₄ hD hC
  have h1 := (mul_eq_zero.mp eA).resolve_right hWA
  have h2 := hAC _ h1
  rw [h2, zero_mul, zero_add] at eC
  have h3 := (mul_eq_zero.mp eC).resolve_right hWC
  exact sub_eq_zero.mp (hCinj _ h2 h3)

/-- **Different levels, tests `B,C` shared** (codes.md §4). -/
theorem tests_BC_force_trivial (vB : E →+ FB) (uC vC : E →+ FC)
    (hBC : ∀ x, vB x = 0 → vC x = 0) (hCinj : ∀ x, uC x = 0 → vC x = 0 → x = 0)
    (w₁ w₂ w₃ w₄ : E) (hD : w₁ - w₂ = w₃ - w₄)
    (hB : vB w₁ ^ 2 - vB w₂ ^ 2 = vB w₃ ^ 2 - vB w₄ ^ 2)
    (hC : uC w₁ * vC w₁ - uC w₂ * vC w₂ = uC w₃ * vC w₃ - uC w₄ * vC w₄)
    (hWB : vB ((w₁ + w₂) - (w₃ + w₄)) ≠ 0) (hWC : vC ((w₁ + w₂) - (w₃ + w₄)) ≠ 0) :
    w₁ = w₂ := by
  have eB := square_test_eq vB w₁ w₂ w₃ w₄ hD hB
  have eC := product_test_eq uC vC w₁ w₂ w₃ w₄ hD hC
  have h1 := (mul_eq_zero.mp eB).resolve_right hWB
  have h2 := hBC _ h1
  rw [h2, zero_mul, add_zero] at eC
  have h3 := (mul_eq_zero.mp eC).resolve_right hWC
  exact sub_eq_zero.mp (hCinj _ h3 h2)

end Tests

/-! ## 6. Balanced expansions, tags and tagged projections -/

theorem abs_signed {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : ℤ) : |σ * x| = |x| := by
  rcases hσ with rfl | rfl <;> simp

/-- `t` is the balanced base-`p` expansion of the positive integer `n`, and `n` has level
`k`: digits of absolute value at most `(p-1)/2`, positive leading digit in position `k`
(index `k-1` here), zero beyond it. -/
structure IsBalancedExpansion (p : ℕ) (k : ℕ) (t : ℕ → ℤ) (n : ℕ) : Prop where
  bound : ∀ i, 2 * |t i| ≤ (p : ℤ) - 1
  zero : ∀ i, k ≤ i → t i = 0
  lev_pos : 0 < k
  lead : 0 < t (k - 1)
  value : digitValue p k t = n

theorem two_mul_abs_digitValue_le (p : ℤ) (hp : 1 ≤ p) (t : ℕ → ℤ)
    (ht : ∀ i, 2 * |t i| ≤ p - 1) (n : ℕ) : 2 * |digitValue p n t| ≤ p ^ n - 1 := by
  unfold digitValue
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hpn : 0 ≤ p ^ n := pow_nonneg (by linarith) n
    have h1 := abs_add_le (∑ i ∈ range n, t i * p ^ i) (t n * p ^ n)
    have h2 : |t n * p ^ n| = |t n| * p ^ n := by rw [abs_mul, abs_of_nonneg hpn]
    have h4 : 2 * (|t n| * p ^ n) ≤ (p - 1) * p ^ n := by nlinarith [ht n]
    rw [pow_succ]
    nlinarith

theorem digitValue_extend (p : ℤ) {k K : ℕ} (hkK : k ≤ K) (t : ℕ → ℤ)
    (h0 : ∀ i, k ≤ i → t i = 0) : digitValue p K t = digitValue p k t := by
  unfold digitValue
  refine (sum_subset (range_subset_range.mpr hkK) fun i _ hi => ?_).symm
  rw [h0 i (by simpa using hi), zero_mul]

theorem lowPart_extend (p : ℤ) {k K : ℕ} (hkK : k ≤ K) (σ : ℤ) (t : ℕ → ℤ)
    (h0 : ∀ i, k ≤ i → t i = 0) : lowPart p K σ t = lowPart p k σ t := by
  unfold lowPart
  refine (sum_subset (range_subset_range.mpr hkK) fun i _ hi => ?_).symm
  rw [h0 i (by simpa using hi)]
  simp [par]

namespace IsBalancedExpansion

variable {p k l : ℕ} {t s : ℕ → ℤ} {n m : ℕ}

theorem two_mul_le (h : IsBalancedExpansion p k t n) (hp : 1 ≤ p) :
    2 * (n : ℤ) ≤ (p : ℤ) ^ k - 1 := by
  have := two_mul_abs_digitValue_le p (by exact_mod_cast hp) t h.bound k
  rw [h.value] at this
  have h2 := le_abs_self (n : ℤ)
  linarith

theorem lt_two_mul (h : IsBalancedExpansion p k t n) (hp : 1 ≤ p) :
    (p : ℤ) ^ (k - 1) < 2 * (n : ℤ) := by
  have h1 := two_mul_abs_digitValue_le p (by exact_mod_cast hp) t h.bound (k - 1)
  have hk : k = k - 1 + 1 := by have := h.lev_pos; omega
  have hv := h.value
  rw [hk] at hv
  unfold digitValue at hv h1
  rw [sum_range_succ] at hv
  have h2 := neg_abs_le (∑ i ∈ range (k - 1), t i * (p : ℤ) ^ i)
  have hpos : (0 : ℤ) < (p : ℤ) ^ (k - 1) := pow_pos (by exact_mod_cast hp) _
  have h3 := h.lead
  have h4 : (p : ℤ) ^ (k - 1) ≤ t (k - 1) * (p : ℤ) ^ (k - 1) := by nlinarith
  linarith

theorem pos (h : IsBalancedExpansion p k t n) (hp : 1 ≤ p) : (0 : ℤ) < n := by
  have h1 := h.lt_two_mul hp
  have hpos : (0 : ℤ) < (p : ℤ) ^ (k - 1) := pow_pos (by exact_mod_cast hp) _
  linarith

/-- Every label of a higher level exceeds every label of a lower level. -/
theorem lt_of_level_lt (h : IsBalancedExpansion p k t n) (h' : IsBalancedExpansion p l s m)
    (hp : 1 ≤ p) (hlk : l < k) : (m : ℤ) < n := by
  have h1 := h.lt_two_mul hp
  have h2 := h'.two_mul_le hp
  have h3 : (p : ℤ) ^ l ≤ (p : ℤ) ^ (k - 1) :=
    pow_le_pow_right₀ (by exact_mod_cast hp) (by omega)
  linarith

end IsBalancedExpansion

/-- Two signed labels with the same signed digits are the same label with the same sign. -/
theorem signed_label_eq {p k l n m K : ℕ} {t s : ℕ → ℤ} {σ τ : ℤ} (hp : 1 ≤ p)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (h : IsBalancedExpansion p k t n) (h' : IsBalancedExpansion p l s m)
    (hk : k ≤ K) (hl : l ≤ K) (heq : ∀ i < K, σ * t i = τ * s i) : n = m ∧ σ = τ := by
  have e : σ * (n : ℤ) = τ * m := by
    rw [← h.value, ← h'.value, ← digitValue_extend p hk t h.zero,
      ← digitValue_extend p hl s h'.zero]
    unfold digitValue
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    linear_combination (p : ℤ) ^ i * heq i (mem_range.mp hi)
  have a := h.pos hp
  have b := h'.pos hp
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> constructor <;> omega

theorem sum_digits_eq_mod (n R : ℕ) : ∀ c, ∑ i ∈ range c, n / R ^ i % R * R ^ i = n % R ^ c := by
  intro c
  induction c with
  | zero => simp [Nat.mod_one]
  | succ c ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]; ring

section Tagged

variable {p : ℕ} [Fact p.Prime]

/-- The level tag `τ(k)`: a `1` followed by the `h` ordinary base-`p` digits of `k`. -/
def tag (p h k : ℕ) : Fin (h + 1) → ZMod p :=
  Fin.cons 1 fun i : Fin h => ((k / p ^ (i : ℕ) % p : ℕ) : ZMod p)

omit [Fact p.Prime] in
theorem tag_injective {h k l : ℕ} (hk : k < p ^ h) (hl : l < p ^ h)
    (e : tag p h k = tag p h l) : k = l := by
  have hd : ∀ i < h, k / p ^ i % p = l / p ^ i % p := by
    intro i hi
    have := congrFun e (Fin.succ ⟨i, hi⟩)
    simp only [tag, Fin.cons_succ] at this
    rw [ZMod.natCast_eq_natCast_iff'] at this
    simpa using this
  rw [← Nat.mod_eq_of_lt hk, ← Nat.mod_eq_of_lt hl, ← sum_digits_eq_mod, ← sum_digits_eq_mod]
  exact sum_congr rfl fun i hi => by rw [hd i (mem_range.mp hi)]

/-- Tags of distinct levels are linearly independent (codes.md §2). -/
theorem tag_independent {h k l : ℕ} (hk : k < p ^ h) (hl : l < p ^ h) (hkl : k ≠ l)
    {a b : ZMod p} (e : a • tag p h k + b • tag p h l = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrFun e 0
  simp only [tag, Pi.add_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one,
    Pi.zero_apply] at h0
  have hb : b = -a := by linear_combination h0
  have ha : a = 0 := by
    by_contra hne
    apply hkl
    apply tag_injective hk hl
    rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at e
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left hne)
  exact ⟨ha, by rw [hb, ha, neg_zero]⟩

/-- The first `r` rows of a global list `R` of linear functionals (row `j` has coefficients
`R j 0, R j 1, …`), applied to digit vectors of length `k`. -/
def rowMap (R : ℕ → ℕ → ZMod p) (r k : ℕ) : (Fin k → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) :=
  LinearMap.pi fun j => ∑ i : Fin k, (R j i) • LinearMap.proj i

theorem rowMap_apply (R : ℕ → ℕ → ZMod p) (r k : ℕ) (x : Fin k → ZMod p) (j : Fin r) :
    rowMap R r k x j = ∑ i : Fin k, R j i * x i := by
  simp [rowMap, LinearMap.sum_apply]

/-- Digits (times a sign) reduced modulo `p`, restricted to the first `k` positions. -/
def vec (p k : ℕ) (σ : ℤ) (t : ℕ → ℤ) : Fin k → ZMod p := fun i => ((σ * t i : ℤ) : ZMod p)

theorem rowMap_vec_extend (R : ℕ → ℕ → ZMod p) (r : ℕ) {k K : ℕ} (hkK : k ≤ K) (σ : ℤ)
    (t : ℕ → ℤ) (h0 : ∀ i, k ≤ i → t i = 0) :
    rowMap R r K (vec p K σ t) = rowMap R r k (vec p k σ t) := by
  funext j
  rw [rowMap_apply, rowMap_apply]
  simp only [vec]
  rw [Fin.sum_univ_eq_sum_range (fun i => R j i * ((σ * t i : ℤ) : ZMod p)) K,
    Fin.sum_univ_eq_sum_range (fun i => R j i * ((σ * t i : ℤ) : ZMod p)) k]
  refine (sum_subset (range_subset_range.mpr hkK) fun i _ hi => ?_).symm
  rw [h0 i (by simpa using hi)]; simp

/-- Prefix property of a global row list. -/
theorem rowMap_prefix (R : ℕ → ℕ → ZMod p) {r r' k : ℕ} (hr : r ≤ r') {x : Fin k → ZMod p}
    (h : rowMap R r' k x = 0) : rowMap R r k x = 0 := by
  funext j
  have := congrFun h ⟨j, lt_of_lt_of_le j.2 hr⟩
  rw [rowMap_apply] at this ⊢
  exact this

variable {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- An isomorphism from (ordinary outputs, tag) to the field. -/
abbrev TagIso (p : ℕ) [Fact p.Prime] (r h : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F] :=
  ((Fin r → ZMod p) × (Fin (h + 1) → ZMod p)) ≃ₗ[ZMod p] F

/-- The field element `U(n)` attached to a label of level `k` with digits `t`: the first `r`
rows applied to `t`, with the tag `τ(k)` appended, mapped to the field (codes.md §2). -/
def fieldInput {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k : ℕ) (t : ℕ → ℤ) : F :=
  φ (rowMap R r k (vec p k 1 t), tag p h k)

/-- The projection on (digits, signed coefficient of the tag) at a single level `k`. -/
def oneLevelMap {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k : ℕ) :
    ((Fin k → ZMod p) × ZMod p) →ₗ[ZMod p] F :=
  φ.toLinearMap ∘ₗ (rowMap R r k).prodMap (LinearMap.toSpanSingleton (ZMod p) _ (tag p h k))

/-- The projection on (digits, coefficient of `τ(k)`, coefficient of `τ(l)`). -/
def twoLevelMap {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k l : ℕ) :
    ((Fin k → ZMod p) × ZMod p × ZMod p) →ₗ[ZMod p] F :=
  φ.toLinearMap ∘ₗ (rowMap R r k).prodMap
    ((LinearMap.toSpanSingleton (ZMod p) _ (tag p h k)).coprod
      (LinearMap.toSpanSingleton (ZMod p) _ (tag p h l)))

theorem oneLevelMap_apply {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k : ℕ)
    (x : (Fin k → ZMod p) × ZMod p) :
    oneLevelMap φ R k x = φ (rowMap R r k x.1, x.2 • tag p h k) := rfl

theorem twoLevelMap_apply {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k l : ℕ)
    (x : (Fin k → ZMod p) × ZMod p × ZMod p) :
    twoLevelMap φ R k l x =
      φ (rowMap R r k x.1, x.2.1 • tag p h k + x.2.2 • tag p h l) := rfl

theorem oneLevelMap_eq_zero {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k : ℕ)
    (x : (Fin k → ZMod p) × ZMod p) :
    oneLevelMap φ R k x = 0 ↔ rowMap R r k x.1 = 0 ∧ x.2 = 0 := by
  rw [oneLevelMap_apply, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
  refine and_congr_right fun _ => ⟨fun e => ?_, fun e => by rw [e, zero_smul]⟩
  have := congrFun e 0
  simpa [tag] using this

theorem twoLevelMap_eq_zero {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) {k l : ℕ}
    (hk : k < p ^ h) (hl : l < p ^ h) (hkl : k ≠ l)
    (x : (Fin k → ZMod p) × ZMod p × ZMod p) :
    twoLevelMap φ R k l x = 0 ↔ rowMap R r k x.1 = 0 ∧ x.2 = 0 := by
  rw [twoLevelMap_apply, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
  refine and_congr_right fun _ => ⟨fun e => ?_, fun e => by rw [e]; simp⟩
  obtain ⟨a, b⟩ := tag_independent hk hl hkl e
  exact Prod.ext a b

theorem signed_pair {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k : ℕ) (σ : ℤ)
    (t : ℕ → ℤ) : φ (rowMap R r k (vec p k σ t), (σ : ZMod p) • tag p h k) =
      (σ : ZMod p) • fieldInput φ R k t := by
  have : vec p k σ t = (σ : ZMod p) • vec p k 1 t := by
    funext i; simp [vec]
  rw [this, map_smul, fieldInput, ← map_smul φ, Prod.smul_mk]

theorem oneLevelMap_signed {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k : ℕ) (σ : ℤ)
    (t : ℕ → ℤ) : oneLevelMap φ R k (vec p k σ t, (σ : ZMod p)) =
      (σ : ZMod p) • fieldInput φ R k t := signed_pair φ R k σ t

theorem twoLevelMap_signed_left {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k l : ℕ)
    (σ : ℤ) (t : ℕ → ℤ) : twoLevelMap φ R k l (vec p k σ t, (σ : ZMod p), 0) =
      (σ : ZMod p) • fieldInput φ R k t := by
  rw [twoLevelMap_apply, zero_smul, add_zero, signed_pair]

theorem twoLevelMap_signed_right {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) {k l : ℕ}
    (hlk : l ≤ k) (σ : ℤ) (t : ℕ → ℤ) (h0 : ∀ i, l ≤ i → t i = 0) :
    twoLevelMap φ R k l (vec p k σ t, 0, (σ : ZMod p)) =
      (σ : ZMod p) • fieldInput φ R l t := by
  rw [twoLevelMap_apply, zero_smul, zero_add]
  simp only
  rw [rowMap_vec_extend R r hlk σ t h0, signed_pair]

theorem signed_mul {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x y : F) :
    ((σ : ZMod p) • x) * ((σ : ZMod p) • y) = x * y := by
  rcases hσ with rfl | rfl <;> simp

theorem signed_sq {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : F) :
    ((σ : ZMod p) • x) ^ 2 = x ^ 2 := by
  rw [pow_two, pow_two, signed_mul hσ]

/-! ## 7. Close levels: the algebra of codes.md §4 with level tags -/

/-- Signed balanced digits are determined by their residues modulo `p`. -/
theorem digits_eq_of_vec_eq {k : ℕ} {σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    {t s : ℕ → ℤ} (bt : ∀ i, 2 * |t i| ≤ (p : ℤ) - 1) (bs : ∀ i, 2 * |s i| ≤ (p : ℤ) - 1)
    (h : vec p k σ t = vec p k τ s) : ∀ i < k, σ * t i = τ * s i := by
  intro i hi
  have e := congrFun h ⟨i, hi⟩
  simp only [vec] at e
  have h0 : ((σ * t i - τ * s i : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, e, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hb : |σ * t i - τ * s i| < p := by
    have a1 := abs_signed hσ (t i)
    have a2 := abs_signed hτ (s i)
    have := abs_sub (σ * t i) (τ * s i)
    have c1 := bt i
    have c2 := bs i
    linarith
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h0 hb)

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

/-- The square test `U(n)²` is common to levels `k, l` and has equal differences on the pairs
`(t₁,t₂)` of level `k` and `(t₃,t₄)` of level `l`. -/
def SquareAgree {r h : ℕ} (φ : TagIso p r h F) (R : ℕ → ℕ → ZMod p) (k l : ℕ)
    (t₁ t₂ t₃ t₄ : ℕ → ℤ) : Prop :=
  (k < p ^ h ∧ l < p ^ h) ∧
    fieldInput φ R k t₁ ^ 2 - fieldInput φ R k t₂ ^ 2 =
      fieldInput φ R l t₃ ^ 2 - fieldInput φ R l t₄ ^ 2

/-- The product test `U(n)V(n)` is common to levels `k, l` and has equal differences. -/
def ProductAgree {r h : ℕ} (φ ψ : TagIso p r h F) (U V : ℕ → ℕ → ZMod p) (k l : ℕ)
    (t₁ t₂ t₃ t₄ : ℕ → ℤ) : Prop :=
  (k < p ^ h ∧ l < p ^ h) ∧
    fieldInput φ U k t₁ * fieldInput ψ V k t₁ - fieldInput φ U k t₂ * fieldInput ψ V k t₂ =
      fieldInput φ U l t₃ * fieldInput ψ V l t₃ - fieldInput φ U l t₄ * fieldInput ψ V l t₄

/-- Level `k` is good for test `C`: the first `r` rows of `U` and of `V` are jointly
injective on digit vectors of length `k`. -/
def JointlyInjective (U V : ℕ → ℕ → ZMod p) (r k : ℕ) : Prop :=
  ∀ x : Fin k → ZMod p, rowMap U r k x = 0 → rowMap V r k x = 0 → x = 0

/-- **Close levels, algebraic core** (codes.md §4).  Labels `n₁,n₂` have level `k` and labels
`n₃,n₄` have level `l ≤ k`.  Within each pair the digit vectors agree modulo the odd number
`q` and are nonzero there.  The signed digit relation `σ₁t₁-σ₂t₂ = σ₃t₃-σ₄t₄` holds, two of
the three tagged tests are common and agree, and all three agree if `k = l`.  Then the
relation is trivial.  The orientation of the signs, the cancellation of the tags and the
nonvanishing of the shared projections of `W` are proved here, not assumed. -/
theorem close_levels_core (hp2 : p ≠ 2) {q : ℕ} (hq : Odd q)
    {FA FB FC : Type*} [Field FA] [Algebra (ZMod p) FA] [Field FB] [Algebra (ZMod p) FB]
    [Field FC] [Algebra (ZMod p) FC] {rA hA rB hB rC hC : ℕ}
    (φA : TagIso p rA hA FA) (φB : TagIso p rB hB FB) (φC ψC : TagIso p rC hC FC)
    (U V : ℕ → ℕ → ZMod p) (hrA : rC ≤ rA) (hrB : rC ≤ rB) {k l : ℕ} (hlk : l ≤ k)
    (hgood : JointlyInjective U V rC k)
    {n₁ n₂ n₃ n₄ : ℕ} {t₁ t₂ t₃ t₄ : ℕ → ℤ}
    (e₁ : IsBalancedExpansion p k t₁ n₁) (e₂ : IsBalancedExpansion p k t₂ n₂)
    (e₃ : IsBalancedExpansion p l t₃ n₃) (e₄ : IsBalancedExpansion p l t₄ n₄)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (c₁₂ : ∀ i, (t₁ i : ZMod q) = t₂ i) (c₃₄ : ∀ i, (t₃ i : ZMod q) = t₄ i)
    (z₁ : ∃ i, (t₁ i : ZMod q) ≠ 0) (z₃ : ∃ i, (t₃ i : ZMod q) ≠ 0)
    (hrel : ∀ i, σ₁ * t₁ i - σ₂ * t₂ i = σ₃ * t₃ i - σ₄ * t₄ i)
    (hshared : (SquareAgree φA U k l t₁ t₂ t₃ t₄ ∧ SquareAgree φB V k l t₁ t₂ t₃ t₄) ∨
      (SquareAgree φA U k l t₁ t₂ t₃ t₄ ∧ ProductAgree φC ψC U V k l t₁ t₂ t₃ t₄) ∨
      (SquareAgree φB V k l t₁ t₂ t₃ t₄ ∧ ProductAgree φC ψC U V k l t₁ t₂ t₃ t₄))
    (hsame : k = l → SquareAgree φA U k l t₁ t₂ t₃ t₄ ∧ SquareAgree φB V k l t₁ t₂ t₃ t₄ ∧
      ProductAgree φC ψC U V k l t₁ t₂ t₃ t₄) :
    (n₁ = n₂ ∧ σ₁ = σ₂) ∨ ((n₁ = n₃ ∧ σ₁ = σ₃) ∧ (n₂ = n₄ ∧ σ₂ = σ₄)) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  by_cases hD0 : vec p k σ₁ t₁ = vec p k σ₂ t₂
  · exact Or.inl (signed_label_eq hp1 h₁ h₂ e₁ e₂ le_rfl le_rfl
      (digits_eq_of_vec_eq h₁ h₂ e₁.bound e₂.bound hD0))
  -- the scalar difference of signed labels
  have hscal : σ₁ * (n₁ : ℤ) - σ₂ * n₂ = σ₃ * n₃ - σ₄ * n₄ := by
    rw [← e₁.value, ← e₂.value, ← e₃.value, ← e₄.value,
      ← digitValue_extend p hlk t₃ e₃.zero, ← digitValue_extend p hlk t₄ e₄.zero]
    unfold digitValue
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    linear_combination (p : ℤ) ^ i * hrel i
  have p₁ := e₁.pos hp1
  have p₂ := e₂.pos hp1
  have p₃ := e₃.pos hp1
  have p₄ := e₄.pos hp1
  -- residue classes fix the sign pattern
  have hpat : σ₁ = σ₂ ↔ σ₃ = σ₄ :=
    sign_pattern_iff_of_residue_class hq (fun i => (t₁ i : ZMod q)) (fun i => (t₃ i : ZMod q))
      (fun h => z₁.elim fun i hi => hi (congrFun h i))
      (fun h => z₃.elim fun i hi => hi (congrFun h i)) h₁ h₂ h₃ h₄ t₁ t₂ t₃ t₄
      (fun _ => rfl) (fun i => (c₁₂ i).symm) (fun _ => rfl) (fun i => (c₃₄ i).symm) hrel
  -- the orientations agree, so the signed tag differences agree
  have horient : σ₁ - σ₂ = σ₃ - σ₄ := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
      rcases h₄ with rfl | rfl <;> simp at hpat ⊢ <;> linarith
  have hvD : vec p k σ₁ t₁ - vec p k σ₂ t₂ = vec p k σ₃ t₃ - vec p k σ₄ t₄ := by
    funext i
    simp only [vec, Pi.sub_apply]
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) (hrel i)
  rcases hlk.eq_or_lt with rfl | hlt
  · -- one level
    right
    obtain ⟨⟨_, eA⟩, ⟨_, eB⟩, ⟨_, eC⟩⟩ := hsame rfl
    have hsum := three_tests_same_level (oneLevelMap φA U l).toAddMonoidHom
      (oneLevelMap φB V l).toAddMonoidHom (oneLevelMap φC U l).toAddMonoidHom
      (oneLevelMap ψC V l).toAddMonoidHom
      (fun x hx => (oneLevelMap_eq_zero φC U l x).mpr
        (((oneLevelMap_eq_zero φA U l x).mp hx).imp_left (rowMap_prefix U hrA)))
      (fun x hx => (oneLevelMap_eq_zero ψC V l x).mpr
        (((oneLevelMap_eq_zero φB V l x).mp hx).imp_left (rowMap_prefix V hrB)))
      (fun x hx hy => by
        have a := (oneLevelMap_eq_zero φC U l x).mp hx
        have b := (oneLevelMap_eq_zero ψC V l x).mp hy
        exact Prod.ext (hgood _ a.1 b.1) a.2)
      (vec p l σ₁ t₁, (σ₁ : ZMod p)) (vec p l σ₂ t₂, (σ₂ : ZMod p))
      (vec p l σ₃ t₃, (σ₃ : ZMod p)) (vec p l σ₄ t₄, (σ₄ : ZMod p))
      (Prod.ext hvD (by
        simp only [Prod.snd_sub]
        exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) horient))
      (fun h => hD0 (congrArg Prod.fst h))
      (by
        simp only [LinearMap.toAddMonoidHom_coe, oneLevelMap_signed, signed_sq h₁,
          signed_sq h₂, signed_sq h₃, signed_sq h₄]
        exact eA)
      (by
        simp only [LinearMap.toAddMonoidHom_coe, oneLevelMap_signed, signed_sq h₁,
          signed_sq h₂, signed_sq h₃, signed_sq h₄]
        exact eB)
      (by
        simp only [LinearMap.toAddMonoidHom_coe, oneLevelMap_signed, signed_mul h₁,
          signed_mul h₂, signed_mul h₃, signed_mul h₄]
        exact eC)
    have hvS := congrArg Prod.fst hsum
    simp only [Prod.fst_add] at hvS
    have h13 : vec p l σ₁ t₁ = vec p l σ₃ t₃ := by
      funext i
      have a := congrFun hvS i
      have b := congrFun hvD i
      simp only [Pi.add_apply, Pi.sub_apply] at a b
      apply mul_left_cancel₀ h2
      linear_combination a + b
    have h24 : vec p l σ₂ t₂ = vec p l σ₄ t₄ := by
      rw [h13] at hvS
      exact add_left_cancel hvS
    exact ⟨signed_label_eq hp1 h₁ h₃ e₁ e₃ le_rfl le_rfl
        (digits_eq_of_vec_eq h₁ h₃ e₁.bound e₃.bound h13),
      signed_label_eq hp1 h₂ h₄ e₂ e₄ le_rfl le_rfl
        (digits_eq_of_vec_eq h₂ h₄ e₂.bound e₄.bound h24)⟩
  · -- two levels: both pairs have equal signs, and the test equations are contradictory
    exfalso
    have q₁₃ := e₁.lt_of_level_lt e₃ hp1 hlt
    have q₁₄ := e₁.lt_of_level_lt e₄ hp1 hlt
    have q₂₃ := e₂.lt_of_level_lt e₃ hp1 hlt
    have q₂₄ := e₂.lt_of_level_lt e₄ hp1 hlt
    have s12 : σ₁ = σ₂ := by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
        rcases h₄ with rfl | rfl <;> simp at hpat ⊢ <;> linarith
    have s34 := hpat.mp s12
    subst s12 s34
    have hkl : k ≠ l := hlt.ne'
    have hs1 : (σ₁ : ZMod p) + σ₁ ≠ 0 := by
      rw [← two_mul]
      refine mul_ne_zero h2 ?_
      rcases h₁ with rfl | rfl <;> simp
    set w₁ : (Fin k → ZMod p) × ZMod p × ZMod p := (vec p k σ₁ t₁, (σ₁ : ZMod p), 0) with hw₁
    set w₂ : (Fin k → ZMod p) × ZMod p × ZMod p := (vec p k σ₁ t₂, (σ₁ : ZMod p), 0) with hw₂
    set w₃ : (Fin k → ZMod p) × ZMod p × ZMod p := (vec p k σ₃ t₃, 0, (σ₃ : ZMod p)) with hw₃
    set w₄ : (Fin k → ZMod p) × ZMod p × ZMod p := (vec p k σ₃ t₄, 0, (σ₃ : ZMod p)) with hw₄
    have hD : w₁ - w₂ = w₃ - w₄ := by
      simp only [hw₁, hw₂, hw₃, hw₄, Prod.mk_sub_mk, hvD, sub_self]
    have hne : w₁ ≠ w₂ := fun h => hD0 (congrArg Prod.fst h)
    have hW : ((w₁ + w₂) - (w₃ + w₄)).2 ≠ 0 := by
      intro h
      have := congrArg Prod.fst h
      simp only [hw₁, hw₂, hw₃, hw₄, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.fst_zero,
        add_zero, sub_zero] at this
      exact hs1 this
    rcases hshared with ⟨⟨⟨kA, lA⟩, eA⟩, ⟨⟨kB, lB⟩, eB⟩⟩ | ⟨⟨⟨kA, lA⟩, eA⟩, ⟨⟨kC, lC⟩, eC⟩⟩ |
      ⟨⟨⟨kB, lB⟩, eB⟩, ⟨⟨kC, lC⟩, eC⟩⟩
    · refine hne (tests_AB_force_trivial (twoLevelMap φA U k l).toAddMonoidHom
        (twoLevelMap φB V k l).toAddMonoidHom
        ((rowMap U rC k).prodMap (LinearMap.id (M := ZMod p × ZMod p))).toAddMonoidHom
        ((rowMap V rC k).prodMap (LinearMap.id (M := ZMod p × ZMod p))).toAddMonoidHom
        (fun x hx => ?_) (fun x hx => ?_) (fun x hx hy => ?_) w₁ w₂ w₃ w₄ hD ?_ ?_ ?_ ?_)
      · have a := (twoLevelMap_eq_zero φA U kA lA hkl x).mp hx
        exact Prod.ext (rowMap_prefix U hrA a.1) a.2
      · have a := (twoLevelMap_eq_zero φB V kB lB hkl x).mp hx
        exact Prod.ext (rowMap_prefix V hrB a.1) a.2
      · have a : (rowMap U rC k x.1, x.2) = 0 := hx
        have b : (rowMap V rC k x.1, x.2) = 0 := hy
        rw [Prod.mk_eq_zero] at a b
        exact Prod.ext (hgood _ a.1 b.1) a.2
      · simp only [LinearMap.toAddMonoidHom_coe, hw₁, hw₂, hw₃, hw₄, twoLevelMap_signed_left,
          twoLevelMap_signed_right φA U hlk _ _ e₃.zero,
          twoLevelMap_signed_right φA U hlk _ _ e₄.zero, signed_sq h₁, signed_sq h₃]
        exact eA
      · simp only [LinearMap.toAddMonoidHom_coe, hw₁, hw₂, hw₃, hw₄, twoLevelMap_signed_left,
          twoLevelMap_signed_right φB V hlk _ _ e₃.zero,
          twoLevelMap_signed_right φB V hlk _ _ e₄.zero, signed_sq h₁, signed_sq h₃]
        exact eB
      · exact fun h => hW ((twoLevelMap_eq_zero φA U kA lA hkl _).mp h).2
      · exact fun h => hW ((twoLevelMap_eq_zero φB V kB lB hkl _).mp h).2
    · refine hne (tests_AC_force_trivial (twoLevelMap φA U k l).toAddMonoidHom
        (twoLevelMap φC U k l).toAddMonoidHom (twoLevelMap ψC V k l).toAddMonoidHom
        (fun x hx => ?_) (fun x hx hy => ?_) w₁ w₂ w₃ w₄ hD ?_ ?_ ?_ ?_)
      · exact (twoLevelMap_eq_zero φC U kC lC hkl x).mpr
          (((twoLevelMap_eq_zero φA U kA lA hkl x).mp hx).imp_left (rowMap_prefix U hrA))
      · have a := (twoLevelMap_eq_zero φC U kC lC hkl x).mp hx
        have b := (twoLevelMap_eq_zero ψC V kC lC hkl x).mp hy
        exact Prod.ext (hgood _ a.1 b.1) a.2
      · simp only [LinearMap.toAddMonoidHom_coe, hw₁, hw₂, hw₃, hw₄, twoLevelMap_signed_left,
          twoLevelMap_signed_right φA U hlk _ _ e₃.zero,
          twoLevelMap_signed_right φA U hlk _ _ e₄.zero, signed_sq h₁, signed_sq h₃]
        exact eA
      · simp only [LinearMap.toAddMonoidHom_coe, hw₁, hw₂, hw₃, hw₄, twoLevelMap_signed_left,
          twoLevelMap_signed_right φC U hlk _ _ e₃.zero,
          twoLevelMap_signed_right φC U hlk _ _ e₄.zero,
          twoLevelMap_signed_right ψC V hlk _ _ e₃.zero,
          twoLevelMap_signed_right ψC V hlk _ _ e₄.zero, signed_mul h₁, signed_mul h₃]
        exact eC
      · exact fun h => hW ((twoLevelMap_eq_zero φA U kA lA hkl _).mp h).2
      · exact fun h => hW ((twoLevelMap_eq_zero φC U kC lC hkl _).mp h).2
    · refine hne (tests_BC_force_trivial (twoLevelMap φB V k l).toAddMonoidHom
        (twoLevelMap φC U k l).toAddMonoidHom (twoLevelMap ψC V k l).toAddMonoidHom
        (fun x hx => ?_) (fun x hx hy => ?_) w₁ w₂ w₃ w₄ hD ?_ ?_ ?_ ?_)
      · exact (twoLevelMap_eq_zero ψC V kC lC hkl x).mpr
          (((twoLevelMap_eq_zero φB V kB lB hkl x).mp hx).imp_left (rowMap_prefix V hrB))
      · have a := (twoLevelMap_eq_zero φC U kC lC hkl x).mp hx
        have b := (twoLevelMap_eq_zero ψC V kC lC hkl x).mp hy
        exact Prod.ext (hgood _ a.1 b.1) a.2
      · simp only [LinearMap.toAddMonoidHom_coe, hw₁, hw₂, hw₃, hw₄, twoLevelMap_signed_left,
          twoLevelMap_signed_right φB V hlk _ _ e₃.zero,
          twoLevelMap_signed_right φB V hlk _ _ e₄.zero, signed_sq h₁, signed_sq h₃]
        exact eB
      · simp only [LinearMap.toAddMonoidHom_coe, hw₁, hw₂, hw₃, hw₄, twoLevelMap_signed_left,
          twoLevelMap_signed_right φC U hlk _ _ e₃.zero,
          twoLevelMap_signed_right φC U hlk _ _ e₄.zero,
          twoLevelMap_signed_right ψC V hlk _ _ e₃.zero,
          twoLevelMap_signed_right ψC V hlk _ _ e₄.zero, signed_mul h₁, signed_mul h₃]
        exact eC
      · exact fun h => hW ((twoLevelMap_eq_zero φB V kB lB hkl _).mp h).2
      · exact fun h => hW ((twoLevelMap_eq_zero ψC V kC lC hkl _).mp h).2

/-! ## 8. Unpacking the stored digits (codes.md §3 and the first paragraph of §4) -/

/-- Packed radix-64 components: if a combination with coefficients of absolute value below
`64` at distinct offsets vanishes, every coefficient vanishes. -/
theorem packed_components_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (off : ι → ℕ)
    (hoff : Set.InjOn off s) (e : ι → ℤ) (he : ∀ c ∈ s, |e c| < 64)
    (h : ∑ c ∈ s, e c * 64 ^ off c = 0) : ∀ c ∈ s, e c = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c₀, hc₀, hne₀⟩ := hcon
  obtain ⟨c, hc, hmin⟩ := (s.filter fun c => e c ≠ 0).exists_min_image off
    ⟨c₀, mem_filter.mpr ⟨hc₀, hne₀⟩⟩
  obtain ⟨hcs, hcne⟩ := mem_filter.mp hc
  rw [← add_sum_erase s _ hcs] at h
  have hdvd : (64 : ℤ) ^ (off c + 1) ∣ ∑ x ∈ s.erase c, e x * 64 ^ off x := by
    refine dvd_sum fun x hx => ?_
    obtain ⟨hxc, hxs⟩ := mem_erase.mp hx
    by_cases hx0 : e x = 0
    · rw [hx0, zero_mul]; exact dvd_zero _
    · have h1 := hmin x (mem_filter.mpr ⟨hxs, hx0⟩)
      have h2 : off x ≠ off c := fun h => hxc (hoff hxs hcs h)
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have h3 : (64 : ℤ) ^ off c * 64 ∣ 64 ^ off c * e c := by
    rw [← pow_succ]
    have : (64 : ℤ) ^ off c * e c = -∑ x ∈ s.erase c, e x * 64 ^ off x := by linarith
    rw [this]
    exact (dvd_neg).mpr hdvd
  have h4 : (64 : ℤ) ∣ e c := (mul_dvd_mul_iff_left (by positivity)).mp h3
  exact hcne (Int.eq_zero_of_abs_lt_dvd h4 (he c hcs))

/-- The digit positions used by one test (codes.md §3).  There are `m` field coordinates and
`N` parity bits.  Coordinate `j` has its quotient by `16` in position `quot j`; the
remainders and the parity bits are packed in radix 64, component `c` being in position
`grp c` at offset `off c`.  The Sidon code of the identifier index `ident n ≤ J` occupies
the positions `sid 0, …, sid (len-1)` in radix `⌊p/16⌋`. -/
structure Layout where
  m : ℕ
  N : ℕ
  quot : Fin m → ℕ
  grp : Fin m ⊕ Fin N → ℕ
  off : Fin m ⊕ Fin N → ℕ
  inj : Function.Injective fun c => (grp c, off c)
  sid : ℕ → ℕ
  len : ℕ
  J : ℕ
  ident : ℕ → ℕ

namespace Layout

/-- The packed components: remainders modulo `16` of the coordinates, then parity bits. -/
def comp (L : Layout) (z : Fin L.m → ZMod p) (t : ℕ → ℤ) : Fin L.m ⊕ Fin L.N → ℕ :=
  Sum.elim (fun j => (z j).val % 16) (fun i => (par (t i)).toNat)

/-- The digit sequence `d` stores the coordinate vector `z`, the parity bits of `t` and the
identifier code of the label `n` according to the layout. -/
structure Holds (L : Layout) (d : ℕ → ℕ) (z : Fin L.m → ZMod p) (t : ℕ → ℤ) (n : ℕ) :
    Prop where
  quot_eq : ∀ j, d (L.quot j) = (z j).val / 16
  grp_eq : ∀ c, d (L.grp c) =
    ∑ c' ∈ univ.filter (fun c' => L.grp c' = L.grp c), L.comp z t c' * 64 ^ L.off c'
  ident_le : L.ident n ≤ L.J
  code_lt : sidonCode L.J (L.ident n) < (p / 16) ^ L.len
  sid_eq : ∀ i < L.len, d (L.sid i) =
    sidonCode L.J (L.ident n) / (p / 16) ^ i % (p / 16)

omit [Fact p.Prime] in
theorem comp_le (L : Layout) (z : Fin L.m → ZMod p) (t : ℕ → ℤ) (c) : L.comp z t c ≤ 15 := by
  rcases c with j | i
  · simp only [comp, Sum.elim_inl]; omega
  · simp only [comp, Sum.elim_inr, par]; omega

variable {L : Layout} {d₁ d₂ d₃ d₄ : ℕ → ℕ} {z₁ z₂ z₃ z₄ : Fin L.m → ZMod p}
  {t₁ t₂ t₃ t₄ : ℕ → ℤ} {n₁ n₂ n₃ n₄ : ℕ}

omit [Fact p.Prime] in
theorem Holds.comp_agree (H₁ : L.Holds d₁ z₁ t₁ n₁) (H₂ : L.Holds d₂ z₂ t₂ n₂)
    (H₃ : L.Holds d₃ z₃ t₃ n₃) (H₄ : L.Holds d₄ z₄ t₄ n₄)
    (hd : ∀ i, d₁ i + d₄ i = d₂ i + d₃ i) (c) :
    L.comp z₁ t₁ c + L.comp z₄ t₄ c = L.comp z₂ t₂ c + L.comp z₃ t₃ c := by
  have h := hd (L.grp c)
  rw [H₁.grp_eq, H₂.grp_eq, H₃.grp_eq, H₄.grp_eq] at h
  have hz := packed_components_zero (univ.filter fun c' => L.grp c' = L.grp c) L.off
    (fun a ha b hb hab => L.inj (Prod.ext
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab))
    (fun c' => (L.comp z₁ t₁ c' : ℤ) + L.comp z₄ t₄ c' - L.comp z₂ t₂ c' - L.comp z₃ t₃ c')
    (fun c' _ => by
      have := L.comp_le z₁ t₁ c'
      have := L.comp_le z₂ t₂ c'
      have := L.comp_le z₃ t₃ c'
      have := L.comp_le z₄ t₄ c'
      rw [abs_lt]; constructor <;> omega)
    (by
      have h' := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at h'
      simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
      linarith)
    c (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  omega

/-- Equality of differences of stored digits gives equality of differences of the stored
field coordinates. -/
theorem Holds.coord_agree (H₁ : L.Holds d₁ z₁ t₁ n₁) (H₂ : L.Holds d₂ z₂ t₂ n₂)
    (H₃ : L.Holds d₃ z₃ t₃ n₃) (H₄ : L.Holds d₄ z₄ t₄ n₄)
    (hd : ∀ i, d₁ i + d₄ i = d₂ i + d₃ i) : z₁ - z₂ = z₃ - z₄ := by
  funext j
  have h1 := hd (L.quot j)
  rw [H₁.quot_eq, H₂.quot_eq, H₃.quot_eq, H₄.quot_eq] at h1
  have h2 := H₁.comp_agree H₂ H₃ H₄ hd (Sum.inl j)
  simp only [comp, Sum.elim_inl] at h2
  have h3 : (z₁ j).val + (z₄ j).val = (z₂ j).val + (z₃ j).val := by omega
  have h4 := congrArg (fun x : ℕ => (x : ZMod p)) h3
  simp only [Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id] at h4
  simp only [Pi.sub_apply]
  linear_combination h4

omit [Fact p.Prime] in
/-- Likewise for the parity bits. -/
theorem Holds.parity_agree (H₁ : L.Holds d₁ z₁ t₁ n₁) (H₂ : L.Holds d₂ z₂ t₂ n₂)
    (H₃ : L.Holds d₃ z₃ t₃ n₃) (H₄ : L.Holds d₄ z₄ t₄ n₄)
    (hd : ∀ i, d₁ i + d₄ i = d₂ i + d₃ i) :
    ∀ i < L.N, par (t₁ i) - par (t₂ i) = par (t₃ i) - par (t₄ i) := by
  intro i hi
  have h := H₁.comp_agree H₂ H₃ H₄ hd (Sum.inr ⟨i, hi⟩)
  simp only [comp, Sum.elim_inr, par] at h ⊢
  omega

omit [Fact p.Prime] in
/-- Likewise for the identifiers, which therefore match as unordered pairs. -/
theorem Holds.ident_match (H₁ : L.Holds d₁ z₁ t₁ n₁) (H₂ : L.Holds d₂ z₂ t₂ n₂)
    (H₃ : L.Holds d₃ z₃ t₃ n₃) (H₄ : L.Holds d₄ z₄ t₄ n₄)
    (hd : ∀ i, d₁ i + d₄ i = d₂ i + d₃ i) :
    (L.ident n₁ = L.ident n₂ ∧ L.ident n₄ = L.ident n₃) ∨
      (L.ident n₁ = L.ident n₃ ∧ L.ident n₄ = L.ident n₂) := by
  refine sidonCode_add_eq_add H₁.ident_le H₄.ident_le H₂.ident_le H₃.ident_le ?_
  rw [← Nat.mod_eq_of_lt H₁.code_lt, ← Nat.mod_eq_of_lt H₂.code_lt,
    ← Nat.mod_eq_of_lt H₃.code_lt, ← Nat.mod_eq_of_lt H₄.code_lt]
  simp only [← sum_digits_eq_mod, ← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := hd (L.sid i)
  have hi := mem_range.mp hi
  rw [H₁.sid_eq i hi, H₂.sid_eq i hi, H₃.sid_eq i hi, H₄.sid_eq i hi] at h
  rw [h]

end Layout

/-! ## 9. Close levels: integer endpoints (codes.md §§1-4) -/

/-- A family of primary rows.  `S` is the set of labels under consideration; label `n`
has level `lev n`, balanced digits `t n`, and the digits `hi n` of the common high part,
which occupy positions `b (lev n) ≤ i < H (lev n)`.  Labels all of whose digits vanish
modulo `q` are omitted. -/
structure PrimaryRows (p q : ℕ) where
  S : Set ℕ
  lev : ℕ → ℕ
  t : ℕ → ℕ → ℤ
  hi : ℕ → ℕ → ℕ
  b : ℕ → ℕ
  H : ℕ → ℕ
  expansion : ∀ n ∈ S, IsBalancedExpansion p (lev n) (t n) n
  residue : ∀ n ∈ S, ∃ i, (t n i : ZMod q) ≠ 0
  small : ∀ n ∈ S, ∀ i, 8 * hi n i < p
  below : ∀ n ∈ S, ∀ i < b (lev n), hi n i = 0
  above : ∀ n ∈ S, ∀ i, H (lev n) ≤ i → hi n i = 0

/-- The endpoint of sign `σ` of the row labelled `n`: low part `L_n^σ` plus the high part. -/
def PrimaryRows.point {p q : ℕ} (X : PrimaryRows p q) (n : ℕ) (σ : ℤ) : ℤ :=
  endpoint p (X.H (X.lev n)) (lowPart p (X.lev n) σ (X.t n)) (X.hi n)

/-- A test with one tagged input per label, for the lifetime `life` (a set of levels). -/
structure TestData (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    extends Layout where
  r : ℕ
  h : ℕ
  basis : Module.Basis (Fin m) (ZMod p) F
  life : Set ℕ
  tag_fits : ∀ k ∈ life, k < p ^ h
  parity_fits : ∀ k ∈ life, k ≤ N

/-- The digits of the high parts store the value `val n` of the test, the parity vector and
the identifier code, for every label with level in the lifetime.  The identifier index
determines the level and the digit vector modulo `q`. -/
structure TestData.Stored {q : ℕ} (T : TestData p F) (X : PrimaryRows p q) (val : ℕ → F) :
    Prop where
  holds : ∀ n ∈ X.S, X.lev n ∈ T.life →
    T.toLayout.Holds (X.hi n) (T.basis.repr (val n)) (X.t n) n
  ident_spec : ∀ n ∈ X.S, ∀ n' ∈ X.S, X.lev n ∈ T.life → X.lev n' ∈ T.life →
    T.ident n = T.ident n' → X.lev n = X.lev n' ∧ ∀ i, (X.t n i : ZMod q) = X.t n' i

theorem TestData.Stored.val_agree {q : ℕ} {T : TestData p F} {X : PrimaryRows p q}
    {val : ℕ → F} (hT : T.Stored X val) {n₁ n₂ n₃ n₄ : ℕ}
    (m₁ : n₁ ∈ X.S) (m₂ : n₂ ∈ X.S) (m₃ : n₃ ∈ X.S) (m₄ : n₄ ∈ X.S)
    (l₁ : X.lev n₁ ∈ T.life) (l₂ : X.lev n₂ ∈ T.life) (l₃ : X.lev n₃ ∈ T.life)
    (l₄ : X.lev n₄ ∈ T.life) (hd : ∀ i, X.hi n₁ i + X.hi n₄ i = X.hi n₂ i + X.hi n₃ i) :
    val n₁ - val n₂ = val n₃ - val n₄ := by
  apply T.basis.repr.injective
  apply DFunLike.coe_injective
  simp only [map_sub, Finsupp.coe_sub]
  exact (hT.holds _ m₁ l₁).coord_agree (hT.holds _ m₂ l₂) (hT.holds _ m₃ l₃)
    (hT.holds _ m₄ l₄) hd

theorem endpoint_extend (p : ℕ) {H H' : ℕ} (hH : H ≤ H') (L : ℤ) (d : ℕ → ℕ)
    (h0 : ∀ i, H ≤ i → d i = 0) : endpoint p H' L d = endpoint p H L d := by
  unfold endpoint
  congr 1
  refine (sum_subset (range_subset_range.mpr hH) fun i _ hi => ?_).symm
  rw [h0 i (by simpa using hi)]; simp

theorem two_mul_abs_lowPart_le (p : ℤ) (hp : 3 ≤ p) (k : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (t : ℕ → ℤ) (ht : ∀ i, 2 * |t i| ≤ p - 1) : 2 * |lowPart p k σ t| ≤ p ^ k - 1 := by
  have h1 := two_mul_abs_digitValue_le p (by linarith) t ht k
  have h2 : 2 * |parityValue p k t| ≤ p ^ k - 1 :=
    two_mul_abs_digitValue_le p (by linarith) (fun i => par (t i)) (fun i => by
      have : |par (t i)| ≤ 1 := by unfold par; rw [abs_le]; constructor <;> omega
      linarith) k
  have h3 := two_mul_lowPart p k hσ t
  have h4 : |2 * lowPart p k σ t| = 2 * |lowPart p k σ t| := by rw [abs_mul, abs_two]
  have h5 := abs_add_le (σ * digitValue p k t) (parityValue p k t)
  rw [abs_signed hσ, ← h3, h4] at h5
  linarith

omit [Fact p.Prime] in
/-- Equal differences of endpoints at levels at most `K`, with all high parts starting at
position `K + 2` or later: the high digits agree position by position and the low parts have
equal differences. -/
theorem PrimaryRows.separate {q : ℕ} (hp : 8 < p) (X : PrimaryRows p q) {K : ℕ}
    {n₁ n₂ n₃ n₄ : ℕ} (m₁ : n₁ ∈ X.S) (m₂ : n₂ ∈ X.S) (m₃ : n₃ ∈ X.S) (m₄ : n₄ ∈ X.S)
    (k₁ : X.lev n₁ ≤ K) (k₂ : X.lev n₂ ≤ K) (k₃ : X.lev n₃ ≤ K) (k₄ : X.lev n₄ ≤ K)
    (b₁ : K + 2 ≤ X.b (X.lev n₁)) (b₂ : K + 2 ≤ X.b (X.lev n₂))
    (b₃ : K + 2 ≤ X.b (X.lev n₃)) (b₄ : K + 2 ≤ X.b (X.lev n₄))
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : X.point n₁ σ₁ - X.point n₂ σ₂ = X.point n₃ σ₃ - X.point n₄ σ₄) :
    (∀ i, X.hi n₁ i + X.hi n₄ i = X.hi n₂ i + X.hi n₃ i) ∧
      lowPart p K σ₁ (X.t n₁) - lowPart p K σ₂ (X.t n₂) =
        lowPart p K σ₃ (X.t n₃) - lowPart p K σ₄ (X.t n₄) := by
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  set M := X.H (X.lev n₁) + X.H (X.lev n₂) + X.H (X.lev n₃) + X.H (X.lev n₄) with hM
  have key : ∀ n ∈ X.S, X.lev n ≤ K → X.H (X.lev n) ≤ M → ∀ σ : ℤ,
      X.point n σ = endpoint p M (lowPart p K σ (X.t n)) (X.hi n) := by
    intro n hn hk hH σ
    rw [endpoint_extend p hH _ _ (X.above n hn), lowPart_extend p hk σ _ (X.expansion n hn).zero]
    rfl
  have low : ∀ n ∈ X.S, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      |lowPart p K σ (X.t n)| < 2 * (p : ℤ) ^ K := by
    intro n hn σ hσ
    have := two_mul_abs_lowPart_le p hpZ K hσ _ (X.expansion n hn).bound
    have := abs_nonneg (lowPart p K σ (X.t n))
    linarith
  rw [key n₁ m₁ k₁ (by omega), key n₂ m₂ k₂ (by omega), key n₃ m₃ k₃ (by omega),
    key n₄ m₄ k₄ (by omega)] at h
  have hd : ∀ i, X.hi n₁ i + X.hi n₄ i = X.hi n₂ i + X.hi n₃ i := by
    intro i
    by_cases hi : i < K + 2
    · rw [X.below n₁ m₁ i (by omega), X.below n₂ m₂ i (by omega), X.below n₃ m₃ i (by omega),
        X.below n₄ m₄ i (by omega)]
    · by_cases hiM : i < M
      · exact four_endpoint_digits_eq p K M hp _ _ _ _ _ _ _ _ (low n₁ m₁ σ₁ h₁)
          (low n₂ m₂ σ₂ h₂) (low n₃ m₃ σ₃ h₃) (low n₄ m₄ σ₄ h₄) (X.small n₁ m₁)
          (X.small n₂ m₂) (X.small n₃ m₃) (X.small n₄ m₄) (by linarith) i (by omega) hiM
      · rw [X.above n₁ m₁ i (by omega), X.above n₂ m₂ i (by omega), X.above n₃ m₃ i (by omega),
          X.above n₄ m₄ i (by omega)]
  refine ⟨hd, ?_⟩
  have hs : ∑ i ∈ range M, (X.hi n₁ i : ℤ) * (p : ℤ) ^ i +
      ∑ i ∈ range M, (X.hi n₄ i : ℤ) * (p : ℤ) ^ i =
      ∑ i ∈ range M, (X.hi n₂ i : ℤ) * (p : ℤ) ^ i +
      ∑ i ∈ range M, (X.hi n₃ i : ℤ) * (p : ℤ) ^ i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : (X.hi n₁ i : ℤ) + X.hi n₄ i = X.hi n₂ i + X.hi n₃ i := by exact_mod_cast hd i
    linear_combination (p : ℤ) ^ i * this
  unfold endpoint at h
  linarith

/-- A test common to levels `k` and `l` gives equality of the differences of the parity
vectors, and residue classes modulo `q` that match within each pair, or crosswise when
`k = l`. -/
theorem TestData.Stored.parity_and_classes {q : ℕ} {T : TestData p F} {X : PrimaryRows p q}
    {val : ℕ → F} (hT : T.Stored X val) {k l n₁ n₂ n₃ n₄ : ℕ}
    (m₁ : n₁ ∈ X.S) (m₂ : n₂ ∈ X.S) (m₃ : n₃ ∈ X.S) (m₄ : n₄ ∈ X.S)
    (l₁ : X.lev n₁ = k) (l₂ : X.lev n₂ = k) (l₃ : X.lev n₃ = l) (l₄ : X.lev n₄ = l)
    (hk : k ∈ T.life) (hl : l ∈ T.life)
    (hd : ∀ i, X.hi n₁ i + X.hi n₄ i = X.hi n₂ i + X.hi n₃ i) :
    (∀ i < k, par (X.t n₁ i) - par (X.t n₂ i) = par (X.t n₃ i) - par (X.t n₄ i)) ∧
      (((∀ i, (X.t n₁ i : ZMod q) = X.t n₂ i) ∧ ∀ i, (X.t n₃ i : ZMod q) = X.t n₄ i) ∨
        (k = l ∧ (∀ i, (X.t n₁ i : ZMod q) = X.t n₃ i) ∧
          ∀ i, (X.t n₂ i : ZMod q) = X.t n₄ i)) := by
  have a₁ : X.lev n₁ ∈ T.life := l₁ ▸ hk
  have a₂ : X.lev n₂ ∈ T.life := l₂ ▸ hk
  have a₃ : X.lev n₃ ∈ T.life := l₃ ▸ hl
  have a₄ : X.lev n₄ ∈ T.life := l₄ ▸ hl
  have H₁ := hT.holds _ m₁ a₁
  have H₂ := hT.holds _ m₂ a₂
  have H₃ := hT.holds _ m₃ a₃
  have H₄ := hT.holds _ m₄ a₄
  refine ⟨fun i hi => H₁.parity_agree H₂ H₃ H₄ hd i (hi.trans_le (T.parity_fits k hk)), ?_⟩
  rcases H₁.ident_match H₂ H₃ H₄ hd with ⟨u, v⟩ | ⟨u, v⟩
  · exact Or.inl ⟨(hT.ident_spec _ m₁ _ m₂ a₁ a₂ u).2,
      (hT.ident_spec _ m₃ _ m₄ a₃ a₄ v.symm).2⟩
  · have x := hT.ident_spec _ m₁ _ m₃ a₁ a₃ u
    exact Or.inr ⟨l₁.symm.trans (x.1.trans l₃), x.2,
      (hT.ident_spec _ m₂ _ m₄ a₂ a₄ v.symm).2⟩

/-- **Cross differences do not repeat at close levels** (codes.md §4, both cases, starting
from the integer endpoints).

Labels `n₁,n₂` have level `k` and labels `n₃,n₄` have level `l ≤ k`.  The high parts store
the tests `A = U_A²`, `B = V_B²`, `C = U_C V_C`, whose inputs are the outputs of the global
rows `U`, `V` with the level tag appended.  All three tests are in use at level `k` and at
least two of the same tests are in use at level `l`.  Test `C` has at most as many rows as
`A` and `B`, level `k` is good, and the high parts at both levels start at position `k+2` or
later.  Then an equality of two differences of endpoints is trivial.

The hypotheses describe the output of the construction in codes.md §§1-3.  That such rows,
lifetimes and good levels exist is not proved here. -/
theorem close_levels_no_repeated_difference (hp : 8 < p) {q : ℕ} (hq : Odd q)
    {FA FB FC : Type*} [Field FA] [Algebra (ZMod p) FA] [Field FB] [Algebra (ZMod p) FB]
    [Field FC] [Algebra (ZMod p) FC]
    (X : PrimaryRows p q) (U V : ℕ → ℕ → ZMod p)
    (TA : TestData p FA) (TB : TestData p FB) (TC : TestData p FC)
    (φA : TagIso p TA.r TA.h FA) (φB : TagIso p TB.r TB.h FB) (φC ψC : TagIso p TC.r TC.h FC)
    (sA : TA.Stored X fun n => fieldInput φA U (X.lev n) (X.t n) ^ 2)
    (sB : TB.Stored X fun n => fieldInput φB V (X.lev n) (X.t n) ^ 2)
    (sC : TC.Stored X fun n =>
      fieldInput φC U (X.lev n) (X.t n) * fieldInput ψC V (X.lev n) (X.t n))
    (hrA : TC.r ≤ TA.r) (hrB : TC.r ≤ TB.r) {k l : ℕ} (hlk : l ≤ k)
    (kA : k ∈ TA.life) (kB : k ∈ TB.life) (kC : k ∈ TC.life)
    (hshared : (l ∈ TA.life ∧ l ∈ TB.life) ∨ (l ∈ TA.life ∧ l ∈ TC.life) ∨
      (l ∈ TB.life ∧ l ∈ TC.life))
    (hgood : JointlyInjective U V TC.r k) (hbk : k + 2 ≤ X.b k) (hbl : k + 2 ≤ X.b l)
    {n₁ n₂ n₃ n₄ : ℕ} (m₁ : n₁ ∈ X.S) (m₂ : n₂ ∈ X.S) (m₃ : n₃ ∈ X.S) (m₄ : n₄ ∈ X.S)
    (l₁ : X.lev n₁ = k) (l₂ : X.lev n₂ = k) (l₃ : X.lev n₃ = l) (l₄ : X.lev n₄ = l)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : X.point n₁ σ₁ - X.point n₂ σ₂ = X.point n₃ σ₃ - X.point n₄ σ₄) :
    (n₁ = n₂ ∧ σ₁ = σ₂) ∨ ((n₁ = n₃ ∧ σ₁ = σ₃) ∧ (n₂ = n₄ ∧ σ₂ = σ₄)) := by
  have hprime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have hodd : (p : ℤ) % 2 = 1 := by
    have := hprime.eq_two_or_odd
    omega
  obtain ⟨hd, hlow⟩ := X.separate hp m₁ m₂ m₃ m₄ l₁.le l₂.le (l₃.trans_le hlk)
    (l₄.trans_le hlk) (l₁ ▸ hbk) (l₂ ▸ hbk) (l₃ ▸ hbl) (l₄ ▸ hbl) h₁ h₂ h₃ h₄ h
  have e₁ := l₁ ▸ X.expansion n₁ m₁
  have e₂ := l₂ ▸ X.expansion n₂ m₂
  have e₃ := l₃ ▸ X.expansion n₃ m₃
  have e₄ := l₄ ▸ X.expansion n₄ m₄
  -- parity vectors and identifiers, read from any common test
  have info : (∀ i < k, par (X.t n₁ i) - par (X.t n₂ i) = par (X.t n₃ i) - par (X.t n₄ i)) ∧
      (((∀ i, (X.t n₁ i : ZMod q) = X.t n₂ i) ∧ ∀ i, (X.t n₃ i : ZMod q) = X.t n₄ i) ∨
        (k = l ∧ (∀ i, (X.t n₁ i : ZMod q) = X.t n₃ i) ∧
          ∀ i, (X.t n₂ i : ZMod q) = X.t n₄ i)) := by
    rcases hshared with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
    · exact sA.parity_and_classes m₁ m₂ m₃ m₄ l₁ l₂ l₃ l₄ kA a hd
    · exact sA.parity_and_classes m₁ m₂ m₃ m₄ l₁ l₂ l₃ l₄ kA a hd
    · exact sB.parity_and_classes m₁ m₂ m₃ m₄ l₁ l₂ l₃ l₄ kB a hd
  obtain ⟨hpar, hident⟩ := info
  -- the digit relation
  have hrel : ∀ i, σ₁ * X.t n₁ i - σ₂ * X.t n₂ i = σ₃ * X.t n₃ i - σ₄ * X.t n₄ i := by
    intro i
    by_cases hi : i < k
    · exact signed_digits_of_lowPart_eq (p : ℤ) hpZ hodd k h₁ h₂ h₃ h₄ _ _ _ _
        e₁.bound e₂.bound e₃.bound e₄.bound hlow hpar i hi
    · rw [e₁.zero i (by omega), e₂.zero i (by omega), e₃.zero i (by omega),
        e₄.zero i (by omega)]
      simp
  -- the common tests agree
  have agA : l ∈ TA.life →
      SquareAgree φA U k l (X.t n₁) (X.t n₂) (X.t n₃) (X.t n₄) := fun hl =>
    ⟨⟨TA.tag_fits k kA, TA.tag_fits l hl⟩, by
      have := sA.val_agree m₁ m₂ m₃ m₄ (l₁ ▸ kA) (l₂ ▸ kA) (l₃ ▸ hl) (l₄ ▸ hl) hd
      simpa only [l₁, l₂, l₃, l₄] using this⟩
  have agB : l ∈ TB.life →
      SquareAgree φB V k l (X.t n₁) (X.t n₂) (X.t n₃) (X.t n₄) := fun hl =>
    ⟨⟨TB.tag_fits k kB, TB.tag_fits l hl⟩, by
      have := sB.val_agree m₁ m₂ m₃ m₄ (l₁ ▸ kB) (l₂ ▸ kB) (l₃ ▸ hl) (l₄ ▸ hl) hd
      simpa only [l₁, l₂, l₃, l₄] using this⟩
  have agC : l ∈ TC.life →
      ProductAgree φC ψC U V k l (X.t n₁) (X.t n₂) (X.t n₃) (X.t n₄) := fun hl =>
    ⟨⟨TC.tag_fits k kC, TC.tag_fits l hl⟩, by
      have := sC.val_agree m₁ m₂ m₃ m₄ (l₁ ▸ kC) (l₂ ▸ kC) (l₃ ▸ hl) (l₄ ▸ hl) hd
      simpa only [l₁, l₂, l₃, l₄] using this⟩
  have hsame : k = l → SquareAgree φA U k l (X.t n₁) (X.t n₂) (X.t n₃) (X.t n₄) ∧
      SquareAgree φB V k l (X.t n₁) (X.t n₂) (X.t n₃) (X.t n₄) ∧
      ProductAgree φC ψC U V k l (X.t n₁) (X.t n₂) (X.t n₃) (X.t n₄) :=
    fun e => ⟨agA (e ▸ kA), agB (e ▸ kB), agC (e ▸ kC)⟩
  rcases hident with ⟨c₁₂, c₃₄⟩ | ⟨rfl, c₁₃, c₂₄⟩
  · refine close_levels_core hp2 hq φA φB φC ψC U V hrA hrB hlk hgood e₁ e₂ e₃ e₄
      h₁ h₂ h₃ h₄ c₁₂ c₃₄ (X.residue n₁ m₁) (X.residue n₃ m₃) hrel ?_ hsame
    exact hshared.imp (fun a => ⟨agA a.1, agB a.2⟩)
      (Or.imp (fun a => ⟨agA a.1, agC a.2⟩) (fun a => ⟨agB a.1, agC a.2⟩))
  · -- identifiers match crosswise: use `x₁ - x₃ = x₂ - x₄`
    obtain ⟨⟨a, a'⟩, ⟨_, b'⟩, ⟨_, c'⟩⟩ := hsame rfl
    have sA' : SquareAgree φA U k k (X.t n₁) (X.t n₃) (X.t n₂) (X.t n₄) :=
      ⟨a, by linear_combination a'⟩
    have sB' : SquareAgree φB V k k (X.t n₁) (X.t n₃) (X.t n₂) (X.t n₄) :=
      ⟨⟨TB.tag_fits k kB, TB.tag_fits k kB⟩, by linear_combination b'⟩
    have sC' : ProductAgree φC ψC U V k k (X.t n₁) (X.t n₃) (X.t n₂) (X.t n₄) :=
      ⟨⟨TC.tag_fits k kC, TC.tag_fits k kC⟩, by linear_combination c'⟩
    have res := close_levels_core hp2 hq φA φB φC ψC U V hrA hrB le_rfl hgood e₁ e₃ e₂ e₄
      h₁ h₃ h₂ h₄ c₁₃ c₂₄ (X.residue n₁ m₁) (X.residue n₂ m₂)
      (fun i => by linear_combination hrel i) (Or.inl ⟨sA', sB'⟩) (fun _ => ⟨sA', sB', sC'⟩)
    rcases res with ⟨e, s⟩ | ⟨⟨e, s⟩, _⟩
    · right
      refine ⟨⟨e, s⟩, ?_⟩
      subst e s
      have : ∀ i < k, σ₂ * X.t n₂ i = σ₄ * X.t n₄ i := fun i _ => by
        linear_combination -(hrel i)
      exact signed_label_eq (by omega) h₂ h₄ e₂ e₄ le_rfl le_rfl this
    · exact Or.inl ⟨e, s⟩

/-! ## 10. Distinct labels of a good level have distinct high parts (end of codes.md §3) -/

theorem fieldInput_eq_of_sq_eq (hp2 : p ≠ 2) {r h : ℕ} (φ : TagIso p r h F)
    (R : ℕ → ℕ → ZMod p) (k : ℕ) (t s : ℕ → ℤ)
    (e : fieldInput φ R k t ^ 2 = fieldInput φ R k s ^ 2) :
    rowMap R r k (vec p k 1 t) = rowMap R r k (vec p k 1 s) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
  · exact congrArg Prod.fst (φ.injective h)
  · exfalso
    unfold fieldInput at h
    rw [← map_neg] at h
    have h1 := congrFun (congrArg Prod.snd (φ.injective h)) 0
    simp only [tag, Prod.neg_mk, Pi.neg_apply, Fin.cons_zero] at h1
    exact two_ne_zero_zmod hp2 (by linear_combination h1)

theorem eq_of_sub_eq_sub_swap (hp2 : p ≠ 2) {x y : F} (hxy : x - y = y - x) : x = y := by
  have h2 : (2 : ZMod p) • (x - y) = 0 := by rw [two_smul]; linear_combination hxy
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (two_ne_zero_zmod hp2))

/-- At a good level where tests `A` and `B` are in use, two labels with identical high parts
are equal. -/
theorem high_part_injective (hp2 : p ≠ 2) {q : ℕ} {FA FB : Type*} [Field FA]
    [Algebra (ZMod p) FA] [Field FB] [Algebra (ZMod p) FB]
    (X : PrimaryRows p q) (U V : ℕ → ℕ → ZMod p) (TA : TestData p FA) (TB : TestData p FB)
    (φA : TagIso p TA.r TA.h FA) (φB : TagIso p TB.r TB.h FB)
    (sA : TA.Stored X fun n => fieldInput φA U (X.lev n) (X.t n) ^ 2)
    (sB : TB.Stored X fun n => fieldInput φB V (X.lev n) (X.t n) ^ 2)
    {r k : ℕ} (hrA : r ≤ TA.r) (hrB : r ≤ TB.r) (kA : k ∈ TA.life) (kB : k ∈ TB.life)
    (hgood : JointlyInjective U V r k) {n n' : ℕ} (m : n ∈ X.S) (m' : n' ∈ X.S)
    (l : X.lev n = k) (l' : X.lev n' = k) (h : X.hi n = X.hi n') : n = n' := by
  have hd : ∀ i, X.hi n i + X.hi n i = X.hi n' i + X.hi n' i := fun i => by rw [h]
  have a := sA.val_agree m m' m' m (l ▸ kA) (l' ▸ kA) (l' ▸ kA) (l ▸ kA) hd
  have b := sB.val_agree m m' m' m (l ▸ kB) (l' ▸ kB) (l' ▸ kB) (l ▸ kB) hd
  simp only [l, l'] at a b
  have a' := fieldInput_eq_of_sq_eq hp2 φA U k _ _ (eq_of_sub_eq_sub_swap hp2 a)
  have b' := fieldInput_eq_of_sq_eq hp2 φB V k _ _ (eq_of_sub_eq_sub_swap hp2 b)
  have e := l ▸ X.expansion n m
  have e' := l' ▸ X.expansion n' m'
  have hv : vec p k 1 (X.t n) = vec p k 1 (X.t n') := by
    apply sub_eq_zero.mp
    apply hgood
    · exact rowMap_prefix U hrA (by rw [map_sub, a', sub_self])
    · exact rowMap_prefix V hrB (by rw [map_sub, b', sub_self])
  exact (signed_label_eq (Fact.out : p.Prime).one_le (Or.inl rfl) (Or.inl rfl) e e' le_rfl le_rfl
    (digits_eq_of_vec_eq (Or.inl rfl) (Or.inl rfl) e.bound e'.bound hv)).1

end Tagged

end Erdos1194PerfectDifferences
