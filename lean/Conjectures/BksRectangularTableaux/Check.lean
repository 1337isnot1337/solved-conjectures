-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksRectangularTableaux.Poly

/-!
# Rectangular tableaux: a verified checker for small rectangles

The checker evaluates the canceled quotient (R1) at a natural number `B` larger than every
coefficient (Kronecker substitution): `F(B) = ∏_a (B^a - 1) / ∏_b (B^b - 1)`.  The base-`B` digits
of `F(B)` are then the coefficients `f_k`, and the comparisons `f_{k-1} ≤ f_k` are read off.  The
bound on the coefficients is the number of tableaux `F(1) = ∏_a a / ∏_b b`, obtained by canceling
`(1 - X)` from every factor of (R1).  All arithmetic is on natural numbers.
-/

open Polynomial BksSkewNormality

namespace BksRectangularTableaux

/-! ## The computation -/

/-- `∏_{i < len} g (s + i)`, as a balanced product tree (with a depth bound `f`). -/
def prodDC (g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, s, len => if len = 0 then 1 else if len = 1 then g s else 0
  | f + 1, s, len =>
    if len ≤ 1 then (if len = 0 then 1 else g s) else
      prodDC g f s (len / 2) * prodDC g f (s + len / 2) (len - len / 2)

/-- `∏_{i < m} g i`. -/
def prodTo (g : ℕ → ℕ) (m : ℕ) : ℕ := prodDC g m 0 m

/-- `∏_a g a` over the numerator exponents `a = L + d + i`, `i < (d - 1)(L - 1)`. -/
def numN (g : ℕ → ℕ) (d L : ℕ) : ℕ := prodTo (fun i => g (L + d + i)) ((d - 1) * (L - 1))

/-- `∏_b g b` over the denominator exponents `b = i + j + 2`, `i < d - 1`, `j < L - 1`. -/
def denN (g : ℕ → ℕ) (d L : ℕ) : ℕ := prodTo (fun i => prodTo (fun j => g (i + j + 2)) (L - 1)) (d - 1)

/-- The number of tableaux `∏_a a / ∏_b b`. -/
def tabCount (d L : ℕ) : ℕ := numN id d L / denN id d L

/-- The Kronecker base. -/
def base (d L : ℕ) : ℕ := tabCount d L + 1

/-- `F(B)` with `B = base d L`. -/
def value (d L : ℕ) : ℕ :=
  numN (fun a => base d L ^ a - 1) d L / denN (fun a => base d L ^ a - 1) d L

/-- The base-`B` digits `0, …, len - 1` of `V` are weakly increasing.  Divide and conquer on the
block of digits, so that the total size of the intermediate numbers stays small. -/
def blk (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, len => decide (len ≤ 1)
  | f + 1, V, len =>
    if len ≤ 1 then true else
      blk B f (V % B ^ (len / 2)) (len / 2) && blk B f (V / B ^ (len / 2)) (len - len / 2) &&
        decide (V % B ^ (len / 2) / B ^ (len / 2 - 1) % B ≤ V / B ^ (len / 2) % B)

/-- The check for one rectangle: digits `1, …, ⌊D/2⌋` of `F(B)` are weakly increasing. -/
def check (d L : ℕ) : Bool :=
  blk (base d L) 64 (value d L / base d L) (topDeg d L / 2)

/-! ## Soundness -/

lemma prodDC_eq (g : ℕ → ℕ) : ∀ (f s len : ℕ), len ≤ 2 ^ f →
    prodDC g f s len = ∏ i ∈ Finset.range len, g (s + i) := by
  intro f
  induction f with
  | zero =>
    intro s len hl
    rcases (show len = 0 ∨ len = 1 by simp at hl; omega) with h | h <;> subst h <;> simp [prodDC]
  | succ f ih =>
    intro s len hl
    by_cases h1 : len ≤ 1
    · rcases (show len = 0 ∨ len = 1 by omega) with h | h <;> subst h <;> simp [prodDC]
    · simp only [prodDC, h1, ↓reduceIte]
      rw [ih _ _ (by rw [pow_succ] at hl; omega), ih _ _ (by rw [pow_succ] at hl; omega)]
      conv_rhs => rw [show len = len / 2 + (len - len / 2) by omega, Finset.prod_range_add]
      simp only [add_assoc]

lemma prodTo_eq (g : ℕ → ℕ) (m : ℕ) : prodTo g m = ∏ i ∈ Finset.range m, g i := by
  rw [prodTo, prodDC_eq g m 0 m (Nat.lt_two_pow_self).le]; simp

lemma denN_eq (g : ℕ → ℕ) (d L : ℕ) :
    denN g d L = ∏ x ∈ Finset.range (d - 1) ×ˢ Finset.range (L - 1), g (x.1 + x.2 + 2) := by
  rw [denN, prodTo_eq, Finset.prod_product]
  exact Finset.prod_congr rfl fun i _ => prodTo_eq _ _

lemma numN_eq (g : ℕ → ℕ) (d L : ℕ) :
    numN g d L = ∏ i ∈ Finset.range ((d - 1) * (L - 1)), g (L + d + i) := by
  rw [numN, prodTo_eq]

/-- `1 - X^e = (1 - X) [e]`. -/
lemma one_sub_eq (e : ℕ) : (1 - (X : ℤ[X]) ^ e) = (1 - X) * ∑ i ∈ Finset.range e, X ^ i := by
  rw [mul_comm, geom_sum_mul_neg]

lemma prod_one_sub_eq {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    ∏ i ∈ s, (1 - (X : ℤ[X]) ^ e i) =
      (1 - X) ^ s.card * ∏ i ∈ s, ∑ j ∈ Finset.range (e i), X ^ j := by
  rw [Finset.prod_congr rfl fun i _ => one_sub_eq (e i), Finset.prod_mul_distrib,
    Finset.prod_const]

/-- `F(1) ∏ b = ∏ a`: the hook length formula for the rectangle. -/
lemma eval_one_shifted {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    (shifted d L).eval 1 * (denN id d L : ℤ) = (numN id d L : ℤ) := by
  have h := shifted_mul_denProd hd hL
  rw [denProd, numProd, prod_one_sub_eq, prod_one_sub_eq] at h
  have hc : (Finset.range (d - 1) ×ˢ Finset.range (L - 1)).card =
      (Finset.range ((d - 1) * (L - 1))).card := by simp
  rw [hc] at h
  have hne : ((1 - X : ℤ[X]) ^ (Finset.range ((d - 1) * (L - 1))).card) ≠ 0 :=
    pow_ne_zero _ (by simpa using one_sub_X_pow_ne_zero (e := 1) one_pos)
  have h2 : shifted d L * ∏ x ∈ Finset.range (d - 1) ×ˢ Finset.range (L - 1),
      ∑ j ∈ Finset.range (x.1 + x.2 + 2), (X : ℤ[X]) ^ j =
      ∏ i ∈ Finset.range ((d - 1) * (L - 1)), ∑ j ∈ Finset.range (L + d + i), (X : ℤ[X]) ^ j :=
    mul_left_cancel₀ hne (by linear_combination h)
  have h3 := congrArg (eval 1) h2
  simp only [eval_mul, eval_prod, eval_finsetSum, eval_pow, eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h3
  rw [denN_eq, numN_eq]
  push_cast
  exact h3

lemma eval_one_shifted_eq_card (d L : ℕ) :
    (shifted d L).eval 1 = ((tabs (rect d L)).card : ℤ) := by
  simp [shifted, eval_finsetSum]

lemma count_le_card (d L k : ℕ) : count d L k ≤ (tabs (rect d L)).card :=
  Finset.card_filter_le _ _

lemma card_eq_tabCount {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    (tabs (rect d L)).card = tabCount d L := by
  have h := eval_one_shifted hd hL
  rw [eval_one_shifted_eq_card] at h
  have hpos : 0 < denN id d L := by
    rw [denN_eq]; exact Finset.prod_pos fun x _ => by simp
  have h' : (tabs (rect d L)).card * denN id d L = numN id d L := by exact_mod_cast h
  rw [tabCount, ← h', Nat.mul_div_cancel _ hpos]

lemma coeff_lt_base {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (k : ℕ) :
    (count d L k : ℤ) < base d L := by
  have := count_le_card d L k
  rw [card_eq_tabCount hd hL] at this
  rw [base]; push_cast; exact_mod_cast Nat.lt_succ_of_le this

/-- Base-`B` digits of a polynomial with coefficients in `[0, B)`. -/
lemma eval_digit (p : ℤ[X]) {B : ℤ} (hB : 0 < B) (hc : ∀ k, 0 ≤ p.coeff k ∧ p.coeff k < B) :
    ∀ k, p.eval B / B ^ k % B = p.coeff k := by
  intro k
  induction k generalizing p with
  | zero =>
    have h := X_mul_divX_add p
    rw [pow_zero, Int.ediv_one]
    conv_lhs => rw [← h]
    rw [eval_add, eval_mul, eval_X, eval_C, add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (hc 0).1 (hc 0).2
  | succ k ih =>
    have h := X_mul_divX_add p
    have hq : ∀ j, 0 ≤ (divX p).coeff j ∧ (divX p).coeff j < B := fun j => by
      rw [coeff_divX]; exact hc (j + 1)
    rw [← coeff_divX, ← ih (divX p) hq]
    conv_lhs => rw [← h]
    rw [pow_succ', ← Int.ediv_ediv_of_nonneg hB.le, eval_add, eval_mul, eval_X, eval_C, add_comm,
      Int.add_mul_ediv_left _ _ hB.ne', Int.ediv_eq_zero_of_lt (hc 0).1 (hc 0).2, zero_add]

lemma prod_sub_one_pos {ι : Type*} (s : Finset ι) (e : ι → ℕ) (B : ℕ) (hB : 2 ≤ B)
    (he : ∀ i ∈ s, 1 ≤ e i) : 0 < ∏ i ∈ s, (B ^ e i - 1) :=
  Finset.prod_pos fun i hi => by
    have : B ≤ B ^ e i := Nat.le_self_pow (by have := he i hi; omega) B
    omega

lemma eval_one_sub_nat (B e : ℕ) (he : 1 ≤ B ^ e) :
    (1 - (X : ℤ[X]) ^ e).eval (B : ℤ) = -((B ^ e - 1 : ℕ) : ℤ) := by
  simp only [eval_sub, eval_one, eval_pow, eval_X]
  push_cast [he]; ring

lemma eval_base_shifted {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    (shifted d L).eval (base d L : ℤ) = (value d L : ℤ) := by
  set B := base d L
  have hB : 2 ≤ B ∨ B = 1 := by simp only [B, base]; omega
  have hB2 : 1 ≤ B := by simp [B, base]
  have h := congrArg (eval (B : ℤ)) (shifted_mul_denProd hd hL)
  rw [eval_mul, denProd, numProd, eval_prod, eval_prod] at h
  have hp : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ hB2
  simp only [eval_one_sub_nat B _ (hp _), Finset.prod_neg] at h
  have hc : (Finset.range (d - 1) ×ˢ Finset.range (L - 1)).card =
      (Finset.range ((d - 1) * (L - 1))).card := by simp
  rw [hc] at h
  have hsign : ((-1 : ℤ) ^ (Finset.range ((d - 1) * (L - 1))).card) ≠ 0 := by
    exact pow_ne_zero _ (by norm_num)
  have h2 : (shifted d L).eval (B : ℤ) * (denN (fun a => B ^ a - 1) d L : ℤ) =
      (numN (fun a => B ^ a - 1) d L : ℤ) := by
    rw [denN_eq, numN_eq]; push_cast
    apply mul_left_cancel₀ hsign
    linear_combination h
  -- divisibility in ℕ
  rcases hB with hB | hB
  · have hpos : 0 < denN (fun a => B ^ a - 1) d L := by
      rw [denN_eq]; exact prod_sub_one_pos _ _ B hB fun x _ => by omega
    have hnn : 0 ≤ (shifted d L).eval (B : ℤ) := by
      by_contra hneg
      rw [not_le] at hneg
      have : (shifted d L).eval (B : ℤ) * (denN (fun a => B ^ a - 1) d L : ℤ) < 0 :=
        mul_neg_of_neg_of_pos hneg (by exact_mod_cast hpos)
      rw [h2] at this
      exact absurd this (not_lt.2 (by positivity))
    obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hnn
    rw [hv] at h2 ⊢
    have h3 : v * denN (fun a => B ^ a - 1) d L = numN (fun a => B ^ a - 1) d L := by
      exact_mod_cast h2
    rw [value, ← h3, Nat.mul_div_cancel _ hpos]
  · exfalso
    have h1 := card_eq_tabCount hd hL
    have h2 := count_le_card d L 0
    rw [count_zero] at h2
    simp only [B, base] at hB
    omega

lemma digit_mod {B : ℕ} (hB : 0 < B) (V : ℕ) {h j : ℕ} (hj : j < h) :
    V % B ^ h / B ^ j % B = V / B ^ j % B := by
  have hV : V = V % B ^ h + B ^ j * (B ^ (h - j) * (V / B ^ h)) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj.le, Nat.mod_add_div]
  have h1 : V / B ^ j = V % B ^ h / B ^ j + B ^ (h - j) * (V / B ^ h) := by
    conv_lhs => rw [hV]
    rw [Nat.add_mul_div_left _ _ (pow_pos hB j)]
  rw [h1, show B ^ (h - j) * (V / B ^ h) = B * (B ^ (h - j - 1) * (V / B ^ h)) by
    rw [← mul_assoc, ← pow_succ']; congr 2; omega, Nat.add_mul_mod_self_left]

lemma digit_div {B : ℕ} (V h j : ℕ) : V / B ^ h / B ^ j = V / B ^ (h + j) := by
  rw [Nat.div_div_eq_div_mul, pow_add]

/-- Soundness of the block check. -/
lemma blk_spec {B : ℕ} (hB : 0 < B) : ∀ (f V len : ℕ), blk B f V len = true →
    ∀ j, j + 1 < len → V / B ^ j % B ≤ V / B ^ (j + 1) % B := by
  intro f
  induction f with
  | zero => intro V len h j hj; simp [blk] at h; omega
  | succ f ih =>
    intro V len h j hj
    have hlen : ¬ len ≤ 1 := by omega
    simp only [blk, hlen, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    set m := len / 2 with hm
    have hm1 : 1 ≤ m := by omega
    have hm2 : m < len := by omega
    rcases lt_trichotomy (j + 1) m with hj' | hj' | hj'
    · have := ih _ _ h1 j hj'
      rwa [digit_mod hB V (by omega), digit_mod hB V hj'] at this
    · rw [digit_mod hB V (by omega), show m - 1 = j by omega] at h3
      rw [hj']; exact h3
    · have := ih _ _ h2 (j - m) (by omega)
      rw [digit_div, digit_div, show m + (j - m) = j by omega,
        show m + (j - m + 1) = j + 1 by omega] at this
      exact this

/-- Soundness of the checker. -/
theorem check_sound {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hc : check d L = true) {k : ℕ}
    (hk2 : 2 ≤ k) (hk : k ≤ topDeg d L / 2) : count d L (k - 1) ≤ count d L k := by
  set B := base d L
  have hB0 : 0 < B := by simp [B, base]
  have hB : (0 : ℤ) < B := by exact_mod_cast hB0
  have hdig : ∀ j, (count d L j : ℤ) = ((value d L / B ^ j % B : ℕ) : ℤ) := by
    intro j
    have := eval_digit (shifted d L) hB (fun k => by
      rw [coeff_shifted]; exact ⟨by positivity, coeff_lt_base hd hL k⟩) j
    rw [eval_base_shifted hd hL, coeff_shifted] at this
    rw [← this]; push_cast; rfl
  have h := blk_spec hB0 _ _ _ hc (k - 2) (by omega)
  rw [show value d L / base d L = value d L / B ^ 1 by rw [pow_one]] at h
  rw [digit_div, digit_div,
    show 1 + (k - 2) = k - 1 by omega, show 1 + (k - 2 + 1) = k by omega] at h
  have e1 := hdig (k - 1)
  have e2 := hdig k
  have : (count d L (k - 1) : ℤ) ≤ count d L k := by rw [e1, e2]; exact_mod_cast h
  exact_mod_cast this

end BksRectangularTableaux
