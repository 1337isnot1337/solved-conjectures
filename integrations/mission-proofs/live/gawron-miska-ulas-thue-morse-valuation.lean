import Mathlib
import Definitions.Def_Prove2MeThueMorseValuation

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/ThueMorseValuationBasic.lean, ThueMorseValuationCertificate.lean and
ThueMorseValuation.lean, curated by OpenAI Codex and Cinna Davis (discovery issue #429). The
conjecture is Conjecture 5.2 of M. Gawron, P. Miska and M. Ulas, "Arithmetic properties of
coefficients of power series expansion of prod (1-x^(2^n))^t", Monatsh. Math. (2017). Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: imports, `module` and `public section` lines removed and each module wrapped
in a `section`. Backport edits for Mathlib 0df444a with `import Mathlib`: `ite_eq_left` /
`ite_eq_right` written `if_pos` / `if_neg`, and `Finset.mem_antidiagonal` written
`Finset.HasAntidiagonal.mem_antidiagonal`. No other change to the source. The namespace
`ThueMorseBridge` and the final theorem `solution` are new: they prove that the platform's recursive
`coefficient` equals the repository's `t` (the truncated product has Thue-Morse sign coefficients)
and that `valuation` equals `padicValInt 2`, then apply `uniform_witness`.
-/

-- ===== from lean/Conjectures/ThueMorseValuationBasic.lean =====
section
/-!
# The Thue–Morse valuation conjecture

The finite products below stabilize coefficientwise to the product in
Gawron–Miska–Ulas, arXiv:1703.01955v1, §3. The endpoint addresses the general
block-constancy clause of Conjecture 5.2.
-/


namespace ThueMorseValuation

open Polynomial Finset

/-- The first `d` factors of `∏ j, (1 - X^(2^j))`, from the least exponent. -/
noncomputable def truncProduct (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | d + 1 => (1 - X) * expand R 2 (truncProduct R d)

theorem prefix_add (R : Type*) [CommRing R] (s d : ℕ) :
    truncProduct R (s + d) = truncProduct R s * expand R (2 ^ s) (truncProduct R d) := by
  induction s with
  | zero => simp [truncProduct]
  | succ s ih =>
    rw [Nat.succ_add, truncProduct, ih, map_mul, expand_expand, truncProduct, mul_assoc, pow_succ']

theorem prefix_succ (R : Type*) [CommRing R] (d : ℕ) :
    truncProduct R (d + 1) = truncProduct R d * (1 - X ^ (2 ^ d)) := by
  rw [prefix_add, show truncProduct R 1 = 1 - X by simp [truncProduct], map_sub, map_one, expand_X]

theorem prefix_eq_prod (R : Type*) [CommRing R] (d : ℕ) :
    truncProduct R d = ∏ j ∈ range d, (1 - X ^ (2 ^ j)) := by
  induction d with
  | zero => simp [truncProduct]
  | succ d ih => rw [prefix_succ, prod_range_succ, ih]

theorem coeff_prefix_pow_succ (R : Type*) [CommRing R] (d m n : ℕ) (hn : n < 2 ^ d) :
    ((truncProduct R (d + 1)) ^ m).coeff n = ((truncProduct R d) ^ m).coeff n := by
  rw [prefix_succ, mul_pow]
  have he : (1 - X ^ (2 ^ d) : R[X]) ^ m = expand R (2 ^ d) ((1 - X) ^ m) := by
    simp
  rw [he, coeff_mul, sum_eq_single (n, 0)]
  · have hconst : (expand R (2 ^ d) ((1 - X) ^ m)).coeff 0 = 1 := by
      rw [← he, ← constantCoeff_apply, map_pow, map_sub, map_one, map_pow]
      change (1 - (X : R[X]).coeff 0 ^ (2 ^ d)) ^ m = 1
      have hpow : (2 : ℕ) ^ d ≠ 0 := by positivity
      simp [zero_pow hpow]
    change _ * (expand R (2 ^ d) ((1 - X) ^ m)).coeff 0 = _
    rw [hconst, mul_one]
  · intro b hb hne
    obtain ⟨i, j⟩ := b
    have hij : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
    have hj : 0 < j := by
      by_contra! hj
      apply hne
      simp only [Nat.le_zero.mp hj, add_zero] at hij ⊢
      simp [hij]
    rw [coeff_expand (pow_pos (by decide : 0 < (2 : ℕ)) _), if_neg, mul_zero]
    exact fun h => (not_le_of_gt (show j < 2 ^ d by omega)) (Nat.le_of_dvd hj h)
  · simp

theorem coeff_prefix_pow_stable (R : Type*) [CommRing R] (m n d e : ℕ)
    (hn : n < 2 ^ d) (hde : d ≤ e) :
    ((truncProduct R e) ^ m).coeff n = ((truncProduct R d) ^ m).coeff n := by
  induction e, hde using Nat.le_induction with
  | base => rfl
  | succ e hde ih =>
    rw [coeff_prefix_pow_succ R e m n (hn.trans_le (Nat.pow_le_pow_right (by decide) hde)), ih]

/-- The integer coefficient `[X^n] T(X)^m` in the source. -/
noncomputable def t (m n : ℕ) : ℤ :=
  ((truncProduct ℤ n) ^ m).coeff n

theorem t_eq_coeff (m n d : ℕ) (hn : n < 2 ^ d) :
    t m n = ((truncProduct ℤ d) ^ m).coeff n := by
  unfold t
  rcases le_total d n with h | h
  · exact coeff_prefix_pow_stable ℤ m n d n hn h
  · exact (coeff_prefix_pow_stable ℤ m n n d (Nat.lt_two_pow_self) h).symm

theorem coeff_factor (R : Type*) [CommRing R] (m i : ℕ) :
    ((1 - X : R[X]) ^ m).coeff i = (-1) ^ i * (m.choose i : R) := by
  rw [show (1 - X : R[X]) = C (-1) * X + 1 by simp [sub_eq_add_neg, add_comm],
    add_pow, finsetSum_coeff]
  simp only [mul_pow, one_pow, mul_one, coeff_mul_natCast, ← C_pow, coeff_C_mul_X_pow]
  by_cases h : i ∈ range (m + 1)
  · rw [sum_eq_single_of_mem i h]
    · simp [mul_comm]
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using h : m < i)]
    · intro j hj
      simp [show i ≠ j from fun hij => h (hij ▸ hj)]

theorem coeff_prefix_pow_step (R : Type*) [CommRing R] (d m n : ℕ) :
    ((truncProduct R (d + 1)) ^ m).coeff n =
      ∑ i ∈ range (n + 1),
        if 2 ∣ (n - i) then
          ((-1) ^ i * (m.choose i : R)) * ((truncProduct R d) ^ m).coeff ((n - i) / 2)
        else 0 := by
  rw [truncProduct, mul_pow, ← map_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  rw [coeff_factor, coeff_expand (by decide : 0 < (2 : ℕ))]
  split_ifs <;> simp_all


theorem map_truncProduct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : ℕ) :
    (truncProduct R d).map f = truncProduct S d := by
  induction d with
  | zero => simp [truncProduct]
  | succ d ih => simp [truncProduct, Polynomial.map_mul, Polynomial.map_sub, map_expand, ih]

theorem map_truncProduct_pow_mod {N : ℕ} (d m : ℕ) :
    ((truncProduct ℤ d ^ m).map (Int.castRingHom (ZMod N))) = truncProduct (ZMod N) d ^ m := by
  rw [Polynomial.map_pow, map_truncProduct]

theorem cast_t_eq_coeff (N m n d : ℕ) (hn : n < 2 ^ d) :
    (t m n : ZMod N) = ((truncProduct (ZMod N) d) ^ m).coeff n := by
  rw [t_eq_coeff m n d hn]
  change (Int.castRingHom (ZMod N)) _ = _
  rw [← coeff_map, map_truncProduct_pow_mod]

end ThueMorseValuation
end

-- ===== from lean/Conjectures/ThueMorseValuationCertificate.lean =====
section
/-!
# Exact coefficient certificates by base expansion

The product of the nonnegative residue polynomials has coefficients uniformly
below the packing base. Evaluation at that base therefore encodes every
coefficient as one digit. The witnesses use ordinary kernel reduction.
-/


namespace ThueMorseValuation

open Polynomial Finset

private def residue (M i c : ℕ) : ℕ :=
  if i % 2 = 0 then c % M else (M - c % M) % M

private theorem residue_lt (M i c : ℕ) (hM : 0 < M) : residue M i c < M := by
  unfold residue
  split <;> exact Nat.mod_lt _ hM

private theorem cast_residue (M i c : ℕ) (hM : 0 < M) :
    (residue M i c : ZMod M) = (-1) ^ i * (c : ZMod M) := by
  have hi : i = 2 * (i / 2) + i % 2 := by omega
  have hp : (-1 : ZMod M) ^ 2 = 1 := by ring
  conv_rhs => rw [hi, pow_add, pow_mul, hp, one_pow, one_mul]
  unfold residue
  rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h
  · simp [h, ZMod.natCast_mod]
  · rw [if_neg (by omega), ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt c hM).le]
    simp [h, ZMod.natCast_mod]

private noncomputable def residuePolynomial (M m terms : ℕ) : ℕ[X] :=
  ∑ i ∈ range terms, monomial i (residue M i (m.choose i))

private theorem coeff_residuePolynomial (M m terms i : ℕ) :
    (residuePolynomial M m terms).coeff i =
      if i < terms then residue M i (m.choose i) else 0 := by
  unfold residuePolynomial
  simp only [finsetSum_coeff, coeff_monomial]
  by_cases hi : i < terms
  · rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [hi]
    · intro j _ hj
      simp [hj]
  · rw [sum_eq_zero]
    · simp [hi]
    · intro j hj
      simp [show j ≠ i from fun he => hi (he ▸ mem_range.mp hj)]

private def packFactor (m M B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | _, _, c, 0 => (0, c)
  | 0, i, c, _ + 1 => (residue M i c, c * (m - i) / (i + 1))
  | depth + 1, i, c, l + 1 =>
    let h := (l + 1) / 2
    let left := packFactor m M B depth i c h
    let right := packFactor m M B depth (i + h) left.2 (l + 1 - h)
    (left.1 + (right.1 <<< (B * h)), right.2)

private def packFactorTop (m M B l : ℕ) : ℕ :=
  (packFactor m M B (l.log2 + 1) 0 1 l).1

private theorem packFactor_eq (m M B depth i l : ℕ) (hl : l ≤ 2 ^ depth) :
    packFactor m M B depth i (m.choose i) l =
      ((∑ j ∈ range l, residue M (i + j) (m.choose (i + j)) * (2 ^ B) ^ j), m.choose (i + l)) := by
  induction depth generalizing i l with
  | zero =>
    have h : l ≤ 1 := hl
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    · simp [packFactor]
    · simp [packFactor, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]
  | succ depth ih =>
    cases l with
    | zero => simp [packFactor]
    | succ l =>
      let h := (l + 1) / 2
      let k := l + 1 - h
      have he : h + k = l + 1 := by dsimp [h, k]; omega
      have hh : h ≤ 2 ^ depth := by dsimp [h]; rw [pow_succ] at hl; omega
      have hk : k ≤ 2 ^ depth := by dsimp [k, h]; rw [pow_succ] at hl; omega
      rw [packFactor]
      change
        ((packFactor m M B depth i (m.choose i) h).1 +
          ((packFactor m M B depth (i + h) (packFactor m M B depth i (m.choose i) h).2 k).1 <<< (B * h)),
          (packFactor m M B depth (i + h) (packFactor m M B depth i (m.choose i) h).2 k).2) = _
      rw [ih _ _ hh]
      dsimp only
      rw [ih _ _ hk]
      simp only [Prod.mk.injEq, Nat.shiftLeft_eq]
      refine ⟨?_, by rw [Nat.add_assoc i h k, he]⟩
      rw [← he, sum_range_add, sum_mul, pow_mul]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [add_assoc i h j, pow_add, mul_comm ((2 ^ B) ^ h) ((2 ^ B) ^ j), mul_assoc]

private theorem packFactorTop_eq (m M B l : ℕ) :
    packFactorTop m M B l = ∑ j ∈ range l, residue M j (m.choose j) * (2 ^ B) ^ j := by
  have he := congrArg Prod.fst
    (packFactor_eq m M B (l.log2 + 1) 0 l Nat.lt_log2_self.le)
  simpa [packFactorTop] using he

private def packProduct (M m B n : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
    packProduct M m B n d * packFactorTop m M (B * 2 ^ d) (min (m + 1) (n / 2 ^ d + 1))

private noncomputable def residueProduct (M m n : ℕ) : ℕ → ℕ[X]
  | 0 => 1
  | d + 1 =>
    residueProduct M m n d *
      expand ℕ (2 ^ d) (residuePolynomial M m (min (m + 1) (n / 2 ^ d + 1)))

private theorem packProduct_eq (M m B n d : ℕ) :
    packProduct M m B n d = (residueProduct M m n d).eval (2 ^ B) := by
  induction d with
  | zero => simp [packProduct, residueProduct]
  | succ d ih =>
    rw [packProduct, residueProduct, eval_mul, ih, expand_eval, residuePolynomial, eval_finsetSum]
    simp only [eval_monomial]
    congr 1
    simpa only [pow_mul, mul_comm] using
      packFactorTop_eq m M (B * 2 ^ d) (min (m + 1) (n / 2 ^ d + 1))

private theorem eval_one_bound (M m n d : ℕ) (hM : 0 < M) :
    (residueProduct M m n d).eval 1 ≤ ((m + 1) * M) ^ d := by
  induction d with
  | zero => simp [residueProduct]
  | succ d ih =>
    rw [residueProduct, eval_mul, expand_eval, one_pow, residuePolynomial, eval_finsetSum, pow_succ]
    refine Nat.mul_le_mul ih ?_
    simp only [eval_monomial, one_pow, mul_one]
    calc
      _ ≤ ∑ _ ∈ range (min (m + 1) (n / 2 ^ d + 1)), M :=
        sum_le_sum fun i _ => (residue_lt M i _ hM).le
      _ ≤ _ := by simpa using Nat.mul_le_mul_right M (min_le_left (m + 1) (n / 2 ^ d + 1))

private theorem coeff_le_eval_one (p : ℕ[X]) (n : ℕ) : p.coeff n ≤ p.eval 1 := by
  rw [eval_eq_sum]
  simp only [one_pow, mul_one, Polynomial.sum]
  by_cases h : n ∈ p.support
  · exact single_le_sum (fun i _ => Nat.zero_le (p.coeff i)) h
  · rw [notMem_support_iff.mp h]; exact Nat.zero_le _

private theorem eval_eq_divX (p : ℕ[X]) (B : ℕ) : p.eval B = p.coeff 0 + B * p.divX.eval B := by
  conv_lhs => rw [← X_mul_divX_add p, eval_add, eval_mul, eval_X, eval_C, add_comm]

private theorem unpack (p : ℕ[X]) (B n : ℕ) (hB : 0 < B)
    (hcoeff : ∀ i, p.coeff i < B) : p.eval B / B ^ n % B = p.coeff n := by
  induction n generalizing p with
  | zero => simp [eval_eq_divX p B, Nat.mod_eq_of_lt (hcoeff 0)]
  | succ n ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, eval_eq_divX p B, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt (hcoeff 0), zero_add, ih p.divX (fun j => by simpa only [coeff_divX] using hcoeff (j + 1)),
      coeff_divX]

private def packedCoeff (M m d width bound n : ℕ) : ℕ :=
  (packProduct M m width bound d >>> (width * n)) % M

private theorem coeff_residue_factor (M m bound d i : ℕ) (hM : 0 < M) (hi : i ≤ bound) :
    (↑((expand ℕ (2 ^ d) (residuePolynomial M m (min (m + 1) (bound / 2 ^ d + 1)))).coeff i) : ZMod M) =
      ((1 - X ^ (2 ^ d) : (ZMod M)[X]) ^ m).coeff i := by
  have hp : 0 < (2 : ℕ) ^ d := by positivity
  have ht : ((1 - X ^ (2 ^ d) : (ZMod M)[X]) ^ m) = expand (ZMod M) (2 ^ d) ((1 - X) ^ m) := by simp
  rw [ht, coeff_expand hp, coeff_expand hp]
  split_ifs with hd
  · rw [coeff_residuePolynomial, coeff_factor]
    by_cases hc : i / 2 ^ d < m + 1
    · rw [if_pos (lt_min hc (Nat.lt_succ_of_le (Nat.div_le_div_right hi))), cast_residue M _ _ hM]
    · rw [if_neg (not_lt_of_ge ((Nat.le_of_not_gt hc).trans' (min_le_left _ _)))]
      simp [Nat.choose_eq_zero_of_lt (by omega : m < i / 2 ^ d)]
  · simp

private theorem cast_residueProduct_coeff (M m bound d n : ℕ) (hM : 0 < M) (hn : n ≤ bound) :
    ((residueProduct M m bound d).coeff n : ZMod M) = ((truncProduct (ZMod M) d) ^ m).coeff n := by
  induction d generalizing n with
  | zero => by_cases h : n = 0 <;> simp [residueProduct, truncProduct, coeff_one, h]
  | succ d ih =>
    rw [residueProduct, prefix_succ, mul_pow, coeff_mul, coeff_mul, Nat.cast_sum]
    apply sum_congr rfl
    intro ⟨i, j⟩ hij
    have hs : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [Nat.cast_mul, ih i (by omega), coeff_residue_factor M m bound d j hM (by omega)]

private theorem packedCoeff_eq (M m d width bound n : ℕ) (hM : 0 < M)
    (hwidth : ((m + 1) * M) ^ d < 2 ^ width) (hdiv : M ∣ 2 ^ width) (hn : n ≤ bound) :
    (packedCoeff M m d width bound n : ZMod M) = ((truncProduct (ZMod M) d) ^ m).coeff n := by
  have hbound (i : ℕ) : (residueProduct M m bound d).coeff i < 2 ^ width :=
    (coeff_le_eval_one _ i).trans_lt ((eval_one_bound M m bound d hM).trans_lt hwidth)
  rw [packedCoeff, Nat.shiftRight_eq_div_pow, pow_mul, packProduct_eq]
  rw [← Nat.mod_mod_of_dvd _ hdiv, ZMod.natCast_mod,
    unpack _ _ _ (Nat.two_pow_pos width) hbound, cast_residueProduct_coeff M m bound d n hM hn]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem packed_2049 :
    packedCoeff 4096 2049 13 313 6400 6399 = 2048 ∧
    packedCoeff 4096 2049 13 313 6400 6400 = 3072 := by decide +kernel

set_option exponentiation.threshold 350 in
/-- The two base residues used for the uniform family. -/
theorem exponent2049_residues : (t 2049 6399 : ZMod 4096) = 2048 ∧
    (t 2049 6400 : ZMod 4096) = 3072 := by
  constructor
  · rw [cast_t_eq_coeff _ _ _ 13 (by decide),
      ← packedCoeff_eq _ _ _ 313 6400 _ (by decide) (by decide) (by decide) (by decide), packed_2049.1]
    rfl
  · rw [cast_t_eq_coeff _ _ _ 13 (by decide),
      ← packedCoeff_eq _ _ _ 313 6400 _ (by decide) (by decide) (by decide) (by decide), packed_2049.2]
    rfl

/-- A residue modulo a multiple of `2^(v+1)` determines valuation `v`. -/
theorem valuation_of_residue (a b : ℤ) (M v : ℕ)
    (hmod : (a : ZMod M) = (b : ZMod M))
    (hM : (2 : ℤ) ^ (v + 1) ∣ (M : ℤ))
    (hdiv : (2 : ℤ) ^ v ∣ b) (hnot : ¬ (2 : ℤ) ^ (v + 1) ∣ b) :
    padicValInt 2 a = v := by
  have hsub := hM.trans ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod)
  have hsmall : (2 : ℤ) ^ v ∣ (2 : ℤ) ^ (v + 1) := by rw [pow_succ]; exact dvd_mul_right _ _
  have ha : (2 : ℤ) ^ v ∣ a := by
    simpa using dvd_sub hdiv (hsmall.trans hsub)
  have hna : ¬ (2 : ℤ) ^ (v + 1) ∣ a := by
    intro h
    apply hnot
    simpa using dvd_add hsub h
  have ha0 : a ≠ 0 := fun h => hna (h ▸ dvd_zero _)
  have hge := ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) v a).mp ha).resolve_left ha0
  have hlt : ¬ v + 1 ≤ padicValInt 2 a := fun h =>
    hna ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) (v + 1) a).mpr (Or.inr h))
  omega

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem packed_17 :
    packedCoeff (2 ^ 20) 17 9 226 504 503 = 786432 ∧
    packedCoeff (2 ^ 20) 17 9 226 504 504 = 524288 := by decide +kernel

/-- The exponent-17 coefficients at indices 503 and 504 have different valuations. -/
theorem exponent17_witness :
    padicValInt 2 (t 17 503) = 18 ∧ padicValInt 2 (t 17 504) = 19 := by
  constructor
  · apply valuation_of_residue _ 786432 (2 ^ 20) 18
    · rw [cast_t_eq_coeff _ _ _ 9 (by decide), ← packedCoeff_eq _ _ _ 226 504 _ (by decide) (by decide) (by decide) (by decide),
        packed_17.1]
      rfl
    · decide
    · decide
    · decide
  · apply valuation_of_residue _ 524288 (2 ^ 20) 19
    · rw [cast_t_eq_coeff _ _ _ 9 (by decide), ← packedCoeff_eq _ _ _ 226 504 _ (by decide) (by decide) (by decide) (by decide),
        packed_17.2]
      rfl
    · decide
    · decide
    · decide

/-- The general clause of Conjecture 5.2 for a given exponent parameter. -/
def BlockValuation (k : ℕ) : Prop :=
  ∃ A : ℕ → ℕ, StrictMono A ∧ A 0 = 0 ∧
    ∀ n j : ℕ, j < 2 ^ k →
      padicValInt 2 (t (2 ^ k + 1) (2 ^ k * n + j)) = A (padicValNat 2 (n + 1))

/-- The general clause of Gawron–Miska–Ulas Conjecture 5.2 is false. -/
theorem not_conjecture52 : ¬ ∀ k : ℕ, 2 ≤ k → BlockValuation k := by
  intro h
  obtain ⟨_, _, _, hA⟩ := h 4 (by decide)
  have he := (hA 31 7 (by decide)).trans (hA 31 8 (by decide)).symm
  change padicValInt 2 (t 17 503) = padicValInt 2 (t 17 504) at he
  rw [exponent17_witness.1, exponent17_witness.2] at he
  omega

end ThueMorseValuation
end

-- ===== from lean/Conjectures/ThueMorseValuation.lean =====
section
/-! Uniform transfer of the Thue–Morse valuation counterexamples. -/


namespace ThueMorseValuation

open Polynomial Finset

private theorem natDegree_truncProduct_lt (R : Type*) [CommRing R] (s : ℕ) :
    (truncProduct R s).natDegree < 2 ^ s := by
  induction s with
  | zero => simp [truncProduct]
  | succ s ih =>
    have hfactor : (1 - X ^ (2 ^ s) : R[X]).natDegree ≤ 2 ^ s := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_X_pow_le _))
      simp
    rw [prefix_succ, pow_succ]
    apply lt_of_le_of_lt natDegree_mul_le
    omega

private theorem coeff_truncProduct_sign (s r : ℕ) (hr : r < 2 ^ s) :
    (truncProduct ℤ s).coeff r = 1 ∨ (truncProduct ℤ s).coeff r = -1 := by
  induction s generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this, truncProduct]
  | succ s ih =>
    rw [prefix_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
    by_cases h : r < 2 ^ s
    · simpa [Nat.not_le.mpr h] using ih r h
    · have hle : 2 ^ s ≤ r := Nat.le_of_not_gt h
      have hzero := coeff_eq_zero_of_natDegree_lt ((natDegree_truncProduct_lt ℤ s).trans_le hle)
      rw [hzero, if_pos hle, zero_sub]
      have hr' : r - 2 ^ s < 2 ^ s := by rw [pow_succ] at hr; omega
      rcases ih (r - 2 ^ s) hr' with hp | hm
      · right; rw [hp]
      · left; simp [hm]

private theorem cast_mod_two_frobenius (p : ℤ[X]) (s : ℕ) :
    C (2 : ℤ) ∣ p ^ (2 ^ s) - expand ℤ (2 ^ s) p := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let f : ℤ →+* ZMod 2 := Int.castRingHom _
  have hf : iterateFrobenius (ZMod 2) 2 s = RingHom.id _ := by
    ext a
    rw [iterateFrobenius_def, RingHom.id_apply]
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have he : (p ^ (2 ^ s)).map f = (expand ℤ (2 ^ s) p).map f := by
    rw [Polynomial.map_pow, map_expand, ← map_iterateFrobenius_expand 2 (p.map f) s, hf, map_id]
  rw [C_dvd_iff_dvd_coeff]
  intro n
  have hn := congrArg (fun q : (ZMod 2)[X] => q.coeff n) he
  simp only [coeff_map] at hn
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [coeff_sub, Int.cast_sub, sub_eq_zero]
  exact hn

private theorem square_lift (a b : ℤ[X]) (j : ℕ) (h : C (2 ^ (j + 1) : ℤ) ∣ a - b) :
    C (2 ^ ((j + 1) + 1) : ℤ) ∣ a ^ 2 - b ^ 2 := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q * (C (2 ^ j : ℤ) * q + b), ?_⟩
  calc
    a ^ 2 - b ^ 2 = (a - b) * ((a - b) + C 2 * b) := by simp; ring
    _ = C (2 ^ ((j + 1) + 1) : ℤ) * (q * (C (2 ^ j : ℤ) * q + b)) := by
      rw [hq]
      simp only [pow_succ (2 : ℤ), map_mul]
      ring

private theorem lift_frobenius (p : ℤ[X]) (s j : ℕ) :
    C (2 ^ (j + 1) : ℤ) ∣ p ^ (2 ^ s * 2 ^ j) - (expand ℤ (2 ^ s) p) ^ (2 ^ j) := by
  induction j with
  | zero => simpa using cast_mod_two_frobenius p s
  | succ j ih =>
    simpa only [pow_succ (2 : ℕ) j, ← mul_assoc, pow_mul _ _ 2] using square_lift _ _ j ih

private theorem coeff_mul_expand (R : Type*) [CommRing R]
    (a b : R[X]) (p u r : ℕ) (hp : 0 < p) (hr : r < p) (ha : a.natDegree < p) :
    (a * expand R p b).coeff (p * u + r) = a.coeff r * b.coeff u := by
  rw [coeff_mul, sum_eq_single (r, p * u)]
  · exact congrArg (a.coeff r * ·) (coeff_expand_mul' hp b u)
  · intro ⟨i, j⟩ hij hne
    have hsum : i + j = p * u + r := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : p ≤ i
    · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_le hi), zero_mul]
    · rw [coeff_expand hp]
      split_ifs with hd
      · obtain ⟨v, rfl⟩ := hd
        have hh := congrArg (· % p) hsum
        have hi' : i = r := by
          simpa [Nat.add_mod, Nat.mod_eq_of_lt (lt_of_not_ge hi), Nat.mod_eq_of_lt hr] using hh
        exact False.elim (hne (Prod.ext hi' (by omega)))
      · rw [mul_zero]
  · simp [add_comm]

/-- Splitting off the low binary digits transfers each base coefficient
modulo `2^12`, with a sign from the initial product. -/
theorem lifted_coeff (s u r : ℕ) (hr : r < 2 ^ s) :
    (t (2 ^ (s + 11) + 1) (2 ^ s * u + r) : ZMod 4096) =
      ((truncProduct ℤ s).coeff r : ZMod 4096) * (t 2049 u : ZMod 4096) := by
  let d := u
  have hu : u < 2 ^ d := Nat.lt_two_pow_self
  have hs : 0 < (2 : ℕ) ^ s := by positivity
  have hbound : 2 ^ s * u + r < 2 ^ (s + d) := by
    rw [pow_add]
    calc
      _ < 2 ^ s * u + 2 ^ s := Nat.add_lt_add_left hr _
      _ = 2 ^ s * (u + 1) := by rw [mul_add, mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  let f : ℤ →+* ZMod 4096 := Int.castRingHom _
  let p := truncProduct ℤ (s + d)
  let q := truncProduct ℤ d
  have hyp := lift_frobenius p s 11
  change C (4096 : ℤ) ∣ _ at hyp
  obtain ⟨w, hw⟩ := hyp
  have hzero : (p ^ (2 ^ s * 2 ^ 11) - (expand ℤ (2 ^ s) p) ^ (2 ^ 11)).map f = 0 := by
    rw [hw, Polynomial.map_mul, map_C, show f 4096 = 0 from (ZMod.intCast_zmod_eq_zero_iff_dvd 4096 4096).mpr (dvd_refl _), C_0, zero_mul]
  rw [Polynomial.map_sub, sub_eq_zero, Polynomial.map_pow, Polynomial.map_pow, map_expand] at hzero
  have he : p.map f ^ (2 ^ (s + 11)) = expand (ZMod 4096) (2 ^ s) (p.map f ^ 2048) := by
    rw [pow_add, hzero, ← map_pow]
    rfl
  have hsplit : p.map f = (truncProduct ℤ s).map f * expand (ZMod 4096) (2 ^ s) (q.map f) := by
    simp only [p, q, prefix_add, Polynomial.map_mul, map_expand]
  have hcoeff : (q.map f * p.map f ^ 2048).coeff u = (q.map f ^ 2049).coeff u := by
    rw [show q.map f ^ 2049 = q.map f * q.map f ^ 2048 by rw [pow_succ'], coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro i hi
    have hu' : i.2 < 2 ^ d := by
      have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      omega
    dsimp only [p, q]
    rw [map_truncProduct, map_truncProduct]
    rw [coeff_prefix_pow_stable _ _ _ _ _ hu' (by omega)]
  have hpdeg := natDegree_truncProduct_lt (ZMod 4096) s
  rw [cast_t_eq_coeff 4096 _ _ (s + d) hbound, cast_t_eq_coeff 4096 _ _ d hu]
  rw [← map_truncProduct_pow_mod, ← map_truncProduct_pow_mod, Polynomial.map_pow]
  change (p.map f ^ (2 ^ (s + 11) + 1)).coeff _ = _ * ((q ^ 2049).map f).coeff u
  rw [pow_succ', he]
  nth_rw 1 [hsplit]
  rw [mul_assoc, ← map_mul]
  rw [coeff_mul_expand _ _ _ _ _ _ hs hr (by rwa [map_truncProduct])]
  rw [hcoeff, Polynomial.map_pow, coeff_map]
  rfl

/-- For every `k ≥ 11`, the adjacent coefficients in the written witness
have valuations eleven and ten, respectively. -/
theorem uniform_witness (k : ℕ) (hk : 11 ≤ k) :
    let N := 25 * 2 ^ (k - 3)
    padicValInt 2 (t (2 ^ k + 1) (N - 1)) = 11 ∧
      padicValInt 2 (t (2 ^ k + 1) N) = 10 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 11 s]
  dsimp only
  have hN : 25 * 2 ^ (s + 11 - 3) = 2 ^ s * 6400 := by
    rw [show s + 11 - 3 = s + 8 by omega, pow_add]
    ring
  have hs : 0 < (2 : ℕ) ^ s := Nat.two_pow_pos s
  have hNsub : 2 ^ s * 6400 - 1 = 2 ^ s * 6399 + (2 ^ s - 1) := by
    rw [show (2 : ℕ) ^ s * 6400 = 2 ^ s * 6399 + 2 ^ s from Nat.mul_succ _ _]
    omega
  rw [hN, hNsub]
  have hminus := lifted_coeff s 6399 (2 ^ s - 1) (by omega)
  have hplus := lifted_coeff s 6400 0 hs
  rw [exponent2049_residues.1] at hminus
  rw [add_zero, exponent2049_residues.2] at hplus
  constructor
  · rcases coeff_truncProduct_sign s (2 ^ s - 1) (by omega) with h | h
    · apply valuation_of_residue _ 2048 4096 11 _ (by decide) (by decide) (by decide)
      simpa [h] using hminus
    · apply valuation_of_residue _ (-2048) 4096 11 _ (by decide) (by decide) (by decide)
      simpa [h] using hminus
  · rcases coeff_truncProduct_sign s 0 hs with h | h
    · apply valuation_of_residue _ 3072 4096 10 _ (by decide) (by decide) (by decide)
      simpa [h] using hplus
    · apply valuation_of_residue _ (-3072) 4096 10 _ (by decide) (by decide) (by decide)
      simpa [h] using hplus

/-- Block constancy fails at each exponent parameter `k ≥ 11`, with both
indices in the block with quotient three. -/
theorem not_blockValuation_of_ge_eleven (k : ℕ) (hk : 11 ≤ k) : ¬ BlockValuation k := by
  rintro ⟨_, _, _, hA⟩
  let p := 2 ^ (k - 3)
  have hp : 0 < p := Nat.two_pow_pos _
  have hpow : 2 ^ k = 8 * p := by
    conv_lhs => rw [show k = 3 + (k - 3) by omega, pow_add]
    rfl
  have h1 := hA 3 (p - 1) (by rw [hpow]; omega)
  have h2 := hA 3 p (by rw [hpow]; omega)
  have he := h1.trans h2.symm
  have hidx1 : 2 ^ k * 3 + (p - 1) = 25 * p - 1 := by rw [hpow]; omega
  have hidx2 : 2 ^ k * 3 + p = 25 * p := by rw [hpow]; omega
  rw [hidx1, hidx2] at he
  have hw := uniform_witness k hk
  change padicValInt 2 (t (2 ^ k + 1) (25 * p - 1)) = 11 ∧
    padicValInt 2 (t (2 ^ k + 1) (25 * p)) = 10 at hw
  rw [hw.1, hw.2] at he
  omega

end ThueMorseValuation
end

open Prove2MeThueMorseValuation

open scoped BigOperators

/-! Bridge (new for this port): the platform's recursive `coefficient` equals the repository's
`ThueMorseValuation.t`, and the platform's `valuation` equals `padicValInt 2`. -/
namespace ThueMorseBridge

open Polynomial

theorem thueSign_double (i : ℕ) : thueSign (2 * i) = thueSign i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  · unfold thueSign
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left i (by norm_num : 0 < 2)]

theorem thueSign_double_add_one (i : ℕ) : thueSign (2 * i + 1) = -thueSign i := by
  unfold thueSign
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [h1, h2, List.sum_cons, pow_add]
  ring

theorem coeff_truncProduct (d j : ℕ) (hj : j < 2 ^ d) :
    (ThueMorseValuation.truncProduct ℤ d).coeff j = thueSign j := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst this
    simp [ThueMorseValuation.truncProduct, thueSign]
  | succ d ih =>
    rw [ThueMorseValuation.truncProduct, sub_mul, one_mul, coeff_sub]
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have hi : i < 2 ^ d := by rw [pow_succ] at hj; omega
      rw [coeff_expand (by norm_num), if_pos (dvd_mul_right 2 i),
        Nat.mul_div_cancel_left i (by norm_num : 0 < 2), ih i hi, thueSign_double]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · have hx : (X * expand ℤ 2 (ThueMorseValuation.truncProduct ℤ d)).coeff (2 * i) =
            (expand ℤ 2 (ThueMorseValuation.truncProduct ℤ d)).coeff (2 * i - 1) := by
          rw [show 2 * i = (2 * i - 1) + 1 by omega, coeff_X_mul]
          simp
        rw [hx, coeff_expand (by norm_num), if_neg (by omega)]
        simp
    · have hi : i < 2 ^ d := by rw [pow_succ] at hj; omega
      rw [coeff_X_mul, coeff_expand (by norm_num), if_neg (by omega),
        coeff_expand (by norm_num), if_pos (dvd_mul_right 2 i),
        Nat.mul_div_cancel_left i (by norm_num : 0 < 2), ih i hi, thueSign_double_add_one]
      simp

theorem coefficient_eq_coeff (d m n : ℕ) (hn : n < 2 ^ d) :
    coefficient m n = ((ThueMorseValuation.truncProduct ℤ d) ^ m).coeff n := by
  induction m generalizing n with
  | zero => simp [coefficient, coeff_one]
  | succ m ih =>
    rw [coefficient, pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_truncProduct d j (by omega), ih (n - j) (by omega)]

theorem coefficient_eq_t (m n : ℕ) : coefficient m n = ThueMorseValuation.t m n :=
  coefficient_eq_coeff n m n Nat.lt_two_pow_self

theorem valuation_eq (x : ℤ) : valuation x = padicValInt 2 x := by
  unfold valuation
  rw [Nat.factorization_def _ Nat.prime_two]
  rfl

end ThueMorseBridge

theorem solution (k : ℕ) (hk : 11 ≤ k) :
    let m := 2^k+1
    let N := 25*2^(k-3)
    coefficient m (N-1)≠0 ∧ coefficient m N≠0 ∧
    valuation (coefficient m (N-1))=11 ∧ valuation (coefficient m N)=10 := by
  intro m N
  have hw := ThueMorseValuation.uniform_witness k hk
  have h1 : valuation (coefficient m (N-1)) = 11 := by
    rw [ThueMorseBridge.valuation_eq, ThueMorseBridge.coefficient_eq_t]; exact hw.1
  have h2 : valuation (coefficient m N) = 10 := by
    rw [ThueMorseBridge.valuation_eq, ThueMorseBridge.coefficient_eq_t]; exact hw.2
  refine ⟨?_, ?_, h1, h2⟩
  · intro h0; rw [h0] at h1; simp [valuation] at h1
  · intro h0; rw [h0] at h2; simp [valuation] at h2
