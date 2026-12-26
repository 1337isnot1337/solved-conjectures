import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Decoding two words from their sum and two masked binary fractions (planes.md)

For a word `w` with `4^a ≤ w < (3/2) 4^a` (level `a`), planes.md uses two binary fractions.
`oddFrac a w` has the bit `w_{2j+1} xor (j mod 2)` at place `2^{-j-1}` for `j < a`, and a final
`1` at place `2^{-a-1}`. The even fraction uses the bits `w_{2j}` in the same way.

* `level_of_sum`: the word sum gives `k = max a b` and whether `a = b`.
* `frac_length_eq`: an exactly read fraction gives the level of its word (terminal bit).
* `decode_words` (case `a ≥ b`): if `v, v'` have level `b ≤ a`, `w + v = w' + v'`, the even
  fractions of `v, v'` are equal, and the odd fractions (of length `a`) of `w, w'` are closer
  than `2^{-b-3}`, then `w = w'` and `v = v'`.
* `decode_words_of_lt` (case `a < b`): the same with the two fractions exchanged.

The core is `high_digits_eq` (the "111 against 000" argument with the alternating mask and the
carry lemma `carry_bits`) and `low_digits` (recovering the low `2b` bits from the sum).
-/

namespace CillerueloQuasiSidon

/-- Horner numerator of a binary fraction: `fracNum d a = ∑_{j<a} d j 2^{a-1-j}`. -/
def fracNum (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => 2 * fracNum d a + d a

/-- Bit `i` of `n`. -/
def bitAt (n i : ℕ) : ℕ := n / 2 ^ i % 2

/-- The masked bit `w_{2j+c} xor (j mod 2)`, used at place `2^{-j-1}`. -/
def maskedBit (c w j : ℕ) : ℕ := (bitAt w (2 * j + c) + j) % 2

/-- The masked odd bit used at place `2^{-j-1}`: `w_{2j+1} xor (j mod 2)`. -/
def oddMasked (w j : ℕ) : ℕ := maskedBit 1 w j

/-- The masked even bit used at place `2^{-j-1}`: `w_{2j} xor (j mod 2)`. -/
def evenMasked (w j : ℕ) : ℕ := maskedBit 0 w j

/-- The odd fraction `O(w)` of a word of level `a`, with its terminal `1`. -/
noncomputable def oddFrac (a w : ℕ) : ℝ :=
  (2 * (fracNum (oddMasked w) a : ℝ) + 1) / 2 ^ (a + 1)

/-- The even fraction `E(w)` of a word of level `a`, with its terminal `1`. -/
noncomputable def evenFrac (a w : ℕ) : ℝ :=
  (2 * (fracNum (evenMasked w) a : ℝ) + 1) / 2 ^ (a + 1)

/-- Words of level `n`: `4^n ≤ w < (3/2) 4^n`. -/
def IsLevel (n w : ℕ) : Prop := 4 ^ n ≤ w ∧ 2 * w < 3 * 4 ^ n

lemma fracNum_lt (d : ℕ → ℕ) (hd : ∀ j, d j < 2) (a : ℕ) : fracNum d a < 2 ^ a := by
  induction a with
  | zero => simp [fracNum]
  | succ a ih => simp only [fracNum, pow_succ]; have := hd a; omega

lemma fracNum_add (d : ℕ → ℕ) (b t : ℕ) :
    fracNum d (b + t) = 2 ^ t * fracNum d b + fracNum (fun j => d (b + j)) t := by
  induction t with
  | zero => simp [fracNum]
  | succ t ih =>
    rw [← add_assoc, fracNum, ih, fracNum, pow_succ]
    ring

lemma fracNum_three (d : ℕ → ℕ) : fracNum d 3 = 4 * d 0 + 2 * d 1 + d 2 := by
  simp [fracNum]; ring

lemma fracNum_inj (d d' : ℕ → ℕ) (hd : ∀ j, d j < 2) (hd' : ∀ j, d' j < 2) (b : ℕ)
    (h : fracNum d b = fracNum d' b) : ∀ j < b, d j = d' j := by
  induction b with
  | zero => intro j hj; omega
  | succ b ih =>
    simp only [fracNum] at h
    have h1 := hd b; have h2 := hd' b
    have hb : d b = d' b := by omega
    have hrest : fracNum d b = fracNum d' b := by omega
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact ih hrest j hj
    · rw [hj]; exact hb

/-- The arithmetic core: two numerators of length `b + t` closer than `2^t / 8` either have the
same first `b` digits, or `t ≥ 3` and the next three digits are `111` in one and `000` in the
other. -/
lemma close_cases (d d' : ℕ → ℕ) (hd : ∀ j, d j < 2) (hd' : ∀ j, d' j < 2) (b t : ℕ)
    (hlt : fracNum d b < fracNum d' b)
    (hclose : 8 * ((fracNum d' (b + t) : ℤ) - fracNum d (b + t)) < 2 ^ t) :
    3 ≤ t ∧ d b = 1 ∧ d (b + 1) = 1 ∧ d (b + 2) = 1 ∧
      d' b = 0 ∧ d' (b + 1) = 0 ∧ d' (b + 2) = 0 := by
  rw [fracNum_add, fracNum_add] at hclose
  set l := fracNum (fun j => d (b + j)) t with hl
  set l' := fracNum (fun j => d' (b + j)) t with hl'
  have hlb : l < 2 ^ t := fracNum_lt _ (fun j => hd _) t
  have hP : (0 : ℤ) < 2 ^ t := by positivity
  have h1 : (1 : ℤ) ≤ (fracNum d' b : ℤ) - fracNum d b := by
    have : fracNum d b + 1 ≤ fracNum d' b := hlt
    push_cast [← Nat.cast_le (α := ℤ)] at this ⊢; linarith
  have hmain : 8 * ((2 : ℤ) ^ t - l + l') < 2 ^ t := by
    push_cast at hclose
    have : (2 : ℤ) ^ t * 1 ≤ 2 ^ t * ((fracNum d' b : ℤ) - fracNum d b) :=
      mul_le_mul_of_nonneg_left h1 hP.le
    nlinarith
  have hl0 : (0 : ℤ) ≤ l' := Nat.cast_nonneg _
  have hlbZ : (l : ℤ) < 2 ^ t := by exact_mod_cast hlb
  by_cases ht : t < 3
  · exfalso
    have : (2 : ℤ) ^ t ≤ 4 := by
      interval_cases t <;> norm_num
    linarith
  push Not at ht
  obtain ⟨s, rfl⟩ : ∃ s, t = 3 + s := ⟨t - 3, by omega⟩
  refine ⟨by omega, ?_⟩
  have hsplit := fracNum_add (fun j => d (b + j)) 3 s
  have hsplit' := fracNum_add (fun j => d' (b + j)) 3 s
  rw [fracNum_three] at hsplit hsplit'
  simp only [add_zero] at hsplit hsplit'
  have hr : fracNum (fun j => d (b + (3 + j))) s < 2 ^ s := fracNum_lt _ (fun j => hd _) s
  rw [← hl] at hsplit; rw [← hl'] at hsplit'
  have e0 := hd b; have e1 := hd (b + 1); have e2 := hd (b + 2)
  have f0 := hd' b; have f1 := hd' (b + 1); have f2 := hd' (b + 2)
  set T := 4 * d b + 2 * d (b + 1) + d (b + 2) with hT
  set T' := 4 * d' b + 2 * d' (b + 1) + d' (b + 2) with hT'
  have hpow : (2 : ℤ) ^ (3 + s) = 8 * 2 ^ s := by rw [pow_add]; norm_num
  have hQ : (0 : ℤ) < 2 ^ s := by positivity
  set r := fracNum (fun j => d (b + (3 + j))) s
  set r' := fracNum (fun j => d' (b + (3 + j))) s
  have hlZ : (l : ℤ) = 2 ^ s * T + r := by rw [hsplit]; push_cast; ring
  have hlZ' : (l' : ℤ) = 2 ^ s * T' + r' := by rw [hsplit']; push_cast; ring
  have hrZ : (r : ℤ) < 2 ^ s := by exact_mod_cast hr
  have hr0 : (0 : ℤ) ≤ r' := Nat.cast_nonneg _
  rw [hpow, hlZ, hlZ'] at hmain
  have hQ2 : (2 : ℤ) ^ s * (8 - T + T') < 2 ^ s * 2 := by linarith
  have hTT : (8 : ℤ) - T + T' < 2 := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hQ.le
    linarith
  have hT7 : T ≤ 7 := by omega
  have : (T : ℤ) ≤ 7 := by exact_mod_cast hT7
  have h0 : (0 : ℤ) ≤ T' := Nat.cast_nonneg _
  have hTv : T = 7 ∧ T' = 0 := by omega
  omega

/-- Carry: if, for `c ≤ 1`, bits `c, c+2, c+4` all change from `n` to `n + 1`, then bits `c`
and `c + 2` of `n` agree. -/
lemma carry_bits (c n : ℕ) (hc : c ≤ 1) (h1 : bitAt n c ≠ bitAt (n + 1) c)
    (h3 : bitAt n (c + 2) ≠ bitAt (n + 1) (c + 2))
    (h5 : bitAt n (c + 4) ≠ bitAt (n + 1) (c + 4)) : bitAt n c = bitAt n (c + 2) := by
  have key : ∀ i ≤ 5, ∀ m : ℕ, bitAt m i = bitAt (m % 64) i := by
    intro i hi m
    unfold bitAt
    have h64 : 2 ^ i * 2 ^ (6 - i) = 64 := by
      rw [← pow_add, show i + (6 - i) = 6 by omega]; norm_num
    rw [← h64, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
    exact dvd_pow_self 2 (by omega)
  have hn1 : (n + 1) % 64 = (n % 64 + 1) % 64 := by omega
  rw [key c (by omega) n, key c (by omega) (n + 1), hn1] at h1
  rw [key (c + 2) (by omega) n, key (c + 2) (by omega) (n + 1), hn1] at h3
  rw [key (c + 4) (by omega) n, key (c + 4) (by omega) (n + 1), hn1] at h5
  rw [key c (by omega) n, key (c + 2) (by omega) n]
  have hm : n % 64 < 64 := Nat.mod_lt _ (by norm_num)
  generalize n % 64 = m at *
  interval_cases c <;> interval_cases m <;> simp_all [bitAt]

lemma bitAt_lt (n i : ℕ) : bitAt n i < 2 := Nat.mod_lt _ (by norm_num)

lemma maskedBit_lt (c w j : ℕ) : maskedBit c w j < 2 := Nat.mod_lt _ (by norm_num)

lemma bitAt_div (w b k : ℕ) : bitAt w (2 * b + k) = bitAt (w / 4 ^ b) k := by
  unfold bitAt
  rw [Nat.div_div_eq_div_mul, pow_add, pow_mul]
  norm_num

/-- Low digits: if the odd bits of `w, w'` and the even bits of `v, v'` below position `2b`
agree, and `w + v = w' + v'`, then `w, w'` and `v, v'` agree modulo `4^b`. -/
lemma low_digits (w w' v v' b : ℕ) (hs : w + v = w' + v')
    (hw : ∀ j < b, bitAt w (2 * j + 1) = bitAt w' (2 * j + 1))
    (hv : ∀ j < b, bitAt v (2 * j) = bitAt v' (2 * j)) :
    w % 4 ^ b = w' % 4 ^ b ∧ v % 4 ^ b = v' % 4 ^ b := by
  induction b with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    obtain ⟨ihw, ihv⟩ := ih (fun j hj => hw j (by omega)) (fun j hj => hv j (by omega))
    have hk4 : (0 : ℕ) < 4 ^ k := by positivity
    have split : ∀ x : ℕ, x % 4 ^ (k + 1) = x % 4 ^ k + 4 ^ k * (x / 4 ^ k % 4) := by
      intro x
      rw [pow_succ, Nat.mod_mul]
    set x := w / 4 ^ k % 4; set x' := w' / 4 ^ k % 4
    set y := v / 4 ^ k % 4; set y' := v' / 4 ^ k % 4
    have hx : x < 4 := Nat.mod_lt _ (by norm_num)
    have hx' : x' < 4 := Nat.mod_lt _ (by norm_num)
    have hy : y < 4 := Nat.mod_lt _ (by norm_num)
    have hy' : y' < 4 := Nat.mod_lt _ (by norm_num)
    -- bits of the new digit
    have hbx : x / 2 = x' / 2 := by
      have := hw k (by omega)
      rw [show 2 * k + 1 = 2 * k + 1 from rfl, bitAt_div, bitAt_div] at this
      unfold bitAt at this
      simp only [pow_one] at this
      have e1 : w / 4 ^ k / 2 % 2 = x / 2 := by
        simp only [x]; omega
      have e2 : w' / 4 ^ k / 2 % 2 = x' / 2 := by
        simp only [x']; omega
      omega
    have hby : y % 2 = y' % 2 := by
      have := hv k (by omega)
      rw [show 2 * k = 2 * k + 0 from rfl, bitAt_div, bitAt_div] at this
      unfold bitAt at this
      simp only [pow_zero, Nat.div_one] at this
      have e1 : v / 4 ^ k % 2 = y % 2 := by simp only [y]; omega
      have e2 : v' / 4 ^ k % 2 = y' % 2 := by simp only [y']; omega
      omega
    -- the sum of the new digits agrees modulo 4
    have hsum : (x + y) % 4 = (x' + y') % 4 := by
      have e1 := Nat.div_add_mod w (4 ^ k)
      have e2 := Nat.div_add_mod w' (4 ^ k)
      have e3 := Nat.div_add_mod v (4 ^ k)
      have e4 := Nat.div_add_mod v' (4 ^ k)
      have hW : 4 ^ k * (w / 4 ^ k + v / 4 ^ k) = 4 ^ k * (w' / 4 ^ k + v' / 4 ^ k) := by
        rw [ihw] at e1; rw [ihv] at e3
        linarith
      have hW' := Nat.eq_of_mul_eq_mul_left hk4 hW
      simp only [x, x', y, y']
      rw [← Nat.add_mod, ← Nat.add_mod, hW']
    have hxy : x = x' ∧ y = y' := by omega
    constructor
    · rw [split w, split w', ihw]; simp only [x, x'] at hxy; rw [hxy.1]
    · rw [split v, split v', ihv]; simp only [y, y'] at hxy; rw [hxy.2]

/-- **The prefix-separation step** of planes.md. Let `c ≤ 1`, and let `u, u'` differ by less
than `4^b`. If the masked fractions of length `b + t` built from the bits `2j + c` are closer
than `2^t / 8` in numerator units (that is, closer than `2^{-b-3}`), then their first `b` digits
agree. -/
theorem high_digits_eq (c : ℕ) (hc : c ≤ 1) (u u' b t : ℕ)
    (hclose : 8 * |(fracNum (maskedBit c u) (b + t) : ℤ) - fracNum (maskedBit c u') (b + t)| <
      2 ^ t)
    (hdiff : |(u : ℤ) - u'| < 4 ^ b) :
    fracNum (maskedBit c u) b = fracNum (maskedBit c u') b := by
  by_contra hne
  have both : ∀ (x x' : ℕ), (x = u ∧ x' = u') ∨ (x = u' ∧ x' = u) →
      fracNum (maskedBit c x) b < fracNum (maskedBit c x') b → False := by
    intro x x' hxx hlt
    have hcl : 8 * ((fracNum (maskedBit c x') (b + t) : ℤ) - fracNum (maskedBit c x) (b + t)) <
        2 ^ t := by
      rcases hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [abs_sub_comm] at hclose
        exact lt_of_le_of_lt (by have := le_abs_self ((fracNum (maskedBit c x') (b + t) : ℤ) -
          fracNum (maskedBit c x) (b + t)); linarith) hclose
      · exact lt_of_le_of_lt (by have := le_abs_self ((fracNum (maskedBit c x') (b + t) : ℤ) -
          fracNum (maskedBit c x) (b + t)); linarith) hclose
    obtain ⟨-, d0, d1, d2, e0, e1, e2⟩ := close_cases _ _ (maskedBit_lt c x)
      (maskedBit_lt c x') b t hlt hcl
    have hxx' : |(x : ℤ) - x'| < 4 ^ b := by
      rcases hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdiff
      · rwa [abs_sub_comm]
    unfold maskedBit at d0 d1 d2 e0 e1 e2
    rw [show 2 * b + c = 2 * b + c from rfl, bitAt_div] at d0 e0
    rw [show 2 * (b + 1) + c = 2 * b + (c + 2) by ring, bitAt_div] at d1 e1
    rw [show 2 * (b + 2) + c = 2 * b + (c + 4) by ring, bitAt_div] at d2 e2
    set H := x / 4 ^ b; set H' := x' / 4 ^ b
    have hb1 := bitAt_lt H c; have hb3 := bitAt_lt H (c + 2); have hb5 := bitAt_lt H (c + 4)
    have hc1 := bitAt_lt H' c; have hc3 := bitAt_lt H' (c + 2)
    have hc5 := bitAt_lt H' (c + 4)
    have hpar : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have f1 : bitAt H c ≠ bitAt H' c := by omega
    have f3 : bitAt H (c + 2) ≠ bitAt H' (c + 2) := by omega
    have f5 : bitAt H (c + 4) ≠ bitAt H' (c + 4) := by omega
    have g : bitAt H c ≠ bitAt H (c + 2) := by omega
    have g' : bitAt H' c ≠ bitAt H' (c + 2) := by omega
    have hHH : H = H' + 1 ∨ H' = H + 1 := by
      have h4 : (0 : ℕ) < 4 ^ b := by positivity
      have hne : H ≠ H' := by intro h; exact f1 (by rw [h])
      have e := Nat.div_add_mod x (4 ^ b)
      have e' := Nat.div_add_mod x' (4 ^ b)
      have eZ : (x : ℤ) = 4 ^ b * H + (x % 4 ^ b : ℕ) := by exact_mod_cast e.symm
      have eZ' : (x' : ℤ) = 4 ^ b * H' + (x' % 4 ^ b : ℕ) := by exact_mod_cast e'.symm
      have m1Z : ((x % 4 ^ b : ℕ) : ℤ) < 4 ^ b := by exact_mod_cast Nat.mod_lt x h4
      have m2Z : ((x' % 4 ^ b : ℕ) : ℤ) < 4 ^ b := by exact_mod_cast Nat.mod_lt x' h4
      have m1Z' : (0 : ℤ) ≤ ((x % 4 ^ b : ℕ) : ℤ) := Nat.cast_nonneg _
      have m2Z' : (0 : ℤ) ≤ ((x' % 4 ^ b : ℕ) : ℤ) := Nat.cast_nonneg _
      have hab := abs_lt.1 hxx'
      have hH : (H : ℤ) ≤ H' + 1 := by
        by_contra hcon; push Not at hcon
        have : (H' : ℤ) + 2 ≤ H := by omega
        have : (4 : ℤ) ^ b * (H' + 2) ≤ 4 ^ b * H :=
          mul_le_mul_of_nonneg_left this (by positivity)
        linarith
      have hH' : (H' : ℤ) ≤ H + 1 := by
        by_contra hcon; push Not at hcon
        have : (H : ℤ) + 2 ≤ H' := by omega
        have : (4 : ℤ) ^ b * (H + 2) ≤ 4 ^ b * H' :=
          mul_le_mul_of_nonneg_left this (by positivity)
        linarith
      omega
    rcases hHH with h | h
    · exact g' (carry_bits c H' hc (by rw [← h]; exact f1.symm) (by rw [← h]; exact f3.symm)
        (by rw [← h]; exact f5.symm))
    · exact g (carry_bits c H hc (by rw [← h]; exact f1) (by rw [← h]; exact f3)
        (by rw [← h]; exact f5))
  rcases lt_or_gt_of_ne hne with h | h
  · exact both u u' (Or.inl ⟨rfl, rfl⟩) h
  · exact both u' u (Or.inr ⟨rfl, rfl⟩) h

/-- Fractions of two words of the same level `a`, closer than `2^{-b-3}`, give a numerator
inequality of the form used in `high_digits_eq`. -/
lemma frac_close (c a b w w' : ℕ) (hab : b ≤ a)
    (h : |(2 * (fracNum (maskedBit c w) a : ℝ) + 1) / 2 ^ (a + 1) -
      (2 * (fracNum (maskedBit c w') a : ℝ) + 1) / 2 ^ (a + 1)| < (1 / 2) ^ (b + 3)) :
    8 * |(fracNum (maskedBit c w) (b + (a - b)) : ℤ) - fracNum (maskedBit c w') (b + (a - b))| <
      2 ^ (a - b) := by
  rw [show b + (a - b) = a by omega]
  set M := fracNum (maskedBit c w) a
  set M' := fracNum (maskedBit c w') a
  have hdiff : (2 * (M : ℝ) + 1) / 2 ^ (a + 1) - (2 * (M' : ℝ) + 1) / 2 ^ (a + 1) =
      ((M : ℝ) - M') / 2 ^ a := by
    rw [pow_succ]; field_simp; ring
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ a),
    div_lt_iff₀ (by positivity)] at h
  have hpow : (1 / 2 : ℝ) ^ (b + 3) * 2 ^ a = 2 ^ (a - b) / 8 := by
    rw [one_div, inv_pow, ← div_eq_inv_mul, pow_add]
    have : (2 : ℝ) ^ a = 2 ^ (a - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp; norm_num
  rw [hpow] at h
  have : 8 * |(M : ℝ) - M'| < 2 ^ (a - b) := by linarith
  exact_mod_cast this

/-- A word of level `b` is `4^b` plus its residue modulo `4^b`. -/
lemma level_eq (b x : ℕ) (hx : IsLevel b x) : x = 4 ^ b + x % 4 ^ b := by
  unfold IsLevel at hx
  have hq : x / 4 ^ b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have := Nat.div_add_mod x (4 ^ b)
  rw [hq] at this; omega

lemma level_diff {b v v' : ℕ} (hv : IsLevel b v) (hv' : IsLevel b v') :
    |(v : ℤ) - v'| < 4 ^ b := by
  have c1 : (4 : ℤ) ^ b ≤ v := by exact_mod_cast hv.1
  have c2 : 2 * (v : ℤ) < 3 * 4 ^ b := by exact_mod_cast hv.2
  have c3 : (4 : ℤ) ^ b ≤ v' := by exact_mod_cast hv'.1
  have c4 : 2 * (v' : ℤ) < 3 * 4 ^ b := by exact_mod_cast hv'.2
  rw [abs_lt]; constructor <;> linarith

/-- **Separation of two words, larger word first** (planes.md, case `a ≥ b`). The words
`v, v'` have level `b ≤ a`, `w + v = w' + v'`, the even fractions of `v, v'` of length `b` agree
(`E(v)` is read exactly), and the odd fractions of length `a` of `w, w'` are closer than
`2^{-b-3}`. Then `w = w'` and `v = v'`. (The level of `w, w'` enters only through the length
`a` of their fractions; no bound on `w, w'` is needed.) -/
theorem decode_words {a b w w' v v' : ℕ} (hab : b ≤ a)
    (hv : IsLevel b v) (hv' : IsLevel b v')
    (hs : w + v = w' + v')
    (hE : evenFrac b v = evenFrac b v')
    (hO : |oddFrac a w - oddFrac a w'| < (1 / 2) ^ (b + 3)) :
    w = w' ∧ v = v' := by
  have hww : |(w : ℤ) - w'| < 4 ^ b := by
    have hsZ : (w : ℤ) - w' = v' - v := by have : (w : ℤ) + v = w' + v' := by exact_mod_cast hs
                                           linarith
    rw [hsZ, abs_sub_comm]; exact level_diff hv hv'
  have hhi := high_digits_eq 1 le_rfl w w' b (a - b) (frac_close 1 a b w w' hab hO) hww
  have hwbits : ∀ j < b, bitAt w (2 * j + 1) = bitAt w' (2 * j + 1) := by
    intro j hj
    have := fracNum_inj _ _ (maskedBit_lt 1 w) (maskedBit_lt 1 w') b hhi j hj
    unfold maskedBit at this
    have := bitAt_lt w (2 * j + 1); have := bitAt_lt w' (2 * j + 1)
    omega
  have hEn : fracNum (evenMasked v) b = fracNum (evenMasked v') b := by
    unfold evenFrac at hE
    have := (div_left_inj' (by positivity : (2 : ℝ) ^ (b + 1) ≠ 0)).1 hE
    exact_mod_cast (by linarith : (fracNum (evenMasked v) b : ℝ) = fracNum (evenMasked v') b)
  have hvbits : ∀ j < b, bitAt v (2 * j) = bitAt v' (2 * j) := by
    intro j hj
    have := fracNum_inj _ _ (maskedBit_lt 0 v) (maskedBit_lt 0 v') b hEn j hj
    unfold evenMasked maskedBit at this
    simp only [Nat.add_zero] at this
    have := bitAt_lt v (2 * j); have := bitAt_lt v' (2 * j)
    omega
  obtain ⟨-, hvlow⟩ := low_digits w w' v v' b hs hwbits hvbits
  have hvv : v = v' := by rw [level_eq b v hv, level_eq b v' hv', hvlow]
  subst hvv
  exact ⟨by omega, rfl⟩

/-- **Separation of two words, smaller word first** (planes.md, case `b > a`). The words
`w, w'` have level `a < b`, `w + v = w' + v'`, the odd fractions of length `a` of `w, w'` agree
(`O(w)` is read exactly), and the even fractions of length `b` of `v, v'` are closer than
`2^{-a-3}`. Then `w = w'` and `v = v'`. (No bound on `v, v'` is needed.) -/
theorem decode_words_of_lt {a b w w' v v' : ℕ} (hab : a < b)
    (hw : IsLevel a w) (hw' : IsLevel a w')
    (hs : w + v = w' + v')
    (hO : oddFrac a w = oddFrac a w')
    (hE : |evenFrac b v - evenFrac b v'| < (1 / 2) ^ (a + 3)) :
    w = w' ∧ v = v' := by
  have hvv : |(v : ℤ) - v'| < 4 ^ a := by
    have hsZ : (v : ℤ) - v' = w' - w := by have : (w : ℤ) + v = w' + v' := by exact_mod_cast hs
                                           linarith
    rw [hsZ, abs_sub_comm]; exact level_diff hw hw'
  have hhi := high_digits_eq 0 (by norm_num) v v' a (b - a)
    (frac_close 0 b a v v' hab.le hE) hvv
  have hvbits : ∀ j < a, bitAt v (2 * j) = bitAt v' (2 * j) := by
    intro j hj
    have := fracNum_inj _ _ (maskedBit_lt 0 v) (maskedBit_lt 0 v') a hhi j hj
    unfold maskedBit at this
    simp only [Nat.add_zero] at this
    have := bitAt_lt v (2 * j); have := bitAt_lt v' (2 * j)
    omega
  have hOn : fracNum (oddMasked w) a = fracNum (oddMasked w') a := by
    unfold oddFrac at hO
    have := (div_left_inj' (by positivity : (2 : ℝ) ^ (a + 1) ≠ 0)).1 hO
    exact_mod_cast (by linarith : (fracNum (oddMasked w) a : ℝ) = fracNum (oddMasked w') a)
  have hwbits : ∀ j < a, bitAt w (2 * j + 1) = bitAt w' (2 * j + 1) := by
    intro j hj
    have := fracNum_inj _ _ (maskedBit_lt 1 w) (maskedBit_lt 1 w') a hOn j hj
    unfold oddMasked maskedBit at this
    have := bitAt_lt w (2 * j + 1); have := bitAt_lt w' (2 * j + 1)
    omega
  obtain ⟨hwlow, -⟩ := low_digits w w' v v' a hs hwbits hvbits
  have hww : w = w' := by rw [level_eq a w hw, level_eq a w' hw', hwlow]
  subst hww
  exact ⟨rfl, by omega⟩

/-- **Reading the levels from the word sum** (planes.md): for words of levels `a, b`, the sum
lies in `[4^k, 4^{k+1})` with `k = max a b`, and the levels are equal exactly when the sum is at
least `2·4^k`. -/
theorem level_of_sum {a b w v : ℕ} (hw : IsLevel a w) (hv : IsLevel b v) :
    4 ^ max a b ≤ w + v ∧ w + v < 4 ^ (max a b + 1) ∧ (a = b ↔ 2 * 4 ^ max a b ≤ w + v) := by
  unfold IsLevel at hw hv
  have key : ∀ {a b w v : ℕ}, b ≤ a → 4 ^ a ≤ w ∧ 2 * w < 3 * 4 ^ a →
      4 ^ b ≤ v ∧ 2 * v < 3 * 4 ^ b →
      4 ^ a ≤ w + v ∧ w + v < 4 ^ (a + 1) ∧ (a = b ↔ 2 * 4 ^ a ≤ w + v) := by
    intro a b w v hba hw hv
    have hp : 4 ^ b ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) hba
    have h4 : 4 ^ (a + 1) = 4 * 4 ^ a := by ring
    refine ⟨by omega, by omega, ⟨fun h => by subst h; omega, fun h => ?_⟩⟩
    by_contra hne
    have hlt : b + 1 ≤ a := by omega
    have : 4 ^ (b + 1) ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at this
    omega
  rcases le_total b a with h | h
  · rw [max_eq_left h]; exact key h hw hv
  · rw [max_eq_right h, add_comm w v]
    obtain ⟨h1, h2, h3⟩ := key h hv hw
    exact ⟨h1, h2, by rw [eq_comm]; exact h3⟩

/-- The terminal bit determines the length: a fraction `(2M+1)/2^{b+1}` determines `b`. In
particular an exactly read even (or odd) fraction gives the level of its word. -/
theorem frac_length_eq {M M' b b' : ℕ}
    (h : (2 * (M : ℝ) + 1) / 2 ^ (b + 1) = (2 * (M' : ℝ) + 1) / 2 ^ (b' + 1)) : b = b' := by
  have key : ∀ {M M' b b' : ℕ}, b < b' →
      (2 * (M : ℝ) + 1) / 2 ^ (b + 1) = (2 * (M' : ℝ) + 1) / 2 ^ (b' + 1) → False := by
    intro M M' b b' hlt h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have e : (2 : ℝ) ^ (b' + 1) = 2 ^ (b + 1) * 2 ^ (b' - b) := by
      rw [← pow_add]; congr 1; omega
    rw [e, ← mul_assoc] at h
    have h' : (2 * (M : ℝ) + 1) * 2 ^ (b' - b) = 2 * M' + 1 :=
      mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (b + 1) ≠ 0) (by linarith)
    have hN : (2 * M + 1) * 2 ^ (b' - b) = 2 * M' + 1 := by exact_mod_cast h'
    obtain ⟨k, hk⟩ : ∃ k, b' - b = k + 1 := ⟨b' - b - 1, by omega⟩
    rw [hk, pow_succ] at hN
    have : 2 * ((2 * M + 1) * 2 ^ k) = 2 * M' + 1 := by rw [← hN]; ring
    omega
  rcases lt_trichotomy b b' with hlt | heq | hgt
  · exact (key hlt h).elim
  · exact heq
  · exact (key hgt h.symm).elim

end CillerueloQuasiSidon
