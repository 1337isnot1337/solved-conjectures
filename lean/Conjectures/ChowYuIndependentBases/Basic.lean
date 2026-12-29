import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational

/-!
# Chow–Yu in independent bases: arithmetic of the two bases

This file covers the elementary arithmetic used in `PROOF.md` and `DIGITS.md`:

* `MulIndep p q`: no positive powers of `p` and `q` agree;
  `mulIndep_iff_irrational`: for `p, q ≥ 2` this is `log p / log q ∉ ℚ`;
  `mulIndep_twelve_eighteen`: the example `p = 12`, `q = 18` of `PROOF.md`.
* `pow_dvd_iff_forall_prime` and `pow_dvd_iff_forall_prime_div`: formula (4) of `DIGITS.md`
  for the exact power of `q` dividing a positive integer `N`, as a minimum over the prime
  divisors `r` of `q` of `⌊v_r(N) / v_r(q)⌋`.
* `padicValNat_pow_sub_pow_le`: the "elementary estimate" of `DIGITS.md` §3:
  for positive integers `y < x` prime to a prime `r` there is `C` with
  `v_r(x^j - y^j) ≤ C + v_r(j)` for all `j ≥ 1`.
* `shifted_prefix_identity`: the identity `b p^h - |a| = (b-1) p^h + (p^{h-w} - 1) p^w +
  (p^w - |a|)` used in `DIGITS.md` §2.
-/

namespace ChowYuIndependentBases

/-- Two positive integers are *multiplicatively independent* if no positive powers agree. -/
def MulIndep (p q : ℕ) : Prop := ∀ m n : ℕ, 0 < m → 0 < n → p ^ m ≠ q ^ n

/-- For `p, q ≥ 2`, multiplicative independence is the irrationality of `log p / log q`,
the hypothesis written `log p / log q ∉ ℚ` in `PROOF.md`. -/
theorem mulIndep_iff_irrational {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    MulIndep p q ↔ Irrational (Real.log p / Real.log q) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hlp : 0 < Real.log p := Real.log_pos hp1
  have hlq : 0 < Real.log q := Real.log_pos hq1
  have key : ∀ m n : ℕ, (p ^ m = q ^ n ↔ (m : ℝ) * Real.log p = n * Real.log q) := by
    intro m n
    rw [← Real.log_pow, ← Real.log_pow]
    constructor
    · intro h; rw [show ((p : ℝ) ^ m) = ((p ^ m : ℕ) : ℝ) by push_cast; rfl, h]; push_cast; rfl
    · intro h
      have h' := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) h
      exact_mod_cast h'
  rw [irrational_iff_ne_rational]
  constructor
  · intro hind a b _ hab
    have hpos : 0 < Real.log p / Real.log q := div_pos hlp hlq
    rw [hab] at hpos
    have hb : b ≠ 0 := by rintro rfl; simp at hpos
    have hab' : (a.natAbs : ℝ) / b.natAbs = Real.log p / Real.log q := by
      rw [hab]
      rcases lt_or_gt_of_ne hb with hb' | hb'
      · have ha : a < 0 := by
          by_contra h; push Not at h
          have : (a : ℝ) / b ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h) (by exact_mod_cast hb'.le)
          linarith
        rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs,
          abs_of_neg (by exact_mod_cast ha), abs_of_neg (by exact_mod_cast hb'), neg_div_neg_eq]
      · have ha : 0 < a := by
          by_contra h; push Not at h
          have : (a : ℝ) / b ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by exact_mod_cast hb'.le)
          linarith
        rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs,
          abs_of_pos (by exact_mod_cast ha), abs_of_pos (by exact_mod_cast hb')]
    have ha0 : a ≠ 0 := by rintro rfl; simp at hpos
    have hbn : (0 : ℝ) < b.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hb
    apply hind b.natAbs a.natAbs (Int.natAbs_pos.mpr hb) (Int.natAbs_pos.mpr ha0)
    rw [key]
    rw [div_eq_div_iff hbn.ne' hlq.ne'] at hab'
    linarith
  · intro hrat m n hm hn h
    rw [key] at h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    apply hrat n m (by exact_mod_cast hm.ne')
    push_cast
    rw [div_eq_div_iff hlq.ne' hm'.ne']
    linarith

/-- The example of `PROOF.md`: `12` and `18` are multiplicatively independent although they
have the same prime factors; the exponent vectors `(2,1)` and `(1,2)` are independent. -/
theorem mulIndep_twelve_eighteen : MulIndep 12 18 := by
  intro m n hm hn h
  have h2 := congrArg (fun N => N.factorization 2) h
  have h3 := congrArg (fun N => N.factorization 3) h
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h2 h3
  have e12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  have e18 : (18 : ℕ) = 2 * 3 ^ 2 := by norm_num
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have f12_2 : (12 : ℕ).factorization 2 = 2 := by
    rw [e12, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, p2.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    simp
  have f12_3 : (12 : ℕ).factorization 3 = 1 := by
    rw [e12, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, p3.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    simp
  have f18_2 : (18 : ℕ).factorization 2 = 1 := by
    rw [e18, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, p2.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    simp
  have f18_3 : (18 : ℕ).factorization 3 = 2 := by
    rw [e18, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, p3.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    simp
  rw [f12_2, f18_2] at h2
  rw [f12_3, f18_3] at h3
  omega

/-- Formula (4) of `DIGITS.md`, divisibility form: for `N > 0` and `q ≥ 2`,
`q^j ∣ N` iff `j · v_r(q) ≤ v_r(N)` for every prime `r ∣ q`. -/
theorem pow_dvd_iff_forall_prime {q N : ℕ} (hq : 2 ≤ q) (hN : N ≠ 0) (j : ℕ) :
    q ^ j ∣ N ↔ ∀ r ∈ q.primeFactors, j * q.factorization r ≤ N.factorization r := by
  have hq0 : q ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hq0) hN, Nat.factorization_pow]
  constructor
  · intro h r _
    have := h r
    simpa using this
  · intro h r
    by_cases hr : r ∈ q.primeFactors
    · simpa using h r hr
    · have : q.factorization r = 0 := Finsupp.notMem_support_iff.mp hr
      simp [this]

/-- Formula (4) of `DIGITS.md`: `q^j ∣ N` iff `j ≤ ⌊v_r(N)/v_r(q)⌋` for every prime `r ∣ q`,
i.e. the exponent `w` of the largest power of `q` dividing `N` is the minimum over the
primes `r ∣ q` of `⌊v_r(N)/v_r(q)⌋`. -/
theorem pow_dvd_iff_forall_prime_div {q N : ℕ} (hq : 2 ≤ q) (hN : N ≠ 0) (j : ℕ) :
    q ^ j ∣ N ↔ ∀ r ∈ q.primeFactors, j ≤ N.factorization r / q.factorization r := by
  rw [pow_dvd_iff_forall_prime hq hN]
  refine forall₂_congr fun r hr => ?_
  have : 0 < q.factorization r :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
  rw [Nat.le_div_iff_mul_le this]

/-- The "elementary estimate" of `DIGITS.md` §3 (lifting the exponent):
for a prime `r` and integers `y < x` prime to `r` there is `C` with
`v_r(x^j - y^j) ≤ C + v_r(j)` for every `j ≥ 1`.  Applied to the numerator and denominator
of `P = p^{b₀}/q^{a₀}` after removing their common power of `r`, this is
`v_r(P^j - 1) ≤ C_{p,q} + v_r(j)`. -/
theorem padicValNat_pow_sub_pow_le {r x y : ℕ} (hr : r.Prime) (hyx : y < x)
    (hrx : ¬ r ∣ x) (hry : ¬ r ∣ y) :
    ∃ C : ℕ, ∀ j : ℕ, 0 < j → padicValNat r (x ^ j - y ^ j) ≤ C + padicValNat r j := by
  have : Fact r.Prime := ⟨hr⟩
  -- monotonicity of the valuation along divisibility
  have mono : ∀ {a b : ℕ}, a ∣ b → b ≠ 0 → padicValNat r a ≤ padicValNat r b := by
    intro a b hab hb
    exact padicValNat_dvd_iff_le hb |>.mp (dvd_trans pow_padicValNat_dvd hab)
  rcases hr.eq_two_or_odd' with rfl | hodd
  · -- `r = 2`: use the exponent `2 j`
    refine ⟨padicValNat 2 (x + y) + padicValNat 2 (x - y), fun j hj => ?_⟩
    have hx2 : ¬ 2 ∣ x := hrx
    have hxy : 2 ∣ x - y := by
      have hxo : x % 2 = 1 := by omega
      have hyo : y % 2 = 1 := by omega
      omega
    have h := padicValNat.pow_two_sub_pow hyx hxy hx2 (n := 2 * j) (by omega) (even_two_mul j)
    have hvj : padicValNat 2 (2 * j) = 1 + padicValNat 2 j := by
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self]
    have hdvd : x ^ j - y ^ j ∣ x ^ (2 * j) - y ^ (2 * j) := by
      rw [pow_mul', pow_mul' y]
      exact Nat.sub_dvd_pow_sub_pow _ _ 2
    have hne : x ^ (2 * j) - y ^ (2 * j) ≠ 0 :=
      Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left hyx (by omega))
    have := mono hdvd hne
    omega
  · -- odd `r`: use the exponent `φ(r) j`
    set k := Nat.totient r with hk
    have hk0 : 0 < k := Nat.totient_pos.mpr hr.pos
    have hxk : x ^ k ≡ 1 [MOD r] :=
      Nat.ModEq.pow_totient ((Nat.coprime_comm).mp ((hr.coprime_iff_not_dvd).mpr hrx))
    have hyk : y ^ k ≡ 1 [MOD r] :=
      Nat.ModEq.pow_totient ((Nat.coprime_comm).mp ((hr.coprime_iff_not_dvd).mpr hry))
    have hlt : y ^ k < x ^ k := Nat.pow_lt_pow_left hyx hk0.ne'
    have hdiv : r ∣ x ^ k - y ^ k :=
      (Nat.modEq_iff_dvd' hlt.le).mp (hyk.trans hxk.symm)
    have hrxk : ¬ r ∣ x ^ k := fun h => hrx (hr.dvd_of_dvd_pow h)
    refine ⟨padicValNat r (x ^ k - y ^ k), fun j hj => ?_⟩
    have h := padicValNat.pow_sub_pow hodd hlt hdiv hrxk (n := j) hj.ne'
    have hdvd : x ^ j - y ^ j ∣ (x ^ k) ^ j - (y ^ k) ^ j := by
      rw [← pow_mul, ← pow_mul, mul_comm k j, pow_mul, pow_mul y]
      exact Nat.sub_dvd_pow_sub_pow _ _ k
    have hne : (x ^ k) ^ j - (y ^ k) ^ j ≠ 0 :=
      Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left hlt hj.ne')
    have := mono hdvd hne
    omega

/-- The identity of `DIGITS.md` §2 used to read the base-`p` digits of `b p^h - |a|`
(here `A = |a|` and `w ≤ h`). -/
theorem shifted_prefix_identity (p b A : ℤ) {h w : ℕ} (hw : w ≤ h) :
    b * p ^ h - A = (b - 1) * p ^ h + (p ^ (h - w) - 1) * p ^ w + (p ^ w - A) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [Nat.add_sub_cancel_left, pow_add]
  ring

end ChowYuIndependentBases
