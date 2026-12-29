import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the four-digit pattern

With `A = X + 1` the product `(X ^ r + 1) (X ^ s + 1)` is `C * A ^ 2`, and the power `X ^ (2 r s v)`
is computed modulo that product. When `X = b ^ d` with `d` a large power of two, the odd part of
`X + 1` has few and large prime factors, so almost all residues are units.
-/

namespace QueffelecContinuedFractionNormal

open Finset

/-- The alternating geometric sum `(X ^ n + 1) / (X + 1)` for odd `n`. -/
def alt (X : ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, (-X) ^ i

theorem mul_alt (X : ℤ) {n : ℕ} (hn : Odd n) : (X + 1) * alt X n = X ^ n + 1 := by
  have h := mul_neg_geom_sum (-X) n
  rw [hn.neg_pow] at h
  rw [alt]
  linear_combination h

theorem alt_modEq (X m : ℤ) (hm : m ∣ X + 1) (n : ℕ) : alt X n ≡ n [ZMOD m] := by
  have h1 : -X ≡ 1 [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    convert hm using 1; ring
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    have h2 : alt X (n + 1) = alt X n + (-X) ^ n := by rw [alt, sum_range_succ, alt]
    rw [h2]
    push_cast
    simpa using ih.add (h1.pow n)

theorem coprime_alt {X : ℤ} {r s : ℕ} (hr : Odd r) (hs : Odd s)
    (hrs : Nat.Coprime r s) : IsCoprime (alt X r) (alt X s) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpr : (p : ℤ) ∣ alt X r := (Int.natCast_dvd_natCast.2 hdvd).trans (Int.gcd_dvd_left ..)
  have hps : (p : ℤ) ∣ alt X s := (Int.natCast_dvd_natCast.2 hdvd).trans (Int.gcd_dvd_right ..)
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ {n : ℕ}, Odd n → (p : ℤ) ∣ alt X n → (-(X : ZMod p)) ^ n = 1 := by
    intro n hn h
    have h1 : (p : ℤ) ∣ X ^ n + 1 := by rw [← mul_alt X hn]; exact h.mul_left _
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h1
    push_cast at h2
    rw [hn.neg_pow]
    linear_combination -h2
  have h1 : (-(X : ZMod p)) = 1 := by
    rw [← orderOf_eq_one_iff, ← Nat.dvd_one, ← hrs]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (key hr hpr))
      (orderOf_dvd_of_pow_eq_one (key hs hps))
  have h2 : (p : ℤ) ∣ X + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; linear_combination -h1
  have h3 : ∀ {n : ℕ}, (p : ℤ) ∣ alt X n → p ∣ n := fun {n} h =>
    Int.natCast_dvd_natCast.1 ((alt_modEq X p h2 n).dvd_iff.1 h)
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hrs (h3 hpr) (h3 hps))

/-- The power in display (8), in the divided form used for the partial quotients. -/
theorem pow_pattern {X g k H : ℤ} (hX : 0 < X) (hA : X + 1 = g * H) (hgk : g * k = 2) {r s : ℕ}
    (hr : Odd r) (hs : Odd s) (hrs : Nat.Coprime r s) (hcop : IsCoprime ((r * s : ℕ) : ℤ) (X + 1))
    (v : ℕ) : ∃ e : ℤ, X ^ (2 * (r * s) * v) - 1 = (alt X r * alt X s * g ^ 2 * H) * e ∧
      H ∣ e + k * v := by
  have hA0 : X + 1 ≠ 0 := by omega
  have hodd : Odd (r * s) := hr.mul hs
  have div : ∀ {m n : ℕ}, Odd m → Odd n → alt X m ∣ alt X (m * n) := by
    intro m n hm hn
    have h1 : (X + 1) * alt X m ∣ (X + 1) * alt X (m * n) := by
      rw [mul_alt X hm, mul_alt X (hm.mul hn), pow_mul]
      simpa using hn.add_dvd_pow_add_pow (X ^ m) 1
    exact (mul_dvd_mul_iff_left hA0).1 h1
  obtain ⟨G, hG⟩ := (coprime_alt hr hs hrs).mul_dvd (div hr hs) (mul_comm r s ▸ div hs hr)
  have hG1 : X + 1 ∣ G - 1 := by
    have h1 := (alt_modEq X (X + 1) dvd_rfl (r * s)).symm.dvd
    have h2 := (alt_modEq X (X + 1) dvd_rfl r).mul (alt_modEq X (X + 1) dvd_rfl s)
    have h3 := (h2.mul_right G).symm.dvd
    rw [← hG] at h3
    have h4 : X + 1 ∣ ((r * s : ℕ) : ℤ) * (G - 1) := by
      have := dvd_sub h1 h3
      convert this using 1; push_cast; ring
    exact hcop.symm.dvd_of_dvd_mul_left h4
  have hpow : X + 1 ∣ X ^ (r * s) - 1 + 2 := by
    have : X ^ (r * s) - 1 + 2 = (X + 1) * alt X (r * s) := by rw [mul_alt X hodd]; ring
    rw [this]; exact dvd_mul_right _ _
  obtain ⟨u1, hu1⟩ := hG1
  obtain ⟨u2, hu2⟩ := hpow
  set C := alt X r * alt X s with hC
  -- the second difference
  have hy : X ^ (2 * (r * s)) = 1 + (C * g ^ 2 * H) * (-k + H * (u2 * G - k * g * u1)) := by
    have h1 : X ^ (2 * (r * s)) - 1 = (X ^ (r * s) - 1) * ((X + 1) * alt X (r * s)) := by
      rw [mul_alt X hodd, two_mul, pow_add]; ring
    have h2 : X ^ (r * s) - 1 = (X + 1) * u2 - 2 := by linear_combination hu2
    have h3 : G = 1 + (X + 1) * u1 := by linear_combination hu1
    rw [hG, h2, hA] at h1
    have h4 : (g * H * u2 - 2) * G = g * (-k + H * (u2 * G - k * g * u1)) := by
      have : 2 * G = g * k * (1 + g * H * u1) := by rw [hgk, ← hA, ← h3]
      linear_combination -this
    linear_combination h1 + g * H * C * h4
  set t := -k + H * (u2 * G - k * g * u1) with ht
  obtain ⟨w, hw⟩ := sq_dvd_add_pow_sub_sub ((C * g ^ 2 * H) * t) 1 v
  refine ⟨v * t + C * g ^ 2 * H * t ^ 2 * w, ?_, ?_⟩
  · rw [pow_mul, hy]
    simp only [one_pow, one_mul] at hw
    linear_combination hw
  · refine ⟨v * (u2 * G - k * g * u1) + C * g ^ 2 * t ^ 2 * w, ?_⟩
    rw [ht]; ring

/-! ### Prime factors of the odd part -/

theorem prime_factor_large {b k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ∣ b ^ 2 ^ k + 1) : 2 * 2 ^ k + 1 ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ((b : ZMod p)) ^ 2 ^ k = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have hne : (-1 : ZMod p) ≠ 1 := by
    have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
    exact ZMod.neg_one_ne_one
  have h2 : orderOf (b : ZMod p) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (by rw [h1]; exact hne) (by rw [pow_succ, pow_mul, h1]; ring)
  have h0 : (b : ZMod p) ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at h1
    exact one_ne_zero (neg_eq_zero.1 h1.symm)
  have h3 : 2 ^ (k + 1) ∣ p - 1 := by rw [← h2]; exact ZMod.orderOf_dvd_card_sub_one h0
  have h4 := Nat.le_of_dvd (by have := hp.two_le; omega) h3
  rw [pow_succ] at h4
  have := hp.two_le
  omega

theorem card_not_coprime {b k H : ℕ} (hb : 2 ≤ b) (hk : b ^ 25 ≤ 2 ^ k) (hH : 0 < H)
    (hdvd : H ∣ b ^ 2 ^ k + 1) (hodd : Odd H) :
    (#{v ∈ Ico H (2 * H) | ¬ Nat.Coprime v H} : ℝ) ≤ H / 25 := by
  set d := 2 ^ k with hd
  have hd0 : 0 < d := by positivity
  have hlarge : ∀ p ∈ H.primeFactors, 2 * d ≤ p := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpH := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpH)
    have := prime_factor_large hp' h2 (hpH.trans hdvd)
    omega
  have ht : 25 * #H.primeFactors ≤ 2 * d := by
    by_contra hcon
    have h1 : (2 * d) ^ #H.primeFactors ≤ H := by
      calc (2 * d) ^ #H.primeFactors ≤ ∏ p ∈ H.primeFactors, p := by
            rw [← prod_const]; exact prod_le_prod hlarge
        _ ≤ H := Nat.le_of_dvd hH (Nat.prod_primeFactors_dvd H)
    have h2 : H ≤ b ^ (2 * d) := by
      refine (Nat.le_of_dvd (by positivity) hdvd).trans ?_
      have h3 : 2 ≤ b ^ d := hb.trans (Nat.le_self_pow hd0.ne' b)
      calc b ^ d + 1 ≤ b ^ d * b ^ d := by nlinarith
        _ = b ^ (2 * d) := by rw [← pow_add]; congr 1; ring
    have h3 : (2 * d) ^ (2 * d + 1) ≤ (b ^ (2 * d)) ^ 25 := by
      calc (2 * d) ^ (2 * d + 1) ≤ (2 * d) ^ (25 * #H.primeFactors) :=
            Nat.pow_le_pow_right (by omega) (by omega)
        _ = ((2 * d) ^ #H.primeFactors) ^ 25 := by rw [mul_comm 25, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (h1.trans h2) 25
    have h4 : (b ^ (2 * d)) ^ 25 ≤ (2 * d) ^ (2 * d) := by
      rw [← pow_mul, mul_comm (2 * d) 25, pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have h5 : (2 * d) ^ (2 * d) < (2 * d) ^ (2 * d + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hsub : {v ∈ Ico H (2 * H) | ¬ Nat.Coprime v H} ⊆
      H.primeFactors.biUnion fun p => (Ico (H / p) (2 * (H / p))).image (p * ·) := by
    intro v hv
    rw [mem_filter, mem_Ico] at hv
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hv.2
    have hpH := hpd.trans (Nat.gcd_dvd_right v H)
    obtain ⟨w, rfl⟩ := hpd.trans (Nat.gcd_dvd_left v H)
    have hpm := Nat.mem_primeFactors.2 ⟨hp, hpH, hH.ne'⟩
    obtain ⟨u, rfl⟩ := hpH
    refine mem_biUnion.2 ⟨p, hpm, mem_image.2 ⟨w, ?_, rfl⟩⟩
    rw [Nat.mul_div_cancel_left _ hp.pos, mem_Ico]
    refine ⟨Nat.le_of_mul_le_mul_left hv.1.1 hp.pos, ?_⟩
    refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
    calc p * w < 2 * (p * u) := hv.1.2
      _ = p * (2 * u) := by ring
  have hd' : (0 : ℝ) < 2 * d := by positivity
  have h1 : (#{v ∈ Ico H (2 * H) | ¬ Nat.Coprime v H} : ℝ) ≤
      ∑ p ∈ H.primeFactors, (H : ℝ) / (2 * d) := by
    refine le_trans (by exact_mod_cast (card_le_card hsub).trans card_biUnion_le :
      (#{v ∈ Ico H (2 * H) | ¬ Nat.Coprime v H} : ℝ) ≤
        ((∑ p ∈ H.primeFactors, #((Ico (H / p) (2 * (H / p))).image (p * ·)) : ℕ) : ℝ)) ?_
    push_cast
    refine sum_le_sum fun p hp => ?_
    have h2 : #((Ico (H / p) (2 * (H / p))).image (p * ·)) ≤ H / p :=
      card_image_le.trans (by rw [Nat.card_Ico]; omega)
    have h3 : ((H / p : ℕ) : ℝ) ≤ H / p := Nat.cast_div_le
    have h4 : ((2 * d : ℕ) : ℝ) ≤ p := by exact_mod_cast hlarge p hp
    push_cast at h4
    refine (by exact_mod_cast h2 : _ ≤ ((H / p : ℕ) : ℝ)).trans (h3.trans ?_)
    gcongr
  refine h1.trans ?_
  rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ hd' (by norm_num)]
  have h2 : (25 * #H.primeFactors : ℝ) ≤ 2 * d := by exact_mod_cast ht
  have h3 : (0 : ℝ) ≤ H := by positivity
  nlinarith

end QueffelecContinuedFractionNormal
