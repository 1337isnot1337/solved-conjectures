import Conjectures.Erdos301Density.Sieve
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Smooth parts

`sm z m = ∏_{p ≤ z} p^{v_p(m)}` is the part of `m` supported on the primes at most `z`, taking
full prime-power exponents. The cofactor `m / sm z m` is `z`-rough (`Erdos301Density.rough`).
-/

namespace Erdos450DivisorWindows

open Erdos301Density

/-- All prime factors of `a` are at most `z`. -/
def IsSmooth (z a : ℕ) : Prop := ∀ q, q.Prime → q ∣ a → q ≤ z

/-- The `z`-smooth part of `m`. -/
noncomputable def sm (z m : ℕ) : ℕ := (m.factorization.filter (· ≤ z)).prod (· ^ ·)

theorem factorization_sm (z m : ℕ) :
    (sm z m).factorization = m.factorization.filter (· ≤ z) := by
  unfold sm
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

theorem sm_pos (z m : ℕ) : 0 < sm z m := by
  unfold sm Finsupp.prod
  apply Finset.prod_pos
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp.1).pos _

theorem sm_ne_zero (z m : ℕ) : sm z m ≠ 0 := (sm_pos z m).ne'

theorem factorization_sm_apply (z m q : ℕ) :
    (sm z m).factorization q = if q ≤ z then m.factorization q else 0 := by
  rw [factorization_sm, Finsupp.filter_apply]

theorem sm_dvd {z m : ℕ} (hm : m ≠ 0) : sm z m ∣ m := by
  rw [← Nat.factorization_le_iff_dvd (sm_ne_zero z m) hm]
  intro q
  rw [factorization_sm_apply]
  split_ifs <;> simp

theorem sm_mul {z a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : sm z (a * b) = sm z a * sm z b := by
  apply Nat.eq_of_factorization_eq (sm_ne_zero _ _) (mul_ne_zero (sm_ne_zero _ _) (sm_ne_zero _ _))
  intro q
  rw [Nat.factorization_mul (sm_ne_zero _ _) (sm_ne_zero _ _), Finsupp.add_apply,
    factorization_sm_apply, factorization_sm_apply, factorization_sm_apply,
    Nat.factorization_mul ha hb, Finsupp.add_apply]
  split_ifs <;> simp

theorem smooth_sm (z m : ℕ) : IsSmooth z (sm z m) := by
  intro q hq hqd
  have h := hq.factorization_pos_of_dvd (sm_ne_zero z m) hqd
  rw [factorization_sm_apply] at h
  by_contra hc
  rw [ite_eq_right hc] at h
  exact lt_irrefl 0 h

theorem rough_div_sm {z m : ℕ} (hm : m ≠ 0) : rough z (m / sm z m) := by
  intro q hq hqd
  by_contra hc
  have hne : m / sm z m ≠ 0 := by
    intro h0
    rw [Nat.div_eq_zero_iff_lt (sm_pos z m)] at h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (sm_dvd hm)) (not_le.2 h0)
  have h := hq.factorization_pos_of_dvd hne hqd
  rw [Nat.factorization_div (sm_dvd hm), Finsupp.tsub_apply, factorization_sm_apply,
    ite_eq_left (not_lt.1 hc), tsub_self] at h
  exact lt_irrefl 0 h

theorem sm_mul_div {z m : ℕ} (hm : m ≠ 0) : sm z m * (m / sm z m) = m :=
  Nat.mul_div_cancel' (sm_dvd hm)

theorem sm_prime_step {p : ℕ} (hp : p.Prime) (m : ℕ) :
    sm p m = sm (p - 1) m * p ^ m.factorization p := by
  have h2 := hp.two_le
  apply Nat.eq_of_factorization_eq (sm_ne_zero _ _)
    (mul_ne_zero (sm_ne_zero _ _) (pow_ne_zero _ hp.ne_zero))
  intro q
  rw [Nat.factorization_mul (sm_ne_zero _ _) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
    factorization_sm_apply, factorization_sm_apply, hp.factorization_pow,
    Finsupp.single_apply]
  by_cases hq : q = p
  · subst hq
    rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left rfl, zero_add]
  · rw [ite_eq_right (Ne.symm hq), add_zero]
    by_cases hqp : q ≤ p
    · rw [ite_eq_left hqp, ite_eq_left (by omega)]
    · rw [ite_eq_right hqp, ite_eq_right (by omega)]

theorem sm_not_prime {z : ℕ} (hz : ¬ z.Prime) (hz1 : 1 ≤ z) (m : ℕ) : sm z m = sm (z - 1) m := by
  apply Nat.eq_of_factorization_eq (sm_ne_zero _ _) (sm_ne_zero _ _)
  intro q
  rw [factorization_sm_apply, factorization_sm_apply]
  by_cases hq : q = z
  · subst hq
    rw [ite_eq_left le_rfl, ite_eq_right (by omega), Nat.factorization_eq_zero_of_not_prime m hz]
  · by_cases hqz : q ≤ z
    · rw [ite_eq_left hqz, ite_eq_left (by omega)]
    · rw [ite_eq_right hqz, ite_eq_right (by omega)]

theorem sm_one (m : ℕ) : sm 1 m = 1 := by
  apply Nat.eq_of_factorization_eq (sm_ne_zero _ _) one_ne_zero
  intro q
  rw [factorization_sm_apply, Nat.factorization_one, Finsupp.zero_apply]
  split_ifs with h
  · exact Nat.factorization_eq_zero_of_not_prime m (fun hq => by have := hq.two_le; omega)
  · rfl

theorem sm_zero_left (m : ℕ) : sm 0 m = 1 := by
  have := sm_not_prime Nat.not_prime_one le_rfl m
  rw [sm_one] at this
  simpa using this.symm

theorem IsSmooth.of_dvd {z a d : ℕ} (hs : IsSmooth z a) (hd : d ∣ a) : IsSmooth z d :=
  fun q hq hqd => hs q hq (hqd.trans hd)

theorem IsSmooth.mono {z z' a : ℕ} (hs : IsSmooth z a) (h : z ≤ z') : IsSmooth z' a :=
  fun q hq hqa => (hs q hq hqa).trans h

end Erdos450DivisorWindows
