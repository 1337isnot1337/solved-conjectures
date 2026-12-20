import Conjectures.Erdos423Hofstadter.Arith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős 423: definitions and structural lemmas

`Represented A n` says that `n` is the sum of the elements of `A` lying in `[u, v]`, where
`u < v` are elements of `A`; that is, `n` is a sum of at least two consecutive elements of
`A` (listed in increasing order).  `holeCount A X` is the number of positive integers up to
`X` that are missing from `A`.
-/

open Finset
open scoped Classical

namespace Erdos423Hofstadter

/-- `n` is the sum of at least two consecutive elements of `A`: there are elements `u < v`
of `A` such that `n` is the sum of all elements of `A` in `[u, v]`. -/
def Represented (A : Set ℕ) (n : ℕ) : Prop :=
  ∃ u v, u < v ∧ u ∈ A ∧ v ∈ A ∧ n = ∑ x ∈ (Icc u v).filter (· ∈ A), x

/-- The number of positive integers `≤ X` that are not in `A`. -/
noncomputable def holeCount (A : Set ℕ) (X : ℕ) : ℕ := ((Icc 1 X).filter (· ∉ A)).card

/-- Short-interval prime hypothesis with exponent `a`: for all large real `x`, the interval
`(x, x + x / (log x)^a]` contains at least `c x / (log x)^(a+1)` primes.  This is a standard
consequence of the prime number theorem with de la Vallée Poussin's error term
`π(x) = li(x) + O(x exp(-c' √(log x)))`; it is not available in Mathlib and enters the
omission theorem as an explicit hypothesis. -/
def ShortIntervalPrimes (a : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    c * x / Real.log x ^ (a + 1) ≤
      (((Icc 1 ⌊x + x / Real.log x ^ a⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ))).card : ℝ)

/-! ## Gauss sums -/

lemma gauss_aux (u m : ℕ) : (∑ x ∈ Icc u (u + m), x) * 2 = (m + 1) * (2 * u + m) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

lemma gauss_int (u v : ℕ) (h : u ≤ v) :
    ((∑ x ∈ Icc u v, x : ℕ) : ℤ) * 8 + (2 * (u : ℤ) - 1) ^ 2 = (2 * (v : ℤ) + 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have := gauss_aux u m
  have h2 : ((∑ x ∈ Icc u (u + m), x : ℕ) : ℤ) * 2 = (m + 1) * (2 * u + m) := by
    exact_mod_cast this
  push_cast
  nlinarith [h2]

lemma gauss_nat (u v : ℕ) (h : u ≤ v) :
    (∑ x ∈ Icc u v, x) * 2 = (v + 1 - u) * (u + v) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [gauss_aux]
  have : u + m + 1 - u = m + 1 := by omega
  rw [this]; ring

lemma sum_split (A : Set ℕ) (u v : ℕ) :
    (∑ x ∈ (Icc u v).filter (· ∈ A), x) + (∑ x ∈ (Icc u v).filter (· ∉ A), x)
      = ∑ x ∈ Icc u v, x :=
  Finset.sum_filter_add_sum_filter_not _ _ _

/-! ## Unique factorization of the test numbers -/

lemma odd_dvd_two_pow {m a : ℕ} (hm : ¬ 2 ∣ m) (h : m ∣ 2 ^ a) : m = 1 := by
  have hc : Nat.Coprime m (2 ^ a) :=
    Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm).symm
  exact Nat.Coprime.eq_one_of_dvd hc h

lemma factor_unique (e ℓ s q : ℕ) (hq : q.Prime) (hqe : 2 ^ e < q) (hℓ : 2 ≤ ℓ)
    (hℓs : ℓ < s) (hpar : ¬ 2 ∣ (ℓ + s)) (h : ℓ * s = 2 ^ e * q) : ℓ = 2 ^ e ∧ s = q := by
  by_cases hℓ2 : 2 ∣ ℓ
  · have hs2 : ¬ 2 ∣ s := by
      intro hs2; exact hpar (dvd_add hℓ2 hs2)
    have hcop : Nat.Coprime s (2 ^ e) :=
      Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hs2).symm
    have hsq : s ∣ q := hcop.dvd_of_dvd_mul_left ⟨ℓ, by rw [← h]; ring⟩
    rcases (Nat.dvd_prime hq).mp hsq with hs1 | hsq'
    · omega
    · subst hsq'
      refine ⟨?_, rfl⟩
      have hs0 : 0 < s := hq.pos
      exact Nat.eq_of_mul_eq_mul_right hs0 h
  · have hcop : Nat.Coprime ℓ (2 ^ e) :=
      Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hℓ2).symm
    have hlq : ℓ ∣ q := hcop.dvd_of_dvd_mul_left ⟨s, h.symm⟩
    rcases (Nat.dvd_prime hq).mp hlq with hl1 | hlq'
    · omega
    · subst hlq'
      exfalso
      have : s = 2 ^ e := by
        have h' : ℓ * s = ℓ * 2 ^ e := by rw [h]; ring
        exact Nat.eq_of_mul_eq_mul_left hq.pos h'
      omega

/-! ## A first hole -/

lemma exists_odd_pow_two (x : ℕ) (hx : 2 ≤ x) : ∃ i, x < 2 * 4 ^ i ∧ 2 * 4 ^ i ≤ 4 * x := by
  refine ⟨Nat.log 4 (x / 2) + 1, ?_, ?_⟩
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (x / 2)
    have h2 : x / 2 + 1 ≤ 4 ^ (Nat.log 4 (x / 2) + 1) := this
    omega
  · have h0 : x / 2 ≠ 0 := by omega
    have := Nat.pow_log_le_self 4 h0
    rw [pow_succ]
    omega

/-- For every large `Y` there is a positive integer in `(Y, 400 Y^4]` missing from `A`. -/
lemma first_hole (A : Set ℕ) (h0A : (0 : ℕ) ∉ A) (N0 : ℕ)
    (hrep : ∀ n ∈ A, N0 ≤ n → Represented A n) (Y : ℕ) (hY : 1 ≤ Y) (hYN : N0 ≤ 100 * Y ^ 4) :
    ∃ n, Y < n ∧ n ≤ 400 * Y ^ 4 ∧ n ∉ A := by
  by_contra H
  push Not at H
  obtain ⟨i, hi1, hi2⟩ := exists_odd_pow_two (100 * Y ^ 4) (by nlinarith [Nat.one_le_pow 4 Y hY])
  set N := 2 * 4 ^ i with hN
  have hY4 : Y ≤ Y ^ 4 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by norm_num)
  have hNA : N ∈ A := H N (by omega) (by omega)
  obtain ⟨u, v, huv, huA, hvA, hsum⟩ := hrep N hNA (by omega)
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at huA; exact absurd huA h0A
    · exact h
  have hsplit := sum_split A u v
  rw [← hsum] at hsplit
  set F := (Icc u v).filter (· ∉ A) with hF
  set D := ∑ x ∈ F, x with hD
  -- v < N
  have hvN : v < N := by
    have hu_mem : u ∈ (Icc u v).filter (· ∈ A) := by simp [huA, huv.le]
    have hv_mem : v ∈ (Icc u v).filter (· ∈ A) := by simp [hvA, huv.le]
    have : u + v ≤ ∑ x ∈ (Icc u v).filter (· ∈ A), x := by
      have hp : ∑ x ∈ ({u, v} : Finset ℕ), x = u + v := Finset.sum_pair huv.ne
      rw [← hp]
      apply Finset.sum_le_sum_of_subset
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu_mem
      · rw [Finset.mem_singleton.mp hx]; exact hv_mem
    omega
  -- holes in [u, v] are at most Y
  have hFY : ∀ x ∈ F, 1 ≤ x ∧ x ≤ Y := by
    intro x hx
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at hx
    refine ⟨by omega, ?_⟩
    by_contra hc
    exact hx.2 (H x (by omega) (by omega))
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · -- no holes: impossible by parity
    rw [hD, hFe, Finset.sum_empty, add_zero] at hsplit
    have hg := gauss_nat u v huv.le
    rw [← hsplit] at hg
    have hpow : N * 2 = 2 ^ (2 * i + 2) := by
      rw [hN, pow_add, pow_mul]; norm_num; ring
    rw [hpow] at hg
    set ℓ := v + 1 - u
    set s := u + v
    have hpar : ¬ 2 ∣ (ℓ + s) := by omega
    by_cases hℓ2 : 2 ∣ ℓ
    · have hs2 : ¬ 2 ∣ s := fun h2 => hpar (dvd_add hℓ2 h2)
      have := odd_dvd_two_pow hs2 ⟨ℓ, by rw [hg]; ring⟩
      omega
    · have := odd_dvd_two_pow hℓ2 ⟨s, hg⟩
      omega
  · obtain ⟨x0, hx0⟩ := hFne
    have huY : u ≤ Y := by
      have := hFY x0 hx0
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at hx0
      omega
    have hDpos : 1 ≤ D := by
      have := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx0
      have h1 := (hFY x0 hx0).1
      simp only [id] at this
      omega
    have hDle : D ≤ Y * Y := by
      have hsub : F ⊆ Icc 1 Y := by
        intro x hx; have := hFY x hx; exact Finset.mem_Icc.mpr this
      have hcard : F.card ≤ Y := by
        have := Finset.card_le_card hsub; simpa using this
      calc D = ∑ x ∈ F, x := rfl
        _ ≤ ∑ _x ∈ F, Y := Finset.sum_le_sum (fun x hx => (hFY x hx).2)
        _ = F.card * Y := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Y * Y := Nat.mul_le_mul_right _ hcard
    have hgi := gauss_int u v huv.le
    rw [← hsplit] at hgi
    push_cast at hgi
    -- 8 N is a perfect square
    set s0 : ℤ := 2 ^ (i + 2) with hs0
    have h8N : (N : ℤ) * 8 = s0 ^ 2 := by
      rw [hN, hs0]; push_cast
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      rw [show (8 : ℤ) = 2 ^ 3 by norm_num]
      rw [show (2 : ℤ) * 2 ^ (2 * i) * 2 ^ 3 = 2 ^ (2 * i + 4) by ring]
      congr 1; ring
    have hYz : (1 : ℤ) ≤ Y := by exact_mod_cast hY
    have hNz : (100 : ℤ) * Y ^ 4 < N := by exact_mod_cast hi1
    have hs0pos : 0 < s0 := by rw [hs0]; positivity
    have hs0big : 28 * (Y : ℤ) ^ 2 < s0 := by
      by_contra hc; push Not at hc
      have : s0 ^ 2 ≤ (28 * (Y : ℤ) ^ 2) ^ 2 := pow_le_pow_left₀ hs0pos.le hc 2
      nlinarith
    have huz : (1 : ℤ) ≤ u := by exact_mod_cast hu1
    have huYz : (u : ℤ) ≤ Y := by exact_mod_cast huY
    have hDz1 : (1 : ℤ) ≤ D := by exact_mod_cast hDpos
    have hDzY : (D : ℤ) ≤ Y * Y := by exact_mod_cast hDle
    have hE : (2 * (v : ℤ) + 1) ^ 2 = s0 ^ 2 + ((2 * (u : ℤ) - 1) ^ 2 + 8 * D) := by
      rw [← hgi, ← h8N]; ring
    have hEpos : 0 < (2 * (u : ℤ) - 1) ^ 2 + 8 * D := by positivity
    have hEsmall : (2 * (u : ℤ) - 1) ^ 2 + 8 * D < 2 * s0 + 1 := by nlinarith
    have hv0 : (0 : ℤ) ≤ 2 * v + 1 := by positivity
    have hlt1 : s0 < 2 * (v : ℤ) + 1 := by
      by_contra hc; push Not at hc
      have := pow_le_pow_left₀ hv0 hc 2
      nlinarith
    have hlt2 : 2 * (v : ℤ) + 1 < s0 + 1 := by
      by_contra hc; push Not at hc
      have := pow_le_pow_left₀ (by linarith) hc 2
      nlinarith
    omega

end Erdos423Hofstadter
