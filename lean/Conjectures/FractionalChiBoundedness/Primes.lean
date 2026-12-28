import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# A prime between `2n` and `3n`

For every `n ≥ 2` there is a prime `p` with `2n < p < 3n`. The proof compares the prime
factorizations of `6m choose 2m` and `3m choose m`: without a prime between `4m + 2` and `6m`, the
quotient is at most `(6m) ^ (√(6m) + 2) * 4 ^ m`, and this fails for large `m`. A list of primes
covers the small cases.
-/

namespace FractionalChiBoundedness

open Finset Nat

theorem fact_choose {n k p : ℕ} (hp : p.Prime) (h : n + k < p ^ 2) :
    ((n + k).choose k).factorization p = if p ≤ k % p + n % p then 1 else 0 := by
  have hb : Nat.log p (n + k) < 2 := by
    rcases Nat.eq_zero_or_pos (n + k) with h0 | h0
    · simp [h0]
    · exact Nat.log_lt_of_lt_pow h0.ne' h
  rw [Nat.factorization_choose' hp hb]
  simp only [show Ico 1 2 = {1} by rfl, filter_singleton, pow_one]
  split_ifs <;> simp

theorem mod_of_mul_add {a p t c : ℕ} (h : a = c + p * t) (hc : c < p) : a % p = c := by
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- A large prime `p` with `m < p ≤ 4m` that divides `6m choose 2m` divides `3m choose m`. -/
theorem fact_le {m p : ℕ} (hp : p.Prime) (h : 6 * m < p ^ 2) (h1 : m < p) (h2 : p ≤ 4 * m) :
    ((6 * m).choose (2 * m)).factorization p ≤ ((3 * m).choose m).factorization p := by
  rw [show 6 * m = 4 * m + 2 * m by ring, show 3 * m = 2 * m + m by ring,
    fact_choose hp (by omega), fact_choose hp (by omega), Nat.mod_eq_of_lt h1]
  have key : p ≤ 2 * m % p + 4 * m % p → p ≤ m + 2 * m % p := by
    intro h
    rcases lt_or_ge (2 * m) p with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at h ⊢
      rw [mod_of_mul_add (t := 1) (c := 4 * m - p) (by omega) (by omega)] at h
      omega
    · rw [mod_of_mul_add (a := 2 * m) (t := 1) (c := 2 * m - p) (by omega) (by omega)] at h ⊢
      rcases lt_or_ge (4 * m) (3 * p) with h4 | h4
      · rw [mod_of_mul_add (a := 4 * m) (t := 2) (c := 4 * m - 2 * p) (by omega) (by omega)] at h
        omega
      · omega
  split_ifs <;> omega

/-- The bound that follows if there is no prime between `4m + 2` and `6m`. -/
theorem choose_le_of_no_prime {m : ℕ} (hm : 0 < m)
    (hno : ∀ p : ℕ, p.Prime → 4 * m + 2 < p → 6 * m < p) :
    (6 * m).choose (2 * m) ≤ (6 * m) ^ (sqrt (6 * m) + 2) * 4 ^ m * (3 * m).choose m := by
  set s := sqrt (6 * m) with hs
  let a : ℕ → ℕ := fun p => if p < s + 1 then 6 * m else 1
  let b : ℕ → ℕ := fun p => if p < m + 1 ∧ p.Prime then p else 1
  let c : ℕ → ℕ := fun p => if p = 4 * m + 1 then 6 * m else 1
  have ha : ∀ p, 1 ≤ a p := fun p => by simp only [a]; split_ifs <;> omega
  have hb : ∀ p, 1 ≤ b p := fun p => by
    simp only [b]; split_ifs with h
    · exact h.2.one_lt.le
    · exact le_rfl
  have hc : ∀ p, 1 ≤ c p := fun p => by simp only [c]; split_ifs <;> omega
  have hpt : ∀ p ∈ range (6 * m + 1), p ^ ((6 * m).choose (2 * m)).factorization p ≤
      a p * b p * c p * p ^ ((3 * m).choose m).factorization p := by
    intro p hp
    rw [mem_range] at hp
    by_cases hpp : p.Prime
    swap
    · rw [factorization_eq_zero_of_not_prime _ hpp, factorization_eq_zero_of_not_prime _ hpp]
      rw [Nat.pow_zero, mul_one]
      exact Nat.mul_pos (Nat.mul_pos (ha p) (hb p)) (hc p)
    have hw : 1 ≤ p ^ ((3 * m).choose m).factorization p := Nat.pow_pos hpp.pos
    have hbig : p ^ ((6 * m).choose (2 * m)).factorization p ≤ 6 * m :=
      pow_factorization_choose_le (by omega)
    rcases lt_or_ge p (s + 1) with h | h
    · calc _ ≤ 6 * m * 1 * 1 * 1 := by simpa using hbig
        _ ≤ _ := by
          gcongr
          · exact (ite_eq_left h).ge
          · exact hb p
          · exact hc p
    have hsq : 6 * m < p ^ 2 := by
      rw [← Nat.sqrt_lt']
      exact h
    rcases lt_or_ge p (m + 1) with h1 | h1
    · calc _ ≤ 1 * p * 1 * 1 := by
            simpa using (Nat.pow_le_pow_right hpp.pos (factorization_choose_le_one hsq)).trans
              (pow_one p).le
        _ ≤ _ := by
          gcongr
          · exact ha p
          · exact (ite_eq_left ⟨h1, hpp⟩).ge
          · exact hc p
    rcases le_or_gt p (4 * m) with h2 | h2
    · calc _ ≤ 1 * 1 * 1 * p ^ ((3 * m).choose m).factorization p := by
            simpa using Nat.pow_le_pow_right hpp.pos (fact_le hpp hsq h1 h2)
        _ ≤ _ := by
          gcongr
          · exact ha p
          · exact hb p
          · exact hc p
    have h3 : p = 4 * m + 1 := by
      by_contra hne
      rcases eq_or_ne p (4 * m + 2) with h4 | h4
      · rcases hpp.eq_one_or_self_of_dvd 2 ⟨2 * m + 1, by omega⟩ with h5 | h5 <;> omega
      · have := hno p hpp (by omega)
        omega
    calc _ ≤ 1 * 1 * (6 * m) * 1 := by simpa using hbig
      _ ≤ _ := by
        gcongr
        · exact ha p
        · exact hb p
        · simp [c, h3]
  have hprod := Finset.prod_le_prod hpt
  rw [prod_pow_factorization_choose _ _ (by omega)] at hprod
  refine hprod.trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
  have e1 : ∏ p ∈ range (6 * m + 1), a p ≤ (6 * m) ^ (s + 1) := by
    simp only [a]
    rw [← prod_filter, prod_const]
    refine Nat.pow_le_pow_right (by omega) ?_
    refine (card_le_card (t := range (s + 1)) fun x hx => ?_).trans (card_range _).le
    exact mem_range.2 (mem_filter.1 hx).2
  have e2 : ∏ p ∈ range (6 * m + 1), b p ≤ 4 ^ m := by
    refine le_trans (le_of_eq ?_) (primorial_le_four_pow m)
    simp only [b, primorial]
    rw [← prod_filter]
    refine prod_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter, mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have e3 : ∏ p ∈ range (6 * m + 1), c p ≤ 6 * m := by
    simp only [c]
    rw [prod_ite_eq']
    split_ifs <;> omega
  have e4 : ∏ p ∈ range (6 * m + 1), p ^ ((3 * m).choose m).factorization p =
      (3 * m).choose m := by
    conv_rhs => rw [← prod_pow_factorization_choose (3 * m) m (by omega)]
    refine (prod_subset (fun x hx => ?_) fun x _ hx => ?_).symm
    · rw [mem_range] at *
      omega
    · rw [factorization_choose_eq_zero_of_lt (by rw [mem_range] at hx; omega), Nat.pow_zero]
  rw [e4]
  calc _ ≤ (6 * m) ^ (s + 1) * 4 ^ m * (6 * m) * (3 * m).choose m := by gcongr
    _ = _ := by ring

theorem choose_sq_le (m : ℕ) : (3 * m).choose m * (3 * m).choose m ≤ (6 * m).choose (2 * m) := by
  rw [show 6 * m = 3 * m + 3 * m by ring, Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ => (3 * m).choose ij.1 * (3 * m).choose ij.2)
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.2 (show (m, m).1 + (m, m).2 = 2 * m by simp; ring))

theorem choose_step (m : ℕ) : (3 * (m + 1)).choose (m + 1) * ((m + 1) * (2 * m + 2) * (2 * m + 1)) =
    (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).choose m := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (2 * m) m
  have h2 := Nat.add_choose_mul_factorial_mul_factorial (2 * m + 2) (m + 1)
  rw [show 2 * m + 2 + (m + 1) = 3 * m + 2 + 1 by ring, Nat.factorial_succ (3 * m + 2),
    Nat.factorial_succ (3 * m + 1), Nat.factorial_succ (3 * m), Nat.factorial_succ m,
    Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)] at h2
  rw [show 2 * m + m = 3 * m by ring] at h1
  rw [show 3 * m + 2 + 1 = 3 * (m + 1) by ring] at h2
  have hpos : 0 < (2 * m)! * m ! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [← h1] at h2
  linarith

theorem pow_le_choose {m : ℕ} (hm : 1 ≤ m) : 4 * 27 ^ m ≤ 9 * m * (3 * m).choose m * 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h := choose_step m
    have h' : 27 * m * (3 * m).choose m ≤ 4 * ((m + 1) * (3 * (m + 1)).choose (m + 1)) := by
      refine Nat.le_of_mul_le_mul_right (c := (2 * m + 2) * (2 * m + 1)) ?_ (by positivity)
      calc _ = (27 * m * ((2 * m + 2) * (2 * m + 1))) * (3 * m).choose m := by ring
        _ ≤ (4 * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1))) * (3 * m).choose m := by
          gcongr ?_ * _
          nlinarith
        _ = _ := by linarith
    calc 4 * 27 ^ (m + 1) = 27 * (4 * 27 ^ m) := by ring
      _ ≤ 27 * (9 * m * (3 * m).choose m * 4 ^ m) := by gcongr
      _ = 9 * (27 * m * (3 * m).choose m) * 4 ^ m := by ring
      _ ≤ 9 * (4 * ((m + 1) * (3 * (m + 1)).choose (m + 1))) * 4 ^ m := by gcongr
      _ = _ := by ring

theorem pow_twenty_le {s : ℕ} (hs : 160 ≤ s) : (s + 1) ^ 20 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h : 161 * (s + 1 + 1) ≤ 162 * (s + 1) := by omega
    have h' := Nat.pow_le_pow_left h 20
    rw [mul_pow, mul_pow] at h'
    have : 162 ^ 20 ≤ 2 * 161 ^ 20 := by norm_num
    refine Nat.le_of_mul_le_mul_left (c := 161 ^ 20) ?_ (by positivity)
    calc _ ≤ 162 ^ 20 * (s + 1) ^ 20 := h'
      _ ≤ 2 * 161 ^ 20 * 2 ^ s := by gcongr
      _ = _ := by ring

theorem exponent_le {m x e : ℕ} (h : 27 ^ m ≤ x * 16 ^ m) (hx : x ^ 10 ≤ 2 ^ e) :
    20 * m ≤ 3 * e := by
  have e1 : (27 ^ m) ^ 30 = 19683 ^ (10 * m) := by
    rw [show 19683 = 27 ^ 3 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have e2 : (16 ^ m) ^ 30 = 4096 ^ (10 * m) := by
    rw [show 4096 = 16 ^ 3 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have h1 : 4 ^ (10 * m) * 4096 ^ (10 * m) ≤ 2 ^ (3 * e) * 4096 ^ (10 * m) := by
    calc 4 ^ (10 * m) * 4096 ^ (10 * m) = 16384 ^ (10 * m) := by rw [← mul_pow]; norm_num
      _ ≤ 19683 ^ (10 * m) := Nat.pow_le_pow_left (by norm_num) _
      _ = (27 ^ m) ^ 30 := e1.symm
      _ ≤ (x * 16 ^ m) ^ 30 := Nat.pow_le_pow_left h _
      _ = (x ^ 10) ^ 3 * 4096 ^ (10 * m) := by rw [mul_pow, e2, ← pow_mul]
      _ ≤ (2 ^ e) ^ 3 * 4096 ^ (10 * m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
      _ = _ := by rw [← pow_mul, Nat.mul_comm e 3]
  have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by norm_num))
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h2
  have h3 := (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  omega

theorem pow_ten_le {x s : ℕ} (hs : 160 ≤ s) (h : x ≤ (s + 1) ^ 2) :
    (x ^ (s + 3)) ^ 10 ≤ 2 ^ (s * (s + 3)) := by
  calc (x ^ (s + 3)) ^ 10 ≤ (((s + 1) ^ 2) ^ (s + 3)) ^ 10 := by gcongr
    _ = ((s + 1) ^ 20) ^ (s + 3) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, show 2 * ((s + 3) * 10) = 20 * (s + 3) by ring]
    _ ≤ (2 ^ s) ^ (s + 3) := Nat.pow_le_pow_left (pow_twenty_le hs) _
    _ = _ := by rw [← pow_mul]

theorem exists_prime_large {m : ℕ} (hm : 4267 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ 4 * m + 2 < p ∧ p ≤ 6 * m := by
  by_contra! hno
  have h1 := (choose_sq_le m).trans (choose_le_of_no_prime (by omega) hno)
  have hpos : 0 < (3 * m).choose m := Nat.choose_pos (by omega)
  have h2 := Nat.le_of_mul_le_mul_right h1 hpos
  have h3 := pow_le_choose (m := m) (by omega)
  set s := sqrt (6 * m)
  have hs : 160 ≤ s := Nat.le_sqrt.2 (by omega)
  have hs1 : s * s ≤ 6 * m := Nat.sqrt_le _
  have hs2 : 6 * m ≤ (s + 1) ^ 2 := by
    rw [pow_two]
    exact (Nat.lt_succ_sqrt (6 * m)).le
  have h4 : 27 ^ m ≤ (6 * m) ^ (s + 3) * 16 ^ m := by
    have h5 : 4 * 27 ^ m ≤ 4 * ((6 * m) ^ (s + 3) * 16 ^ m) := by
      calc _ ≤ 9 * m * ((6 * m) ^ (s + 2) * 4 ^ m) * 4 ^ m := h3.trans (by gcongr)
        _ ≤ 24 * m * ((6 * m) ^ (s + 2) * 4 ^ m) * 4 ^ m := by gcongr; norm_num
        _ = _ := by
          have h16 : (16 : ℕ) ^ m = 4 ^ m * 4 ^ m := by rw [← mul_pow]; norm_num
          rw [h16]
          ring
    omega
  have h6 := exponent_le h4 (pow_ten_le hs hs2)
  nlinarith

theorem exists_prime_step {n : ℕ} (p : ℕ) {q : ℕ} (hq : 2 * q < 3 * p)
    (H : 2 * n < p → ∃ p : ℕ, p.Prime ∧ 2 * n < p ∧ p < 3 * n) (hn : 2 * n < q) (hqp : q.Prime) :
    ∃ p : ℕ, p.Prime ∧ 2 * n < p ∧ p < 3 * n := by
  rcases lt_or_ge q (3 * n) with h | h
  · exact ⟨q, hqp, hn, h⟩
  · exact H (by omega)

/-- For every `n ≥ 2` there is a prime between `2n` and `3n`. -/
theorem exists_prime_two_mul_three_mul {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 * n < p ∧ p < 3 * n := by
  rcases le_or_gt 8534 n with h | h
  · obtain ⟨p, hp, h1, h2⟩ := exists_prime_large (m := n / 2) (by omega)
    refine ⟨p, hp, by omega, lt_of_le_of_ne (by omega) fun h3 => ?_⟩
    rcases (Nat.prime_mul_iff.1 (h3 ▸ hp)) with h4 | h4 <;> omega
  have h' : 2 * n < 17203 := by omega
  clear h
  revert h'
  refine fun h => exists_prime_step 11471 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 7649 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 5101 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 3407 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 2273 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 1523 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 1019 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 683 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 457 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 307 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 211 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 149 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 101 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 71 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 53 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 37 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 29 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 23 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 17 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 13 (by norm_num) ?_ h (by norm_num)
  refine fun h => exists_prime_step 11 (by norm_num) ?_ h (by norm_num)
  intro h
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩

end FractionalChiBoundedness
