module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Partial sums of multiplicative functions and the squarefull part

`euler_partial_sum` bounds a partial sum of a nonnegative multiplicative function by an Euler
product, when its values at higher prime powers are small. `exists_sqfull_mul_squarefree` factors
every positive integer as a squarefull part times a coprime squarefree part.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Finset

/-- The sum of `p ^ (-7/4)` over all positive integers, which bounds the higher prime powers. -/
noncomputable def powerTail : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(7 / 4) : ℝ)

theorem sum_rpow_le_powerTail (S : Finset ℕ) :
    ∑ n ∈ S, (n : ℝ) ^ (-(7 / 4) : ℝ) ≤ powerTail :=
  (Real.summable_nat_rpow.2 (by norm_num)).sum_le_tsum S fun n _ => by positivity

theorem local_factor {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (h1 : g 1 = 1) {A : ℝ} (hA : 0 ≤ A) {p : ℕ}
    (hp : p.Prime) (hpow : ∀ j : ℕ, 2 ≤ j →
      g (p ^ j) ≤ A * (3 / 2) ^ j * ((p ^ j : ℕ) : ℝ) ^ (-(7 / 8) : ℝ)) :
    Summable (fun j : ℕ => g (p ^ j)) ∧
      ∑' j : ℕ, g (p ^ j) ≤ 1 + g p + 14 * A * (p : ℝ) ^ (-(7 / 4) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set x : ℝ := 3 / 2 * (p : ℝ) ^ (-(7 / 8) : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 5 / 6 := by
    have h2 : (9 / 5 : ℝ) ≤ (p : ℝ) ^ (7 / 8 : ℝ) := by
      calc (9 / 5 : ℝ) ≤ (2 : ℝ) ^ (7 / 8 : ℝ) := by
            rw [Real.le_rpow_iff_log_le (by norm_num) (by norm_num)]
            have h3 : Real.log ((9 / 5 : ℝ) ^ 8) ≤ Real.log ((2 : ℝ) ^ 7) :=
              Real.log_le_log (by norm_num) (by norm_num)
            rw [Real.log_pow, Real.log_pow] at h3
            push_cast at h3
            linarith
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)
    rw [hx, Real.rpow_neg hp0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hterm : ∀ j : ℕ, g (p ^ (j + 2)) ≤ A * x ^ 2 * x ^ j := by
    intro j
    refine (hpow (j + 2) (by omega)).trans (le_of_eq ?_)
    have e : ((p ^ (j + 2) : ℕ) : ℝ) ^ (-(7 / 8) : ℝ) = ((p : ℝ) ^ (-(7 / 8) : ℝ)) ^ (j + 2) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le,
        mul_comm]
    rw [e, mul_assoc, ← mul_pow, ← hx, pow_add]; ring
  have hgs : Summable fun j : ℕ => A * x ^ 2 * x ^ j :=
    (summable_geometric_of_lt_one hx0 (by linarith)).mul_left _
  have hs2 : Summable fun j : ℕ => g (p ^ (j + 2)) := hgs.of_nonneg_of_le (fun _ => hg _) hterm
  have hs : Summable fun j : ℕ => g (p ^ j) := (summable_nat_add_iff 2).1 hs2
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add 2, sum_range_succ, sum_range_one, pow_zero, pow_one, h1]
  have h3 : ∑' j : ℕ, g (p ^ (j + 2)) ≤ A * x ^ 2 * (1 - x)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hx0 (by linarith), ← tsum_mul_left]
    exact hs2.tsum_le_tsum hterm hgs
  have h4 : (1 - x)⁻¹ ≤ 6 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h5 : x ^ 2 = 9 / 4 * (p : ℝ) ^ (-(7 / 4) : ℝ) := by
    rw [hx, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp0.le]
    norm_num
  have h6 : A * x ^ 2 * (1 - x)⁻¹ ≤ A * x ^ 2 * 6 := by gcongr
  have h7 : 0 ≤ A * (p : ℝ) ^ (-(7 / 4) : ℝ) := by positivity
  rw [h5] at h3 h6
  nlinarith

/-- Partial sums of a nonnegative multiplicative function with small values at higher powers. -/
theorem euler_partial_sum {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (h1 : g 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n) {A : ℝ} (hA : 0 ≤ A)
    (hpow : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 2 ≤ j →
      g (p ^ j) ≤ A * (3 / 2) ^ j * ((p ^ j : ℕ) : ℝ) ^ (-(7 / 8) : ℝ)) (N : ℕ) :
    ∑ m ∈ Icc 1 N, g m ≤
      Real.exp (14 * A * powerTail) * Real.exp (∑ p ∈ Nat.primesLE N, g p) := by
  obtain ⟨-, hs⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum h1 hmul
    (fun {p} hp => by
      have := (local_factor hg h1 hA hp (hpow p hp)).1
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hg _)] using this) (N + 1)
  have hmem : ∀ m ∈ Icc 1 N, m ∈ (N + 1).smoothNumbers := by
    intro m hm
    rw [mem_Icc] at hm
    exact Nat.mem_smoothNumbers_of_lt hm.1 (by omega)
  have h2 : ∑ m ∈ Icc 1 N, g m ≤ ∏ p ∈ (N + 1).primesBelow, ∑' j : ℕ, g (p ^ j) := by
    have h3 := sum_le_hasSum ((Icc 1 N).attach.map
      ⟨fun m => (⟨m.1, hmem m.1 m.2⟩ : (N + 1).smoothNumbers), fun a b h =>
        Subtype.ext (congrArg (fun z : (N + 1).smoothNumbers => (z : ℕ)) h)⟩)
      (fun m _ => hg m) hs
    rw [sum_map] at h3
    refine le_trans (le_of_eq ?_) h3
    exact (sum_attach (Icc 1 N) g).symm
  refine h2.trans ?_
  calc _ ≤ ∏ p ∈ (N + 1).primesBelow, Real.exp (g p + 14 * A * (p : ℝ) ^ (-(7 / 4) : ℝ)) := by
        refine prod_le_prod₀ (fun p _ => tsum_nonneg fun _ => hg _) fun p hp => ?_
        have hpp := Nat.prime_of_mem_primesBelow hp
        refine (local_factor hg h1 hA hpp (hpow p hpp)).2.trans ?_
        have := Real.add_one_le_exp (g p + 14 * A * (p : ℝ) ^ (-(7 / 4) : ℝ))
        linarith
    _ = Real.exp (14 * A * ∑ p ∈ (N + 1).primesBelow, (p : ℝ) ^ (-(7 / 4) : ℝ)) *
        Real.exp (∑ p ∈ Nat.primesLE N, g p) := by
        rw [← Real.exp_sum, sum_add_distrib, ← mul_sum, ← Real.exp_add, add_comm]; rfl
    _ ≤ _ := by
        have := sum_rpow_le_powerTail (N + 1).primesBelow
        gcongr

/-- Every prime factor occurs at least twice. -/
def Sqfull (s : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ s → p ^ 2 ∣ s

theorem sqfull_one : Sqfull 1 := fun _ hp h => absurd (Nat.dvd_one.1 h) hp.one_lt.ne'

theorem sqfull_mul_iff {a b : ℕ} (hab : a.Coprime b) :
    Sqfull (a * b) ↔ Sqfull a ∧ Sqfull b := by
  constructor
  · intro h
    constructor
    · intro p hp hpa
      have h1 := h p hp (hpa.mul_right b)
      refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
      exact (Nat.Coprime.coprime_dvd_left hpa hab).pow_left 2
    · intro p hp hpb
      have h1 := h p hp (hpb.mul_left a)
      refine Nat.Coprime.dvd_of_dvd_mul_left ?_ h1
      exact (Nat.Coprime.coprime_dvd_right hpb hab).symm.pow_left 2
  · rintro ⟨ha, hb⟩ p hp h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact (ha p hp h).mul_right b
    · exact (hb p hp h).mul_left a

theorem sqfull_prime_pow {p j : ℕ} (hp : p.Prime) : Sqfull (p ^ j) ↔ j ≠ 1 := by
  constructor
  · rintro h rfl
    have h1 := h p hp (by simp)
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1
    omega
  · intro hj q hq hqd
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)
    subst hqp
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact absurd (Nat.dvd_one.1 (by simpa using hqd)) hq.one_lt.ne'
    · exact pow_dvd_pow q (by omega)

theorem exists_sqfull_mul_squarefree (m : ℕ) (hm : m ≠ 0) :
    ∃ s t : ℕ, m = s * t ∧ s.Coprime t ∧ Sqfull s ∧ Squarefree t := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hm
  | one => exact ⟨1, 1, by simp, by simp, sqfull_one, squarefree_one⟩
  | prime_pow p n hp hn =>
    rcases eq_or_ne n 1 with rfl | h1
    · exact ⟨1, p, by simp, by simp, sqfull_one, hp.squarefree⟩
    · exact ⟨p ^ n, 1, by simp, by simp, (sqfull_prime_pow hp).2 h1, squarefree_one⟩
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨s, t, rfl, h1, h2, h3⟩ := iha (by omega)
    obtain ⟨s', t', rfl, h1', h2', h3'⟩ := ihb (by omega)
    have c1 : s.Coprime s' := hab.coprime_dvd_left (Nat.dvd_mul_right s t) |>.coprime_dvd_right
      (Nat.dvd_mul_right s' t')
    have c2 : s.Coprime t' := hab.coprime_dvd_left (Nat.dvd_mul_right s t) |>.coprime_dvd_right
      (Nat.dvd_mul_left t' s')
    have c3 : t.Coprime s' := hab.coprime_dvd_left (Nat.dvd_mul_left t s) |>.coprime_dvd_right
      (Nat.dvd_mul_right s' t')
    have c4 : t.Coprime t' := hab.coprime_dvd_left (Nat.dvd_mul_left t s) |>.coprime_dvd_right
      (Nat.dvd_mul_left t' s')
    refine ⟨s * s', t * t', by ring, ?_, (sqfull_mul_iff c1).2 ⟨h2, h2'⟩,
      (Nat.squarefree_mul c4).2 ⟨h3, h3'⟩⟩
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_right h1 c2) (Nat.Coprime.mul_right c3.symm h1')

open Classical in
/-- Counting through the factorization: the integers up to `X` with a property are at most the
pairs of a squarefull `s` and a coprime squarefree `t ≤ X / s` with the property at `s t`. -/
theorem card_le_sqfull_sum (P : ℕ → Prop) (X : ℕ) :
    (((Icc 1 X).filter P).card : ℝ) ≤ ∑ s ∈ (Icc 1 X).filter Sqfull,
      (((Icc 1 (X / s)).filter fun t => Squarefree t ∧ s.Coprime t ∧ P (s * t)).card : ℝ) := by
  have h : (Icc 1 X).filter P ⊆ ((Icc 1 X).filter Sqfull).biUnion fun s =>
      ((Icc 1 (X / s)).filter fun t => Squarefree t ∧ s.Coprime t ∧ P (s * t)).image (s * ·) := by
    intro m hm
    simp only [mem_filter, mem_Icc] at hm
    obtain ⟨s, t, rfl, h1, h2, h3⟩ := exists_sqfull_mul_squarefree m (by omega)
    have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    simp only [mem_biUnion, mem_image, mem_filter, mem_Icc]
    refine ⟨s, ⟨⟨hs, (Nat.le_mul_of_pos_right s ht).trans hm.1.2⟩, h2⟩, t,
      ⟨⟨ht, (Nat.le_div_iff_mul_le hs).2 (by rw [mul_comm]; exact hm.1.2)⟩, h3, h1, hm.2⟩, rfl⟩
  have h2 := (card_le_card h).trans card_biUnion_le
  have h3 : ((Icc 1 X).filter P).card ≤ ∑ s ∈ (Icc 1 X).filter Sqfull,
      ((Icc 1 (X / s)).filter fun t => Squarefree t ∧ s.Coprime t ∧ P (s * t)).card :=
    h2.trans (sum_le_sum fun s _ => card_image_le)
  exact_mod_cast h3

end ErdosBarrierHeights
