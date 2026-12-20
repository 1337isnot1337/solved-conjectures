import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.GCD

/-!
# Erdős 423: arithmetic lemmas

Counting lemmas for the omission theorem: points of an arithmetic progression in an
interval, submultiplicativity of the divisor function, a divisor bound through small
divisors, the moment bound `∑_{a ≤ R} τ(a)^4 / a ≤ (1 + log R)^16`, and a divisor-function
average over a progression with power-of-two modulus.
-/

open Finset

namespace Erdos423Hofstadter

/-- Number of positive divisors. -/
abbrev tau (n : ℕ) : ℕ := #n.divisors

lemma tau_mul_le (m n : ℕ) : tau (m * n) ≤ tau m * tau n := by
  unfold tau
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

lemma tau_one : tau 1 = 1 := by simp [tau]

lemma tau_pos {n : ℕ} (hn : n ≠ 0) : 0 < tau n := by
  unfold tau
  exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩

lemma tau_prime {p : ℕ} (hp : p.Prime) : tau p = 2 := by
  unfold tau
  rw [Nat.Prime.divisors hp]
  rw [Finset.card_pair hp.one_lt.ne]

lemma tau_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : tau (p ^ k) = k + 1 := by
  unfold tau
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

/-! ## Arithmetic progressions in intervals -/

/-- Points `x` of a finite set of integers lying in `[α, β]` with `m ∣ a x + b`. -/
lemma ap_card_le (S : Finset ℤ) (α β : ℝ) (hαβ : α ≤ β)
    (hS : ∀ x ∈ S, α ≤ (x : ℝ) ∧ (x : ℝ) ≤ β) (m : ℕ) (hm : 0 < m) (a b : ℤ) :
    ((S.filter (fun x => (m : ℤ) ∣ a * x + b)).card : ℝ)
      ≤ (β - α) * (Int.gcd m a : ℝ) / m + 1 := by
  set T := S.filter (fun x => (m : ℤ) ∣ a * x + b) with hT
  set g := Int.gcd m a with hg
  have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hm.ne')
  have hgm : g ∣ m := by
    have := Int.gcd_dvd_left (a := (m : ℤ)) (b := a)
    rw [← hg] at this
    exact_mod_cast this
  set m' := m / g with hm'
  have hm'pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hgm) hgpos
  have hmm' : (m : ℝ) = m' * g := by
    rw [hm']; exact_mod_cast (Nat.div_mul_cancel hgm).symm
  have hnonneg : 0 ≤ (β - α) * (g : ℝ) / m := by
    apply div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe]; simp; linarith
  set x0 := T.min' hTne with hx0
  have hx0T : x0 ∈ T := T.min'_mem hTne
  have hx0S : x0 ∈ S := (Finset.mem_filter.mp hx0T).1
  -- every element of T is congruent to x0 modulo m'
  have hcong : ∀ x ∈ T, (m' : ℤ) ∣ x - x0 := by
    intro x hx
    have hxd := (Finset.mem_filter.mp hx).2
    have hx0d := (Finset.mem_filter.mp hx0T).2
    have h1 : x * a ≡ x0 * a [ZMOD (m : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have : x0 * a - x * a = (a * x0 + b) - (a * x + b) := by ring
      rw [this]; exact dvd_sub hx0d hxd
    have h2 := Int.ModEq.cancel_right_div_gcd (by exact_mod_cast hm) h1
    rw [Int.modEq_iff_dvd] at h2
    have h3 : ((m : ℤ) / (Int.gcd (m : ℤ) a : ℤ)) = (m' : ℤ) := by
      rw [← hg, hm']; push_cast [Int.natCast_div]; rfl
    rw [h3] at h2
    have : x - x0 = -(x0 - x) := by ring
    rw [this]; exact (dvd_neg).mpr h2
  set K : ℤ := ⌊(β - α) / m'⌋ with hK
  have hmaps : ∀ x ∈ T, (x - x0) / (m' : ℤ) ∈ Finset.Icc (0 : ℤ) K := by
    intro x hx
    obtain ⟨j, hj⟩ := hcong x hx
    have hm'z : (m' : ℤ) ≠ 0 := by exact_mod_cast hm'pos.ne'
    rw [hj, Int.mul_ediv_cancel_left _ hm'z]
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hle : x0 ≤ x := T.min'_le x hx
    rw [Finset.mem_Icc]
    constructor
    · have : (0 : ℤ) ≤ m' * j := by rw [← hj]; linarith
      have hp : (0 : ℤ) < m' := by exact_mod_cast hm'pos
      exact nonneg_of_mul_nonneg_right (by linarith) hp
    · apply Int.le_floor.mpr
      rw [le_div_iff₀ (by exact_mod_cast hm'pos)]
      have h1 : ((x - x0 : ℤ) : ℝ) = (m' : ℝ) * j := by rw [hj]; push_cast; ring
      have h2 := (hS x hxS).2
      have h3 := (hS x0 hx0S).1
      push_cast at h1
      nlinarith
  have hinj : Set.InjOn (fun x => (x - x0) / (m' : ℤ)) (T : Set ℤ) := by
    intro x hx y hy hxy
    simp only at hxy
    obtain ⟨j, hj⟩ := hcong x hx
    obtain ⟨k, hk⟩ := hcong y hy
    have hm'z : (m' : ℤ) ≠ 0 := by exact_mod_cast hm'pos.ne'
    rw [hj, hk, Int.mul_ediv_cancel_left _ hm'z, Int.mul_ediv_cancel_left _ hm'z] at hxy
    have : x - x0 = y - x0 := by rw [hj, hk, hxy]
    linarith
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at hcard
  have hK0 : 0 ≤ K := by
    apply Int.floor_nonneg.mpr
    exact div_nonneg (by linarith) (by positivity)
  have : ((K + 1 - 0).toNat : ℝ) = (K : ℝ) + 1 := by
    rw [sub_zero]
    have : (K + 1).toNat = K + 1 := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast this
  calc (T.card : ℝ) ≤ ((K + 1 - 0).toNat : ℝ) := by exact_mod_cast hcard
    _ = K + 1 := this
    _ ≤ (β - α) / m' + 1 := by
        have := Int.floor_le ((β - α) / (m' : ℝ)); linarith
    _ = (β - α) * (g : ℝ) / m + 1 := by
        rw [hmm']; field_simp

/-- Version of `ap_card_le` for natural numbers. -/
lemma ap_card_le_nat (S : Finset ℕ) (α β : ℝ) (hαβ : α ≤ β)
    (hS : ∀ x ∈ S, α ≤ (x : ℝ) ∧ (x : ℝ) ≤ β) (m : ℕ) (hm : 0 < m) (a b : ℕ) :
    ((S.filter (fun x => m ∣ a * x + b)).card : ℝ)
      ≤ (β - α) * (Nat.gcd m a : ℝ) / m + 1 := by
  have h := ap_card_le (S.map Nat.castEmbedding) α β hαβ (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    simpa using hS y hy) m hm a b
  have heq : (S.filter (fun x => m ∣ a * x + b)).card
      = ((S.map Nat.castEmbedding).filter (fun x : ℤ => (m : ℤ) ∣ a * x + b)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro x _
    simp only [Function.comp, Nat.castEmbedding_apply]
    exact_mod_cast Iff.rfl
  rw [heq]
  have hg : (Int.gcd (m : ℤ) (a : ℤ)) = Nat.gcd m a := by simp [Int.gcd]
  rw [hg] at h
  exact h

/-! ## Power-of-two gcd averages -/

lemma gcd_pow_two_le_sum (ℓ e : ℕ) :
    Nat.gcd ℓ (2 ^ e) ≤ ∑ j ∈ range (e + 1), if 2 ^ j ∣ ℓ then 2 ^ j else 0 := by
  have hd : Nat.gcd ℓ (2 ^ e) ∣ 2 ^ e := Nat.gcd_dvd_right _ _
  obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hkℓ : 2 ^ k ∣ ℓ := hkeq ▸ Nat.gcd_dvd_left _ _
  rw [hkeq]
  have hmem : k ∈ range (e + 1) := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum (f := fun j => if 2 ^ j ∣ ℓ then 2 ^ j else 0)
    (fun j _ => Nat.zero_le _) hmem
  simpa [hkℓ] using this

lemma sum_gcd_pow_two_le (S : Finset ℕ) (α β : ℝ) (hαβ : α ≤ β)
    (hS : ∀ x ∈ S, α ≤ (x : ℝ) ∧ (x : ℝ) ≤ β) (e : ℕ) :
    (∑ ℓ ∈ S, (Nat.gcd ℓ (2 ^ e) : ℝ)) ≤ (e + 1) * (β - α) + 2 ^ (e + 1) := by
  calc (∑ ℓ ∈ S, (Nat.gcd ℓ (2 ^ e) : ℝ))
      ≤ ∑ ℓ ∈ S, ∑ j ∈ range (e + 1), ((if 2 ^ j ∣ ℓ then 2 ^ j else 0 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro ℓ _
        have := gcd_pow_two_le_sum ℓ e
        exact_mod_cast this
    _ = ∑ j ∈ range (e + 1), ∑ ℓ ∈ S, ((if 2 ^ j ∣ ℓ then 2 ^ j else 0 : ℕ) : ℝ) :=
        Finset.sum_comm
    _ = ∑ j ∈ range (e + 1), (2 : ℝ) ^ j * ((S.filter (fun ℓ => 2 ^ j ∣ 1 * ℓ + 0)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.card_filter]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ℓ _
        simp only [one_mul, add_zero]
        split_ifs <;> simp
    _ ≤ ∑ j ∈ range (e + 1), ((β - α) + (2 : ℝ) ^ j) := by
        apply Finset.sum_le_sum
        intro j _
        have h := ap_card_le_nat S α β hαβ hS (2 ^ j) (by positivity) 1 0
        have hg : Nat.gcd (2 ^ j) 1 = 1 := Nat.gcd_one_right _
        rw [hg] at h
        push_cast at h
        have h2 : (0 : ℝ) < 2 ^ j := by positivity
        calc (2 : ℝ) ^ j * ((S.filter (fun ℓ => 2 ^ j ∣ 1 * ℓ + 0)).card : ℝ)
            ≤ 2 ^ j * ((β - α) * 1 / 2 ^ j + 1) := by
              apply mul_le_mul_of_nonneg_left h h2.le
          _ = (β - α) + 2 ^ j := by field_simp
    _ ≤ (e + 1) * (β - α) + 2 ^ (e + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        have : ∑ j ∈ range (e + 1), (2 : ℝ) ^ j ≤ 2 ^ (e + 1) := by
          induction e with
          | zero => norm_num
          | succ n ih =>
            rw [Finset.sum_range_succ]
            calc _ ≤ (2 : ℝ) ^ (n + 1) + 2 ^ (n + 1) := by linarith
              _ = 2 ^ (n + 1 + 1) := by ring
        linarith

/-! ## Integers that are differences of two squares -/

/-- The integers `x` for which `s^2 - x^2 = M` for some `s` number at most `2 τ(|M|)`. -/
lemma card_sq_diff_le (M : ℤ) (hM : M ≠ 0) (S : Finset ℤ)
    (h : ∀ x ∈ S, ∃ s : ℤ, s ^ 2 - x ^ 2 = M) : S.card ≤ 2 * tau M.natAbs := by
  classical
  choose! s hs using h
  let f : ℤ → ℕ × Bool := fun x => ((s x - x).natAbs, decide (s x - x < 0))
  have hmaps : ∀ x ∈ S, f x ∈ (M.natAbs.divisors ×ˢ (Finset.univ : Finset Bool)) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_univ, and_true, Nat.mem_divisors, f]
    refine ⟨?_, Int.natAbs_ne_zero.mpr hM⟩
    apply Int.natAbs_dvd_natAbs.mpr
    exact ⟨s x + x, by rw [← hs x hx]; ring⟩
  have hinj : Set.InjOn f (S : Set ℤ) := by
    intro x hx y hy hxy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have hax : s x - x ≠ 0 := by
      intro h0
      have := hs x hx
      have : M = (s x - x) * (s x + x) := by rw [← this]; ring
      rw [h0, zero_mul] at this; exact hM this
    have hay : s y - y ≠ 0 := by
      intro h0
      have := hs y hy
      have : M = (s y - y) * (s y + y) := by rw [← this]; ring
      rw [h0, zero_mul] at this; exact hM this
    have heq : s x - x = s y - y := by
      rcases Int.natAbs_eq (s x - x) with hx' | hx' <;>
      rcases Int.natAbs_eq (s y - y) with hy' | hy'
      · rw [hx', hy', h1]
      · exfalso
        have a1 : ¬ (s x - x < 0) := by
          intro hlt; rw [hx'] at hlt; omega
        have a2 : s y - y < 0 := by
          rw [hy']; have : 0 < (s y - y).natAbs := Int.natAbs_pos.mpr hay; omega
        simp [a1, a2] at h2
      · exfalso
        have a1 : s x - x < 0 := by
          rw [hx']; have : 0 < (s x - x).natAbs := Int.natAbs_pos.mpr hax; omega
        have a2 : ¬ (s y - y < 0) := by
          intro hlt; rw [hy'] at hlt; omega
        simp [a1, a2] at h2
      · rw [hx', hy', h1]
    have e1 := hs x hx
    have e2 := hs y hy
    have f1 : M = (s x - x) * (s x + x) := by rw [← e1]; ring
    have f2 : M = (s y - y) * (s y + y) := by rw [← e2]; ring
    rw [heq] at f1
    have : s x + x = s y + y := by
      have := f1.symm.trans f2
      exact mul_left_cancel₀ hay this
    linarith
  have := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
  unfold tau; linarith

/-! ## A divisor bound through small divisors -/

/-- All prime factors of `r` exceed `z`. -/
def Rough (z r : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ r → z < p

lemma tau_rough_le (z : ℕ) : ∀ (K r : ℕ), Rough z r → r ≠ 0 → r < (z + 1) ^ K →
    tau r ≤ 2 ^ K := by
  intro K
  induction K with
  | zero => intro r _ hr0 hlt; simp at hlt; omega
  | succ K ih =>
    intro r hr hr0 hlt
    by_cases h1 : r = 1
    · subst h1; rw [tau_one]; exact Nat.one_le_two_pow
    set p := r.minFac with hp
    have hpp : p.Prime := Nat.minFac_prime h1
    have hpd : p ∣ r := Nat.minFac_dvd r
    have hpz : z < p := hr p hpp hpd
    have hrr : r = p * (r / p) := (Nat.mul_div_cancel' hpd).symm
    have hq0 : r / p ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hrr; exact hr0 hrr
    have hqlt : r / p < (z + 1) ^ K := by
      by_contra hc
      rw [not_lt] at hc
      have : (z + 1) ^ (K + 1) ≤ r := by
        calc (z + 1) ^ (K + 1) = (z + 1) ^ K * (z + 1) := pow_succ _ _
          _ ≤ (r / p) * p := Nat.mul_le_mul hc hpz
          _ = r := by rw [mul_comm]; exact hrr.symm
      omega
    have hqr : Rough z (r / p) := by
      intro q hq hqd
      exact hr q hq (dvd_trans hqd (Nat.div_dvd_of_dvd hpd))
    have := ih (r / p) hqr hq0 hqlt
    calc tau r = tau (p * (r / p)) := by rw [← hrr]
      _ ≤ tau p * tau (r / p) := tau_mul_le _ _
      _ = 2 * tau (r / p) := by rw [tau_prime hpp]
      _ ≤ 2 * 2 ^ K := by omega
      _ = 2 ^ (K + 1) := by ring

/-- Every nonzero `m` has a divisor `a ≤ y z` that either exceeds `y` or leaves a
cofactor with all prime factors above `z`. -/
lemma exists_split (y z : ℕ) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    ∀ m : ℕ, m ≠ 0 → ∃ a, a ∣ m ∧ a ≤ y * z ∧ (y < a ∨ Rough z (m / a)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm0
    by_cases hr : Rough z m
    · exact ⟨1, one_dvd m, by nlinarith, Or.inr (by simpa using hr)⟩
    have : ∃ q, q.Prime ∧ q ∣ m ∧ q ≤ z := by
      simp only [Rough, not_forall, not_lt, exists_prop] at hr; exact hr
    obtain ⟨q, hq, hqd, hqz⟩ := this
    have hm1 : m ≠ 1 := by rintro rfl; exact hq.one_lt.ne' (Nat.dvd_one.mp hqd)
    set p := m.minFac with hp
    have hpp : p.Prime := Nat.minFac_prime hm1
    have hpd : p ∣ m := Nat.minFac_dvd m
    have hpz : p ≤ z := le_trans (Nat.minFac_le_of_dvd hq.two_le hqd) hqz
    set m' := m / p with hm'
    have hmm : m = p * m' := (Nat.mul_div_cancel' hpd).symm
    have hm'0 : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hmm; exact hm0 hmm
    have hm'lt : m' < m := by
      rw [hm']; exact Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hpp.one_lt
    obtain ⟨a', ha'd, ha'le, ha'⟩ := ih m' hm'lt hm'0
    have ha'm : a' ∣ m := dvd_trans ha'd (Nat.div_dvd_of_dvd hpd)
    rcases ha' with ha' | ha'
    · exact ⟨a', ha'm, ha'le, Or.inl ha'⟩
    by_cases hle : p * a' ≤ y * z
    · refine ⟨p * a', ?_, hle, Or.inr ?_⟩
      · rw [hmm]; exact Nat.mul_dvd_mul_left p ha'd
      · have : m / (p * a') = m' / a' := by rw [hm', Nat.div_div_eq_div_mul]
        rw [this]; exact ha'
    · rw [not_le] at hle
      refine ⟨a', ha'm, ha'le, Or.inl ?_⟩
      by_contra hc; rw [not_lt] at hc
      have : p * a' ≤ z * y := Nat.mul_le_mul hpz hc
      rw [mul_comm z y] at this
      omega

lemma tau_le_pow (y z K : ℕ) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    ∀ (c m M : ℕ), m ≠ 0 → m < y ^ c → m < (z + 1) ^ K →
      (∀ a, a ∣ m → a ≤ y * z → tau a ≤ M) → tau m ≤ 2 ^ K * M ^ c := by
  intro c
  induction c with
  | zero => intro m M hm0 hlt _ _; simp at hlt; omega
  | succ c ih =>
    intro m M hm0 hlt hK hM
    have hM1 : 1 ≤ M := by
      have := hM 1 (one_dvd m) (by nlinarith); rwa [tau_one] at this
    obtain ⟨a, had, hale, ha⟩ := exists_split y z hy hz m hm0
    have hmm : m = a * (m / a) := (Nat.mul_div_cancel' had).symm
    have hq0 : m / a ≠ 0 := by intro h0; rw [h0, mul_zero] at hmm; exact hm0 hmm
    have htaua : tau a ≤ M := hM a had hale
    rcases ha with ha | ha
    · have hqlt : m / a < y ^ c := by
        by_contra hc; rw [not_lt] at hc
        have : y ^ (c + 1) ≤ m := by
          calc y ^ (c + 1) = y ^ c * y := pow_succ _ _
            _ ≤ (m / a) * a := Nat.mul_le_mul hc ha.le
            _ = m := by rw [mul_comm]; exact hmm.symm
        omega
      have hqK : m / a < (z + 1) ^ K := lt_of_le_of_lt (Nat.div_le_self _ _) hK
      have hq := ih (m / a) M hq0 hqlt hqK (fun b hb hbz =>
        hM b (dvd_trans hb (Nat.div_dvd_of_dvd had)) hbz)
      calc tau m = tau (a * (m / a)) := by rw [← hmm]
        _ ≤ tau a * tau (m / a) := tau_mul_le _ _
        _ ≤ M * (2 ^ K * M ^ c) := Nat.mul_le_mul htaua hq
        _ = 2 ^ K * M ^ (c + 1) := by ring
    · have hqK : m / a < (z + 1) ^ K := lt_of_le_of_lt (Nat.div_le_self _ _) hK
      have hq := tau_rough_le z K (m / a) ha hq0 hqK
      have hMc : 1 ≤ M ^ c := Nat.one_le_pow _ _ hM1
      calc tau m = tau (a * (m / a)) := by rw [← hmm]
        _ ≤ tau a * tau (m / a) := tau_mul_le _ _
        _ ≤ M * 2 ^ K := Nat.mul_le_mul htaua hq
        _ = 2 ^ K * (1 * M) := by ring
        _ ≤ 2 ^ K * (M ^ c * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hMc)
        _ = 2 ^ K * M ^ (c + 1) := by ring

/-- `τ(m) ≤ 2^11 ∑_{a ∣ m, a ≤ z^4} τ(a)^4` when `m < z^12` and `m < (z+1)^11`. -/
lemma tau_le_sum_small (z m : ℕ) (hz : 1 ≤ z) (hm0 : m ≠ 0) (h12 : m < z ^ 12)
    (h11 : m < (z + 1) ^ 11) :
    tau m ≤ 2 ^ 11 * ∑ a ∈ m.divisors.filter (· ≤ z ^ 4), tau a ^ 4 := by
  set F := m.divisors.filter (· ≤ z ^ 4) with hF
  have h1F : 1 ∈ F := by
    rw [hF, Finset.mem_filter]
    exact ⟨Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩, Nat.one_le_pow _ _ hz⟩
  have hFne : F.Nonempty := ⟨1, h1F⟩
  obtain ⟨a0, ha0F, ha0⟩ := Finset.exists_mem_eq_sup F hFne tau
  set M := F.sup tau with hM
  have hy : 1 ≤ z ^ 3 := Nat.one_le_pow _ _ hz
  have key := tau_le_pow (z ^ 3) z 11 hy hz 4 m M hm0 (by rw [← pow_mul]; exact h12) h11
    (by
      intro a ha haz
      apply Finset.le_sup (f := tau)
      rw [hF, Finset.mem_filter]
      refine ⟨Nat.mem_divisors.mpr ⟨ha, hm0⟩, ?_⟩
      calc a ≤ z ^ 3 * z := haz
        _ = z ^ 4 := by ring)
  have : M ^ 4 ≤ ∑ a ∈ F, tau a ^ 4 := by
    rw [ha0]
    exact Finset.single_le_sum (f := fun a => tau a ^ 4) (fun _ _ => Nat.zero_le _) ha0F
  calc tau m ≤ 2 ^ 11 * M ^ 4 := key
    _ ≤ 2 ^ 11 * ∑ a ∈ F, tau a ^ 4 := Nat.mul_le_mul_left _ this

/-! ## Moments of the divisor function -/

/-- `S j R = ∑_{a ≤ R} τ(a)^j / a`. -/
noncomputable def tauMoment (j R : ℕ) : ℝ := ∑ a ∈ Icc 1 R, (tau a : ℝ) ^ j / a

lemma tauMoment_nonneg (j R : ℕ) : 0 ≤ tauMoment j R := by
  unfold tauMoment
  apply Finset.sum_nonneg; intro a _; positivity

lemma tauMoment_zero (R : ℕ) : tauMoment 0 R ≤ 1 + Real.log R := by
  have h := harmonic_le_one_add_log R
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  unfold tauMoment
  simpa [div_eq_mul_inv] using h

lemma tauMoment_succ (j R : ℕ) : tauMoment (j + 1) R ≤ tauMoment j R ^ 2 := by
  classical
  unfold tauMoment
  -- pointwise bound through divisor pairs
  have hpt : ∀ a ∈ Icc 1 R, (tau a : ℝ) ^ (j + 1) / a ≤
      ∑ x ∈ a.divisorsAntidiagonal, ((tau x.1 : ℝ) ^ j / x.1) * ((tau x.2 : ℝ) ^ j / x.2) := by
    intro a ha
    have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
    have hcard : (a.divisorsAntidiagonal).card = tau a := by
      rw [← Nat.map_div_right_divisors, Finset.card_map]
    have : (tau a : ℝ) ^ (j + 1) / a = ∑ _x ∈ a.divisorsAntidiagonal, (tau a : ℝ) ^ j / a := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, pow_succ]; ring
    rw [this]
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨hx1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx10 : x.1 ≠ 0 := by intro h; rw [h, zero_mul] at hx1; exact ha0 hx1.symm
    have hx20 : x.2 ≠ 0 := by intro h; rw [h, mul_zero] at hx1; exact ha0 hx1.symm
    have ht : (tau a : ℝ) ≤ (tau x.1 : ℝ) * tau x.2 := by
      rw [← hx1]; exact_mod_cast tau_mul_le _ _
    have ht' : (tau a : ℝ) ^ j ≤ ((tau x.1 : ℝ) * tau x.2) ^ j :=
      pow_le_pow_left₀ (by positivity) ht j
    have hapos : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hcast : (a : ℝ) = (x.1 : ℝ) * x.2 := by rw [← hx1]; push_cast; ring
    rw [hcast, div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← mul_pow]; exact ht'
  calc ∑ a ∈ Icc 1 R, (tau a : ℝ) ^ (j + 1) / a
      ≤ ∑ a ∈ Icc 1 R, ∑ x ∈ a.divisorsAntidiagonal,
          ((tau x.1 : ℝ) ^ j / x.1) * ((tau x.2 : ℝ) ^ j / x.2) := Finset.sum_le_sum hpt
    _ = ∑ x ∈ (Icc 1 R).sigma (fun a => a.divisorsAntidiagonal),
          ((tau x.2.1 : ℝ) ^ j / x.2.1) * ((tau x.2.2 : ℝ) ^ j / x.2.2) := by
        rw [Finset.sum_sigma]
    _ ≤ ∑ y ∈ Icc 1 R ×ˢ Icc 1 R, ((tau y.1 : ℝ) ^ j / y.1) * ((tau y.2 : ℝ) ^ j / y.2) := by
        apply Finset.sum_le_sum_of_injOn (fun x => x.2)
        · intro x hx y hy hxy
          simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
            Nat.mem_divisorsAntidiagonal] at hx hy
          simp only at hxy
          have h1 : x.1 = y.1 := by rw [← hx.2.1, ← hy.2.1, hxy]
          exact Sigma.ext h1 (heq_of_eq hxy)
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
          simp only [Finset.mem_product, Finset.mem_Icc]
          have hx10 : x.2.1 ≠ 0 := by intro h; rw [h, zero_mul] at h3; omega
          have hx20 : x.2.2 ≠ 0 := by intro h; rw [h, mul_zero] at h3; omega
          refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
          · calc x.2.1 ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx20)
              _ ≤ R := by omega
          · calc x.2.2 ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx10)
              _ ≤ R := by omega
        · intro x _; exact le_refl _
        · intro y _ _; positivity
    _ = (∑ a ∈ Icc 1 R, (tau a : ℝ) ^ j / a) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_product]

lemma tauMoment_four (R : ℕ) : tauMoment 4 R ≤ (1 + Real.log R) ^ 16 := by
  have h0 := tauMoment_zero R
  have hn : ∀ j, 0 ≤ tauMoment j R := fun j => tauMoment_nonneg j R
  have h1 : tauMoment 1 R ≤ (1 + Real.log R) ^ 2 :=
    (tauMoment_succ 0 R).trans (pow_le_pow_left₀ (hn 0) h0 2)
  have h2 : tauMoment 2 R ≤ (1 + Real.log R) ^ 4 := by
    calc tauMoment 2 R ≤ tauMoment 1 R ^ 2 := tauMoment_succ 1 R
      _ ≤ ((1 + Real.log R) ^ 2) ^ 2 := pow_le_pow_left₀ (hn 1) h1 2
      _ = _ := by ring
  have h3 : tauMoment 3 R ≤ (1 + Real.log R) ^ 8 := by
    calc tauMoment 3 R ≤ tauMoment 2 R ^ 2 := tauMoment_succ 2 R
      _ ≤ ((1 + Real.log R) ^ 4) ^ 2 := pow_le_pow_left₀ (hn 2) h2 2
      _ = _ := by ring
  calc tauMoment 4 R ≤ tauMoment 3 R ^ 2 := tauMoment_succ 3 R
    _ ≤ ((1 + Real.log R) ^ 8) ^ 2 := pow_le_pow_left₀ (hn 3) h3 2
    _ = _ := by ring

/-! ## Divisor sums over a progression with power-of-two modulus -/

lemma count_div_odd_part (T f : ℕ) (β : ℤ) (a : ℕ) (ha : 1 ≤ a) (haT : a ≤ T)
    (hne : ∀ t ∈ Icc (-(T : ℤ)) T, (2 ^ f * t + β) ≠ 0) :
    (((Icc (-(T : ℤ)) T).filter (fun t =>
        a ∣ (2 ^ f * t + β).natAbs / 2 ^ ((2 ^ f * t + β).natAbs.factorization 2))).card : ℝ)
      ≤ 3 * T / a := by
  classical
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hT1 : (1 : ℝ) ≤ T / a := by
    rw [le_div_iff₀ hapos]; exact_mod_cast (by omega : 1 * a ≤ T)
  by_cases h2 : 2 ∣ a
  · have : (Icc (-(T : ℤ)) T).filter (fun t =>
        a ∣ (2 ^ f * t + β).natAbs / 2 ^ ((2 ^ f * t + β).natAbs.factorization 2)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro t ht hdiv
      have hn0 : (2 ^ f * t + β).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hne t ht)
      exact Nat.not_dvd_ordCompl Nat.prime_two hn0 (dvd_trans h2 hdiv)
    rw [this]; simp; positivity
  · have hsub : (Icc (-(T : ℤ)) T).filter (fun t =>
        a ∣ (2 ^ f * t + β).natAbs / 2 ^ ((2 ^ f * t + β).natAbs.factorization 2)) ⊆
        (Icc (-(T : ℤ)) T).filter (fun t => (a : ℤ) ∣ 2 ^ f * t + β) := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      apply Int.natCast_dvd.mpr
      exact dvd_trans ht.2 (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _))
    have hcop : Nat.gcd a (2 ^ f) = 1 := by
      have : Nat.Coprime 2 a := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2
      exact Nat.Coprime.pow_right f this.symm
    have hap := ap_card_le (Icc (-(T : ℤ)) T) (-(T : ℝ)) T (by
      have : (0 : ℝ) ≤ T := by positivity
      linarith) (by
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
        constructor <;> [exact_mod_cast h1; exact_mod_cast h2]) a (by omega) (2 ^ f) β
    have hg : Int.gcd (a : ℤ) (2 ^ f) = 1 := by
      have : ((2 : ℤ) ^ f) = ((2 ^ f : ℕ) : ℤ) := by push_cast; rfl
      rw [this, Int.gcd_natCast_natCast, hcop]
    rw [hg] at hap
    calc _ ≤ (((Icc (-(T : ℤ)) T).filter (fun t => (a : ℤ) ∣ 2 ^ f * t + β)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((T : ℝ) - -(T : ℝ)) * ((1 : ℕ) : ℝ) / a + 1 := hap
      _ = 2 * (T / a) + 1 := by push_cast; ring
      _ ≤ 3 * T / a := by
          have : 3 * (T : ℝ) / a = 3 * (T / a) := by ring
          rw [this]; linarith

lemma divsum_ap (T f : ℕ) (β : ℤ) (Nmax z : ℕ) (hz : 1 ≤ z) (hzT : z ^ 4 ≤ T)
    (h12 : Nmax < z ^ 12) (h11 : Nmax < (z + 1) ^ 11)
    (hne : ∀ t ∈ Icc (-(T : ℤ)) T, (2 ^ f * t + β) ≠ 0)
    (hmax : ∀ t ∈ Icc (-(T : ℤ)) T, (2 ^ f * t + β).natAbs ≤ Nmax) :
    (∑ t ∈ Icc (-(T : ℤ)) T, (tau (2 ^ f * t + β).natAbs : ℝ))
      ≤ (Real.log Nmax / Real.log 2 + 1) * 2 ^ 11 * (3 * T) * (1 + Real.log ((z ^ 4 : ℕ) : ℝ)) ^ 16 := by
  classical
  set R := z ^ 4 with hR
  set V : ℝ := Real.log Nmax / Real.log 2 + 1 with hV
  -- notation for the odd part
  let n : ℤ → ℕ := fun t => (2 ^ f * t + β).natAbs
  let o : ℤ → ℕ := fun t => n t / 2 ^ ((n t).factorization 2)
  have hn0 : ∀ t ∈ Icc (-(T : ℤ)) T, n t ≠ 0 := fun t ht => Int.natAbs_ne_zero.mpr (hne t ht)
  -- step 1: τ(n) ≤ V τ(o)
  have hstep1 : ∀ t ∈ Icc (-(T : ℤ)) T, (tau (n t) : ℝ) ≤ V * tau (o t) := by
    intro t ht
    have hn := hn0 t ht
    set v := (n t).factorization 2
    have hsplit : 2 ^ v * o t = n t := Nat.ordProj_mul_ordCompl_eq_self (n t) 2
    have h1 : tau (n t) ≤ (v + 1) * tau (o t) := by
      calc tau (n t) = tau (2 ^ v * o t) := by rw [hsplit]
        _ ≤ tau (2 ^ v) * tau (o t) := tau_mul_le _ _
        _ = (v + 1) * tau (o t) := by rw [tau_prime_pow Nat.prime_two]
    have hv : (v : ℝ) ≤ Real.log Nmax / Real.log 2 := by
      have hpow : 2 ^ v ≤ Nmax := le_trans (Nat.ordProj_le 2 hn) (hmax t ht)
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [le_div_iff₀ hl2]
      have : Real.log ((2 : ℝ) ^ v) ≤ Real.log Nmax :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpow)
      rw [Real.log_pow] at this
      linarith
    calc (tau (n t) : ℝ) ≤ ((v : ℝ) + 1) * tau (o t) := by exact_mod_cast h1
      _ ≤ V * tau (o t) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hV]; linarith
  -- step 2: τ(o) through small divisors
  have hstep2 : ∀ t ∈ Icc (-(T : ℤ)) T, (tau (o t) : ℝ) ≤
      2 ^ 11 * ∑ a ∈ Icc 1 R, if a ∣ o t then (tau a : ℝ) ^ 4 else 0 := by
    intro t ht
    have hn := hn0 t ht
    have ho0 : o t ≠ 0 := by
      intro h0
      have hsplit : 2 ^ ((n t).factorization 2) * o t = n t :=
        Nat.ordProj_mul_ordCompl_eq_self (n t) 2
      rw [h0, mul_zero] at hsplit; exact hn hsplit.symm
    have hole : o t ≤ Nmax := le_trans (Nat.div_le_self _ _) (hmax t ht)
    have key := tau_le_sum_small z (o t) hz ho0 (lt_of_le_of_lt hole h12)
      (lt_of_le_of_lt hole h11)
    have hset : (o t).divisors.filter (· ≤ z ^ 4) = (Icc 1 R).filter (· ∣ o t) := by
      ext a
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, hle⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero ho0), hle⟩, hd⟩
      · rintro ⟨⟨_, hle⟩, hd⟩
        exact ⟨⟨hd, ho0⟩, hle⟩
    rw [hset, Finset.sum_filter] at key
    have : (tau (o t) : ℝ) ≤ 2 ^ 11 * ((∑ a ∈ Icc 1 R, if a ∣ o t then tau a ^ 4 else 0 : ℕ) : ℝ) := by
      exact_mod_cast key
    refine this.trans (le_of_eq ?_)
    push_cast
    rfl
  -- combine
  calc (∑ t ∈ Icc (-(T : ℤ)) T, (tau (2 ^ f * t + β).natAbs : ℝ))
      = ∑ t ∈ Icc (-(T : ℤ)) T, (tau (n t) : ℝ) := rfl
    _ ≤ ∑ t ∈ Icc (-(T : ℤ)) T, V * (2 ^ 11 *
          ∑ a ∈ Icc 1 R, if a ∣ o t then (tau a : ℝ) ^ 4 else 0) := by
        apply Finset.sum_le_sum
        intro t ht
        apply (hstep1 t ht).trans
        apply mul_le_mul_of_nonneg_left (hstep2 t ht)
        rw [hV]
        have : 0 ≤ Real.log Nmax / Real.log 2 := by
          apply div_nonneg _ (Real.log_pos one_lt_two).le
          apply Real.log_nonneg
          have h0 := hn0 (-(T : ℤ)) (by simp)
          have : 1 ≤ Nmax := by
            have : 1 ≤ n (-(T : ℤ)) := Nat.pos_of_ne_zero h0
            exact le_trans this (hmax _ (by simp))
          exact_mod_cast this
        linarith
    _ = V * 2 ^ 11 * ∑ a ∈ Icc 1 R, (tau a : ℝ) ^ 4 *
          (((Icc (-(T : ℤ)) T).filter (fun t => a ∣ o t)).card : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
        congr 2
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.card_filter]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        split_ifs <;> simp
    _ ≤ V * 2 ^ 11 * ∑ a ∈ Icc 1 R, (tau a : ℝ) ^ 4 * (3 * T / a) := by
        have hV0 : 0 ≤ V := by
          rw [hV]
          have : 0 ≤ Real.log Nmax / Real.log 2 := by
            apply div_nonneg _ (Real.log_pos one_lt_two).le
            apply Real.log_nonneg
            have h0 := hn0 (-(T : ℤ)) (by simp)
            have : 1 ≤ Nmax := by
              have : 1 ≤ n (-(T : ℤ)) := Nat.pos_of_ne_zero h0
              exact le_trans this (hmax _ (by simp))
            exact_mod_cast this
          linarith
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨ha1, haR⟩ := Finset.mem_Icc.mp ha
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact count_div_odd_part T f β a ha1 (le_trans haR hzT) hne
    _ = V * 2 ^ 11 * (3 * T) * tauMoment 4 R := by
        unfold tauMoment
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ ≤ V * 2 ^ 11 * (3 * T) * (1 + Real.log (R : ℝ)) ^ 16 := by
        have hV0 : 0 ≤ V := by
          rw [hV]
          have : 0 ≤ Real.log Nmax / Real.log 2 := by
            apply div_nonneg _ (Real.log_pos one_lt_two).le
            apply Real.log_nonneg
            have h0 := hn0 (-(T : ℤ)) (by simp)
            have : 1 ≤ Nmax := by
              have : 1 ≤ n (-(T : ℤ)) := Nat.pos_of_ne_zero h0
              exact le_trans this (hmax _ (by simp))
            exact_mod_cast this
          linarith
        apply mul_le_mul_of_nonneg_left (tauMoment_four R) (by positivity)

end Erdos423Hofstadter
