import Conjectures.Erdos288HarmonicIntervals.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev

/-!
# Erdős 288: the arithmetic reductions (Nayak's lemmas)

* `SylvesterTheorem`: Sylvester's 1892 theorem, taken as an explicit hypothesis.
* `overlapping_integral_iff`: for overlapping intervals the total is an integer exactly for
  the five ordered pairs (four unordered pairs) supported on `{1, 2}`.
* For disjoint intervals `[a,b]`, `[c,d]` with `b < c` and integral total:
  `upper_length_lt` (`d - c + 1 < b`), `prime_gt_not_dvd_upper` (no prime above `b`
  divides an upper denominator), `upper_dvd_lcmUpto` (every upper denominator divides
  `lcm(1,…,b)`), `upper_half_prime_dvd_upper` (every prime of `[a,b]` above `b/2`
  divides an upper denominator).
-/

namespace Erdos288HarmonicIntervals

open Finset

/-- **Sylvester's theorem (1892)**, in the form of the Shorey–Tijdeman survey: a product of
`k` consecutive positive integers, all greater than `k`, is divisible by a prime exceeding `k`.
Here the integers are `n, n+1, …, n+k-1` with `n > k`. -/
def SylvesterTheorem : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n → ∃ p, p.Prime ∧ k < p ∧ ∃ j ∈ Icc n (n + k - 1), p ∣ j

/-- An odd prime in the upper half `(s/2, s]` for `s ≥ 3` (Bertrand; `3` for `s = 3, 4`). -/
theorem exists_odd_prime_upper_half {s : ℕ} (hs : 3 ≤ s) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ s < 2 * p ∧ p ≤ s := by
  by_cases h : s ≤ 4
  · exact ⟨3, Nat.prime_three, by norm_num, by omega, by omega⟩
  · obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (s / 2) (by omega)
    refine ⟨p, hp, ?_, by omega, by omega⟩
    rintro rfl; omega

/-- Two distinct multiples of `p` differ by at least `p`. -/
theorem eq_of_dvd_of_dvd_of_dist {p x y : ℕ} (hx : p ∣ x) (hy : p ∣ y)
    (hxy : x ≤ y) (hlt : y - x < p) : x = y := by
  by_contra hne
  have h1 : p ∣ y - x := Nat.dvd_sub hy hx
  have h2 : 0 < y - x := by omega
  have := Nat.le_of_dvd h2 h1
  omega

/-- A prime `p ≥ 3` divides neither `1` nor `2`. -/
theorem not_dvd_one_or_two {p w : ℕ} (hp3 : 3 ≤ p) (hw : w = 1 ∨ w = 2) :
    ¬ p ∣ w := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- The key step for a single interval with multiplicities one or two: if `r < s` and
`s ≥ 3`, a weighted reciprocal sum over `[r, s]` with weights in `{1, 2}` is not an
integer.  (Bertrand's postulate if `r ≤ s - r + 1`, Sylvester's theorem otherwise.) -/
theorem interval_weighted_not_int (hSyl : SylvesterTheorem) {r s : ℕ} (hr : 1 ≤ r)
    (hrs : r < s) (hs : 3 ≤ s) (w : ℕ → ℕ) (hw : ∀ j ∈ Icc r s, w j = 1 ∨ w j = 2) (m : ℤ) :
    (∑ j ∈ Icc r s, (w j : ℚ) / j) ≠ m := by
  have hS0 : ∀ j ∈ Icc r s, j ≠ 0 := fun j hj => by simp only [mem_Icc] at hj; omega
  by_cases hsmall : 2 * r ≤ s + 1
  · obtain ⟨p, hp, hp2, h2p, hps⟩ := exists_odd_prime_upper_half hs
    have := Fact.mk hp
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpS : p ∈ Icc r s := by simp only [mem_Icc]; omega
    refine weighted_sum_not_int_of_prime w _ hS0 hpS dvd_rfl
      (not_dvd_one_or_two hp3 (hw p hpS)) (fun j hj hne _ hdvd => ?_) m
    simp only [mem_Icc] at hj
    obtain ⟨t, rfl⟩ := hdvd
    rcases t with _ | _ | t
    · omega
    · exact hne (by ring)
    · nlinarith
  · obtain ⟨p, hp, hkp, j₀, hj₀, hdvd⟩ := hSyl r (s - r + 1) (by omega) (by omega)
    have := Fact.mk hp
    have hIcc : Icc r (r + (s - r + 1) - 1) = Icc r s := by congr 1; omega
    rw [hIcc] at hj₀
    have hp3 : 3 ≤ p := by omega
    refine weighted_sum_not_int_of_prime w _ hS0 hj₀ hdvd
      (not_dvd_one_or_two hp3 (hw j₀ hj₀)) (fun j hj hne _ hdj => ?_) m
    simp only [mem_Icc] at hj hj₀
    rcases le_total j j₀ with h | h
    · exact hne (eq_of_dvd_of_dvd_of_dist hdj hdvd h (by omega))
    · exact hne (eq_of_dvd_of_dvd_of_dist hdvd hdj h (by omega)).symm

theorem recipSum_one_one : recipSum 1 1 = 1 := by simp [recipSum]

theorem recipSum_two_two : recipSum 2 2 = 1 / 2 := by simp [recipSum]

theorem recipSum_one_two : recipSum 1 2 = 3 / 2 := by
  rw [recipSum, show Icc 1 2 = {1, 2} by decide, sum_pair (by norm_num)]; norm_num

theorem five_halves_ne_int (m : ℤ) : (5 / 2 : ℚ) ≠ m := by
  intro h
  have h2 : ((5 : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective (α := ℚ) h2
  omega

/-- **Overlapping intervals** (Nayak, Lemma 3.1 and Theorem 3.2).  For intervals
`[a,b]`, `[c,d]` of positive integers that intersect, the total `∑ 1/j` (terms of the
intersection counted twice) is an integer exactly for the five ordered pairs
`([1,1],[1,1])`, `([2,2],[2,2])`, `([1,2],[1,2])`, `([1,2],[2,2])`, `([2,2],[1,2])`,
that is, the four unordered pairs supported on `{1,2}` with integral total. -/
theorem overlapping_integral_iff (hSyl : SylvesterTheorem) {a b c d : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d) (hov : a ≤ d ∧ c ≤ b) :
    (∃ m : ℤ, recipSum a b + recipSum c d = m) ↔
      (a, b, c, d) ∈ ({(1, 1, 1, 1), (2, 2, 2, 2), (1, 2, 1, 2), (1, 2, 2, 2), (2, 2, 1, 2)} :
        Finset (ℕ × ℕ × ℕ × ℕ)) := by
  constructor
  · rintro ⟨m, hm⟩
    set r := min a c
    set s := max b d
    have hsub1 : Icc a b ⊆ Icc r s := Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
    have hsub2 : Icc c d ⊆ Icc r s := Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
    rw [total_eq_weighted _ hsub1 hsub2] at hm
    have hwt : ∀ j ∈ Icc r s, wt a b c d j = 1 ∨ wt a b c d j = 2 := by
      intro j hj
      simp only [mem_Icc, r, s] at hj
      simp only [wt, mem_Icc]
      split_ifs <;> omega
    have hs2 : s ≤ 2 := by
      by_contra hs3
      push Not at hs3
      rcases lt_or_eq_of_le (show r ≤ s by omega) with hrs | hrs
      · exact interval_weighted_not_int hSyl (by omega) hrs hs3 _ hwt m hm
      · -- a single point: the total is `2 / s`
        have hab' : a = s ∧ b = s ∧ c = s ∧ d = s := by omega
        obtain ⟨h1, h2, h3, h4⟩ := hab'
        have hI : Icc r s = {s} := by rw [hrs]; exact Icc_self s
        rw [hI, sum_singleton] at hm
        have hw2 : wt a b c d s = 2 := by simp [wt, h1, h2, h3, h4]
        rw [hw2] at hm
        have hsQ : (3 : ℚ) ≤ s := by exact_mod_cast hs3
        have hpos : (0 : ℚ) < ((2 : ℕ) : ℚ) / s := by positivity
        have hlt : ((2 : ℕ) : ℚ) / s < 1 := by
          rw [div_lt_one (by linarith)]; push_cast; linarith
        rw [hm] at hpos hlt
        have h0 : (0 : ℤ) < m := by exact_mod_cast hpos
        have h1' : m < 1 := by exact_mod_cast hlt
        omega
    have hb2 : b ≤ 2 := le_trans (le_max_left _ _) hs2
    have hd2 : d ≤ 2 := le_trans (le_max_right _ _) hs2
    have ha2 : a ≤ 2 := by omega
    have hc2 : c ≤ 2 := by omega
    rw [← total_eq_weighted _ hsub1 hsub2] at hm
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
      simp only [recipSum_one_one, recipSum_one_two, recipSum_two_two] at hm <;>
      first
        | decide
        | omega
        | exact absurd (by rw [← hm]; norm_num) (five_halves_ne_int m)
  · intro h
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨2, by rw [recipSum_one_one]; norm_num⟩
    · exact ⟨1, by rw [recipSum_two_two]; norm_num⟩
    · exact ⟨3, by rw [recipSum_one_two]; norm_num⟩
    · exact ⟨2, by rw [recipSum_one_two, recipSum_two_two]; norm_num⟩
    · exact ⟨2, by rw [recipSum_one_two, recipSum_two_two]; norm_num⟩

section disjoint

variable {a b c d : ℕ} {m : ℤ}

/-- Obstruction for disjoint intervals: no prime `p` may divide an element `j₀` of the two
intervals to a power strictly larger than every other element. -/
theorem disjoint_obstruction (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hm : recipSum a b + recipSum c d = m) {p j₀ : ℕ} (hp : p.Prime)
    (hj₀ : j₀ ∈ Icc a b ∪ Icc c d) (hv : 1 ≤ padicValNat p j₀)
    (hother : ∀ j ∈ Icc a b ∪ Icc c d, j ≠ j₀ → padicValNat p j < padicValNat p j₀) : False := by
  have := Fact.mk hp
  have hsub1 : Icc a b ⊆ Icc a d := Icc_subset_Icc le_rfl (by omega)
  have hsub2 : Icc c d ⊆ Icc a d := Icc_subset_Icc (by omega) le_rfl
  rw [total_eq_weighted _ hsub1 hsub2] at hm
  have hS0 : ∀ j ∈ Icc a d, j ≠ 0 := fun j hj => by simp only [mem_Icc] at hj; omega
  have hwt : ∀ j, wt a b c d j ≠ 0 → j ∈ Icc a b ∪ Icc c d := by
    intro j hj
    simp only [wt, mem_union] at hj ⊢
    by_contra h; push Not at h; simp [h.1, h.2] at hj
  have hw1 : wt a b c d j₀ = 1 := by
    simp only [mem_union, mem_Icc] at hj₀
    simp only [wt, mem_Icc]
    split_ifs <;> omega
  have hj₀S : j₀ ∈ Icc a d := by
    simp only [mem_union, mem_Icc] at hj₀; simp only [mem_Icc]; omega
  exact weighted_sum_not_int _ _ hS0 hj₀S hv (by rw [hw1]; exact hp.not_dvd_one)
    (fun j _ hne hw => hother j (hwt j hw) hne) m hm

/-- Prime form of `disjoint_obstruction`. -/
theorem disjoint_obstruction_prime (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hm : recipSum a b + recipSum c d = m) {p j₀ : ℕ} (hp : p.Prime)
    (hj₀ : j₀ ∈ Icc a b ∪ Icc c d) (hdvd : p ∣ j₀)
    (hother : ∀ j ∈ Icc a b ∪ Icc c d, j ≠ j₀ → ¬ p ∣ j) : False := by
  have := Fact.mk hp
  have hpos : ∀ j ∈ Icc a b ∪ Icc c d, j ≠ 0 := fun j hj => by
    simp only [mem_union, mem_Icc] at hj; omega
  have hv : 1 ≤ padicValNat p j₀ := one_le_padicValNat_of_dvd (hpos j₀ hj₀) hdvd
  refine disjoint_obstruction ha hab hbc hcd hm hp hj₀ hv (fun j hj hne => ?_)
  rw [padicValNat.eq_zero_of_not_dvd (hother j hj hne)]; omega

/-- A prime `p > max(b, d - c)` divides no upper denominator. -/
theorem prime_not_dvd_upper_of_gt (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hm : recipSum a b + recipSum c d = m) {p : ℕ} (hp : p.Prime) (hpb : b < p)
    (hpk : d - c + 1 ≤ p) : ∀ j ∈ Icc c d, ¬ p ∣ j := by
  intro j₀ hj₀ hdvd
  refine disjoint_obstruction_prime ha hab hbc hcd hm hp (mem_union_right _ hj₀) hdvd ?_
  intro j hj hne hdj
  simp only [mem_union, mem_Icc] at hj hj₀
  rcases hj with hj | hj
  · have := Nat.le_of_dvd (by omega) hdj; omega
  · rcases le_total j j₀ with h | h
    · exact hne (eq_of_dvd_of_dvd_of_dist hdj hdvd h (by omega))
    · exact hne (eq_of_dvd_of_dvd_of_dist hdvd hdj h (by omega)).symm

/-- **Nayak, Theorem 4.1.** For disjoint intervals `[a,b]`, `[c,d]` (`b < c`) with integral
total, the upper length `k = d - c + 1` is less than `b`. -/
theorem upper_length_lt (hSyl : SylvesterTheorem) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c)
    (hcd : c ≤ d) (hm : recipSum a b + recipSum c d = m) : d - c + 1 < b := by
  by_contra hk
  push Not at hk
  by_cases hck : c ≤ d - c + 1
  · -- a prime in the upper half of `[1, d]` occurs just once
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
    refine disjoint_obstruction_prime ha hab hbc hcd hm hp
      (mem_union_right _ (by simp only [mem_Icc]; omega)) dvd_rfl ?_
    intro j hj hne hdj
    have hd2 : d < 2 * p := by omega
    simp only [mem_union, mem_Icc] at hj
    rcases hj with hj | hj
    · have := Nat.le_of_dvd (by omega) hdj; omega
    · obtain ⟨t, rfl⟩ := hdj
      rcases t with _ | _ | t
      · omega
      · exact hne (by ring)
      · nlinarith
  · obtain ⟨p, hp, hkp, j₀, hj₀, hdvd⟩ := hSyl c (d - c + 1) (by omega) (by omega)
    have hIcc : Icc c (c + (d - c + 1) - 1) = Icc c d := by congr 1; omega
    rw [hIcc] at hj₀
    exact prime_not_dvd_upper_of_gt ha hab hbc hcd hm hp (by omega) (by omega) j₀ hj₀ hdvd

/-- No prime above `b` divides an upper denominator; in particular the upper interval
contains no prime. -/
theorem prime_gt_not_dvd_upper (hSyl : SylvesterTheorem) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : recipSum a b + recipSum c d = m) {p : ℕ}
    (hp : p.Prime) (hpb : b < p) : ∀ j ∈ Icc c d, ¬ p ∣ j :=
  prime_not_dvd_upper_of_gt ha hab hbc hcd hm hp hpb
    (by have := upper_length_lt hSyl ha hab hbc hcd hm; omega)

/-- The upper interval of a disjoint solution contains no prime. -/
theorem no_prime_in_upper (hSyl : SylvesterTheorem) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : recipSum a b + recipSum c d = m) :
    ∀ j ∈ Icc c d, ¬ j.Prime := fun j hj hjp =>
  prime_gt_not_dvd_upper hSyl ha hab hbc hcd hm hjp
    (by simp only [mem_Icc] at hj; omega) j hj dvd_rfl

/-- **Nayak, Theorem 4.2.** Every prime power dividing an upper denominator is at most `b`. -/
theorem prime_pow_le_of_dvd_upper (hSyl : SylvesterTheorem) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : recipSum a b + recipSum c d = m) {p : ℕ}
    (hp : p.Prime) {j₀ : ℕ} (hj₀ : j₀ ∈ Icc c d) : p ^ padicValNat p j₀ ≤ b := by
  have := Fact.mk hp
  have hk := upper_length_lt hSyl ha hab hbc hcd hm
  by_contra hgt
  push Not at hgt
  set e := padicValNat p j₀
  have he : 1 ≤ e := by
    by_contra h0; push Not at h0
    have : e = 0 := by omega
    rw [this, pow_zero] at hgt; omega
  refine disjoint_obstruction ha hab hbc hcd hm hp (mem_union_right _ hj₀) he ?_
  intro j hj hne
  simp only [mem_union, mem_Icc] at hj hj₀
  by_contra hge
  push Not at hge
  have hdj : p ^ e ∣ j := (padicValNat_dvd_iff_le (by omega)).2 hge
  rcases hj with hj | hj
  · have := Nat.le_of_dvd (by omega) hdj; omega
  · have hd0 : p ^ e ∣ j₀ := pow_padicValNat_dvd
    rcases le_total j j₀ with h | h
    · exact hne (eq_of_dvd_of_dvd_of_dist hdj hd0 h (by omega))
    · exact hne (eq_of_dvd_of_dvd_of_dist hd0 hdj h (by omega)).symm

/-- **Nayak, Theorem 4.2.** Every upper denominator divides `lcm(1, …, b)`. -/
theorem upper_dvd_lcmUpto (hSyl : SylvesterTheorem) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : recipSum a b + recipSum c d = m) :
    ∀ j ∈ Icc c d, j ∣ Nat.lcmUpto b := by
  intro j hj
  have hj0 : j ≠ 0 := by simp only [mem_Icc] at hj; omega
  rw [← Nat.factorization_le_iff_dvd hj0 (Nat.lcmUpto_ne_zero b)]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto b hp, Nat.factorization_def j hp]
    exact Nat.le_log_of_pow_le hp.one_lt (prime_pow_le_of_dvd_upper hSyl ha hab hbc hcd hm hp hj)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The right endpoint of the upper interval is at most `lcm(1, …, b)`. -/
theorem upper_end_le_lcmUpto (hSyl : SylvesterTheorem) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hm : recipSum a b + recipSum c d = m) :
    d ≤ Nat.lcmUpto b :=
  Nat.le_of_dvd (Nat.lcmUpto_pos b)
    (upper_dvd_lcmUpto hSyl ha hab hbc hcd hm d (by simp only [mem_Icc]; omega))

/-- Every prime `p` of the lower interval with `b < 2p` divides some upper denominator. -/
theorem upper_half_prime_dvd_upper (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hm : recipSum a b + recipSum c d = m) {p : ℕ} (hp : p.Prime) (hap : a ≤ p) (hpb : p ≤ b)
    (h2p : b < 2 * p) : ∃ j ∈ Icc c d, p ∣ j := by
  by_contra hno
  push Not at hno
  refine disjoint_obstruction_prime ha hab hbc hcd hm hp
    (mem_union_left _ (by simp only [mem_Icc]; omega)) dvd_rfl ?_
  intro j hj hne hdj
  simp only [mem_union, mem_Icc] at hj
  rcases hj with hj | hj
  · obtain ⟨t, rfl⟩ := hdj
    rcases t with _ | _ | t
    · omega
    · exact hne (by ring)
    · nlinarith
  · exact hno j (by simp only [mem_Icc]; omega) hdj

end disjoint

end Erdos288HarmonicIntervals
