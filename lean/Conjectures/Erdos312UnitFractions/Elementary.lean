import Conjectures.Erdos312UnitFractions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Elementary ingredients for Erdős–Graham problem 312

Finite and arithmetic facts quoted in `results/erdos-312-unit-fractions`.
-/

namespace Erdos312UnitFractions

open Real Finset

/-! ### Kovač's example (source screen, `prior-art.md`) -/

/-- The mass of a multiset as a sum over its support weighted by multiplicities. -/
lemma mass_eq_sum_count (S : Multiset ℕ) :
    mass S = ∑ q ∈ S.toFinset, (S.count q : ℝ) * ((q : ℝ))⁻¹ := by
  unfold mass
  rw [Finset.sum_multiset_map_count]
  simp [nsmul_eq_mul]

/-- A multiset of primes in which every prime `p` occurs fewer than `p` times has no subsum
equal to `1` (reduce modulo a prime after clearing denominators). -/
theorem prime_mass_ne_one {S : Multiset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hc : ∀ p ∈ S, S.count p < p) : mass S ≠ 1 := by
  intro h1
  set s := S.toFinset
  set E : ℕ → ℕ := fun q => ∏ r ∈ s.erase q, r
  have hsP : ∀ q ∈ s, q.Prime := fun q hq => hS q (Multiset.mem_toFinset.1 hq)
  have hqE : ∀ q ∈ s, q * E q = ∏ r ∈ s, r := fun q hq => Finset.mul_prod_erase s id hq
  -- the identity `∑ count q * E q = ∏ s` in ℕ
  have hsum : ∑ q ∈ s, S.count q * E q = ∏ r ∈ s, r := by
    have hR : ∑ q ∈ s, ((S.count q * E q : ℕ) : ℝ) = ((∏ r ∈ s, r : ℕ) : ℝ) := by
      have : ∑ q ∈ s, (S.count q : ℝ) * ((q : ℝ))⁻¹ * ((∏ r ∈ s, r : ℕ) : ℝ) =
          ((∏ r ∈ s, r : ℕ) : ℝ) := by
        rw [← Finset.sum_mul, ← mass_eq_sum_count, h1, one_mul]
      rw [← this]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (hsP q hq).ne_zero
      rw [← hqE q hq]
      push_cast
      field_simp
    exact_mod_cast hR
  have hne : s.Nonempty := by
    refine Multiset.toFinset_nonempty.2 fun he => ?_
    rw [he, mass_zero] at h1
    exact zero_ne_one h1
  obtain ⟨p, hp⟩ := hne
  have hpp := hsP p hp
  have hdvdP : p ∣ ∏ r ∈ s, r := Finset.dvd_prod_of_mem id hp
  rw [← Finset.add_sum_erase s _ hp] at hsum
  have hrest : p ∣ ∑ q ∈ s.erase p, S.count q * E q := by
    refine Finset.dvd_sum fun q hq => Dvd.dvd.mul_left ?_ _
    exact Finset.dvd_prod_of_mem id (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hq).symm, hp⟩)
  have hmain : p ∣ S.count p * E p := by
    rw [← hsum] at hdvdP
    exact (Nat.dvd_add_left hrest).1 hdvdP
  rcases (Nat.Prime.dvd_mul hpp).1 hmain with h | h
  · have hpos : 0 < S.count p := Multiset.count_pos.2 (Multiset.mem_toFinset.1 hp)
    exact absurd (Nat.le_of_dvd hpos h) (not_le.2 (hc p (Multiset.mem_toFinset.1 hp)))
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 h
    have := (Nat.prime_dvd_prime_iff_eq hpp (hsP q (Finset.mem_of_mem_erase hq))).1 hpq
    exact Finset.ne_of_mem_erase hq this.symm

/-- If every member of `S` is a positive divisor of `Q`, then `Q · M(S)` is a natural number. -/
lemma mass_mul_eq_nat {Q : ℕ} :
    ∀ S : Multiset ℕ, (∀ q ∈ S, 0 < q ∧ q ∣ Q) → ∃ k : ℕ, mass S * Q = k := by
  intro S
  induction S using Multiset.induction_on with
  | empty => intro _; exact ⟨0, by simp⟩
  | cons a S ih =>
    intro h
    obtain ⟨k, hk⟩ := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
    obtain ⟨ha0, b, hb⟩ := h a (Multiset.mem_cons_self a S)
    refine ⟨b + k, ?_⟩
    have : (a : ℝ) ≠ 0 := by exact_mod_cast ha0.ne'
    rw [mass_cons, add_mul, hk, hb]
    push_cast
    field_simp

/-- If no subsum equals `1` and all denominators divide `Q > 0`, then `Δ(A) ≥ 1/Q`. -/
theorem inv_le_gap {A : Multiset ℕ} {Q : ℕ} (hQ : 0 < Q) (h : ∀ q ∈ A, 0 < q ∧ q ∣ Q)
    (hno : ∀ S ≤ A, mass S ≠ 1) : ((Q : ℝ))⁻¹ ≤ gap A := by
  obtain ⟨S, hS, hm, h1⟩ := best_attained A
  obtain ⟨k, hk⟩ := mass_mul_eq_nat S fun q hq => h q (Multiset.mem_of_le hS hq)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hkQ : (k : ℝ) ≤ Q := by rw [← hk, hm]; nlinarith
  have hkne : k ≠ Q := by
    intro hkQ'
    apply hno S hS
    have : mass S * Q = 1 * Q := by rw [hk, hkQ', one_mul]
    exact mul_right_cancel₀ hQR.ne' this
  have hk1 : (k : ℝ) + 1 ≤ Q := by
    have : k + 1 ≤ Q := by
      have : k ≤ Q := by exact_mod_cast hkQ
      omega
    exact_mod_cast this
  unfold gap
  rw [← hm]
  have : mass S = k / Q := by field_simp; linarith
  rw [this, inv_eq_one_div, le_sub_iff_add_le, ← add_div, div_le_one hQR]
  linarith

/-- Kovač's example: `p - 1` copies of every prime `p ≤ z`. -/
def kovac (z : ℕ) : Multiset ℕ := ∑ p ∈ Nat.primesLE z, Multiset.replicate (p - 1) p

lemma mem_kovac {z q : ℕ} (hq : q ∈ kovac z) : q ∈ Nat.primesLE z := by
  unfold kovac at hq
  obtain ⟨p, hp, hq⟩ := Multiset.mem_sum.1 hq
  rw [Multiset.eq_of_mem_replicate hq]; exact hp

lemma count_kovac {z q : ℕ} (hq : q ∈ Nat.primesLE z) : (kovac z).count q = q - 1 := by
  unfold kovac
  rw [Multiset.count_sum', Finset.sum_eq_single q]
  · simp
  · intro b _ hb; simp only [Multiset.count_replicate]; simp [hb]
  · intro h; exact absurd hq h

lemma prime_of_mem_primesLE {z q : ℕ} (hq : q ∈ Nat.primesLE z) : q.Prime :=
  (Finset.mem_filter.1 hq).2

/-- In Kovač's example no subsum equals `1`, so the gap is at least the reciprocal primorial. -/
theorem kovac_gap (z : ℕ) : ((primorial z : ℝ))⁻¹ ≤ gap (kovac z) := by
  refine inv_le_gap (primorial_pos z) (fun q hq => ?_) (fun S hS => ?_)
  · have h := mem_kovac hq
    exact ⟨(prime_of_mem_primesLE h).pos, Finset.dvd_prod_of_mem id h⟩
  · refine prime_mass_ne_one (fun p hp => prime_of_mem_primesLE (mem_kovac
      (Multiset.mem_of_le hS hp))) (fun p hp => ?_)
    have h := mem_kovac (Multiset.mem_of_le hS hp)
    have := Multiset.le_iff_count.1 hS p
    rw [count_kovac h] at this
    have := (prime_of_mem_primesLE h).pos
    omega

/-- The mass of Kovač's example, `∑_{p ≤ z} (p-1)/p`, is at least half the number of primes
up to `z`. -/
theorem kovac_mass_ge (z : ℕ) : ((Nat.primesLE z).card : ℝ) / 2 ≤ mass (kovac z) := by
  have hsupp : (kovac z).toFinset ⊆ Nat.primesLE z := fun q hq =>
    mem_kovac (Multiset.mem_toFinset.1 hq)
  rw [mass_eq_sum_count]
  rw [Finset.sum_subset hsupp]
  · have hc : ((Nat.primesLE z).card : ℝ) / 2 = ∑ _q ∈ Nat.primesLE z, (1 / 2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hc]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [count_kovac hq]
    have h2 := (prime_of_mem_primesLE hq).two_le
    have hq1 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hq1]
    have : (2 : ℝ) ≤ q := by exact_mod_cast h2
    rw [sub_mul, mul_inv_cancel₀ (by positivity)]
    have : ((q : ℝ))⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  · intro q hq hq'
    rw [count_kovac hq] at *
    have : (kovac z).count q = 0 := Multiset.count_eq_zero.2 (fun h =>
      hq' (Multiset.mem_toFinset.2 h))
    rw [count_kovac hq] at this
    simp [this]

/-- The mass of Kovač's example is unbounded in `z`. -/
theorem kovac_mass_unbounded (K : ℝ) : ∃ z, K < mass (kovac z) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K)
  have h := Nat.tendsto_primeCounting'.eventually_ge_atTop (n + 1)
  obtain ⟨z, hz⟩ := h.exists
  refine ⟨z, lt_of_lt_of_le ?_ (kovac_mass_ge z)⟩
  have hcard : Nat.primeCounting' z ≤ (Nat.primesLE z).card := by
    rw [← Nat.primesBelow_card_eq_primeCounting']
    exact Finset.card_le_card (fun p hp => by
      simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩)
  have : ((n + 1 : ℕ) : ℝ) ≤ (Nat.primesLE z).card := by exact_mod_cast hz.trans hcard
  push_cast at this
  linarith

/-! ### Counting prime divisors -/

/-- Distinct primes of size at least `e^L` dividing a positive integer `q`: their number
times `L` is at most `log q` (by taking their product). -/
theorem card_large_prime_divisors {q : ℕ} (hq : 0 < q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ q) (L : ℝ) (hL : ∀ p ∈ P, Real.exp L ≤ p) :
    (P.card : ℝ) * L ≤ Real.log q := by
  have hdvd : ∏ p ∈ P, p ∣ q :=
    Finset.prod_primes_dvd q (fun p hp => (hP p hp).1.prime) (fun p hp => (hP p hp).2)
  have hle : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hdvd
  have h2 : Real.exp (P.card * L) ≤ ∏ p ∈ P, (p : ℝ) := by
    rw [Real.exp_nat_mul, ← Finset.prod_const]
    · exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hL
  push_cast at hle
  have := h2.trans hle
  rw [← Real.exp_log (by exact_mod_cast hq : (0 : ℝ) < q)] at this
  exact Real.exp_le_exp.1 this

/-- A finite set of integers all at least `2` has product at least `(card + 1)!`. -/
theorem factorial_le_prod : ∀ s : Finset ℕ, (∀ a ∈ s, 2 ≤ a) → (s.card + 1).factorial ≤ ∏ a ∈ s, a := by
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro h2
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ x ∈ s, 2 ≤ x := fun x hx => h2 x (Finset.mem_insert_of_mem hx)
    have hcard : s.card + 2 ≤ a := by
      have hsub : s ⊆ Finset.Ico 2 a := fun x hx =>
        Finset.mem_Ico.2 ⟨hs x hx, hlt x hx⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      have := h2 a (Finset.mem_insert_self a s)
      omega
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih hs)

/-- An integer `q > 0` with `k` distinct prime factors is at least `(k+1)!`
(`frequency-count.md`: "the product of the first `k` primes is at least `(k+1)!`"). -/
theorem factorial_card_primeFactors_le {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card + 1).factorial ≤ q :=
  (factorial_le_prod _ fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
    (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

/-- Two integers congruent modulo every prime of a set whose product exceeds their distance
are equal. -/
theorem eq_of_dvd_primes {a b : ℤ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hmod : ∀ p ∈ P, (p : ℤ) ∣ a - b) (hlt : |a - b| < ((∏ p ∈ P, p : ℕ) : ℤ)) : a = b := by
  have hdvd : ∏ p ∈ P, p ∣ (a - b).natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hP p hp).prime)
      (fun p hp => Int.natCast_dvd.1 (hmod p hp))
  by_contra hne
  have h0 : (a - b).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]; exact sub_ne_zero.2 hne
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
  have : ((∏ p ∈ P, p : ℕ) : ℤ) ≤ |a - b| := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hle
  exact absurd hlt (not_lt.2 this)

/-! ### The cofactor constraints, display (5) of `frequency-count.md` -/

/-- Let `n` be composite with greatest prime factor `p`, cofactor `a = n / p`, and a
multiplicity `m ≤ P⁻(n)` with `m ≥ n / ℓ`. Then `2 ≤ a ≤ ℓ`, `P⁺(a) ≤ p` and
`P⁻(a) ≥ m ≥ a p / ℓ`. -/
theorem cofactor_constraints {n p m : ℕ} {ℓ : ℝ} (hn2 : 2 ≤ n) (hnp : ¬ n.Prime)
    (hp : p.Prime) (hpn : p ∣ n) (hmax : ∀ q, q.Prime → q ∣ n → q ≤ p)
    (hm : m ≤ n.minFac) (hml : (n : ℝ) ≤ m * ℓ) :
    2 ≤ n / p ∧ ((n / p : ℕ) : ℝ) ≤ ℓ ∧ (∀ q, q.Prime → q ∣ n / p → q ≤ p) ∧
      m ≤ (n / p).minFac ∧ ((n / p : ℕ) : ℝ) * p ≤ m * ℓ := by
  obtain ⟨a, rfl⟩ := hpn
  have hp0 := hp.pos
  rw [Nat.mul_div_cancel_left a hp0]
  have ha2 : 2 ≤ a := by
    rcases Nat.lt_or_ge a 2 with h | h
    · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · simp at hn2
      · simp at hnp; exact absurd hp hnp
    · exact h
  have hadvd : a ∣ p * a := dvd_mul_left a p
  have hmina : (p * a).minFac ≤ a.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd a).trans hadvd)
  have hap : a.minFac ≤ p := hmax _ (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd a).trans hadvd)
  have hmp : (m : ℝ) ≤ p := by exact_mod_cast hm.trans (hmina.trans hap)
  have hprod : (a : ℝ) * p ≤ m * ℓ := by
    have : ((p * a : ℕ) : ℝ) = a * p := by push_cast; ring
    rw [← this]; exact hml
  refine ⟨ha2, ?_, fun q hq hqa => hmax q hq (hqa.trans hadvd), hm.trans hmina, hprod⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hℓ : 0 ≤ ℓ := by
    by_contra h
    push Not at h
    have : (m : ℝ) * ℓ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
    have : (0 : ℝ) < a * p := by positivity
    linarith
  have : (a : ℝ) * p ≤ p * ℓ := hprod.trans (mul_le_mul_of_nonneg_right hmp hℓ)
  nlinarith

/-! ### The single-factor and mixture estimates (`prime-spectrum.md`, (5)) -/

/-- Squared modulus of a mixture of characteristic functions: with `θ_j ≥ 0` and
`‖F_j‖ ≤ 1`, `‖1 - ∑θ_j + ∑θ_j F_j‖² ≤ 1 - 2(1 - ∑θ_j) ∑θ_j (1 - Re F_j)`. -/
theorem mixture_normSq_le {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (F : ι → ℂ)
    (hθ : ∀ j ∈ s, 0 ≤ θ j) (hF : ∀ j ∈ s, ‖F j‖ ≤ 1) :
    ‖((1 - ∑ j ∈ s, θ j : ℝ) : ℂ) + ∑ j ∈ s, (θ j : ℂ) * F j‖ ^ 2 ≤
      1 - 2 * (1 - ∑ j ∈ s, θ j) * ∑ j ∈ s, θ j * (1 - (F j).re) := by
  set t := ∑ j ∈ s, θ j
  set G := ∑ j ∈ s, (θ j : ℂ) * F j
  have hGn : ‖G‖ ≤ t := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hθ j hj)]
    exact mul_le_of_le_one_right (hθ j hj) (hF j hj)
  have hGre : G.re = ∑ j ∈ s, θ j * (F j).re := by
    simp [G, Complex.re_sum]
  have ht0 : 0 ≤ t := Finset.sum_nonneg hθ
  have hexp : ∑ j ∈ s, θ j * (1 - (F j).re) = t - G.re := by
    rw [hGre, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have h1 : Complex.normSq ((1 - t : ℝ) : ℂ) = (1 - t) ^ 2 := by
    rw [Complex.normSq_ofReal]; ring
  have h2 : (((1 - t : ℝ) : ℂ) * (starRingEnd ℂ) G).re = (1 - t) * G.re := by
    simp
  have h3 : Complex.normSq G ≤ t ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hGn 2
  rw [h1, h2]
  nlinarith

/-- The single-factor estimate of the weighted frequency test: for `0 ≤ θ ≤ 1/2` and
`‖F‖ ≤ 1`, `‖1 - θ + θF‖² ≤ 1 - θ (1 - Re F)`. -/
theorem single_normSq_le {θ : ℝ} {F : ℂ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (hF : ‖F‖ ≤ 1) :
    ‖((1 - θ : ℝ) : ℂ) + (θ : ℂ) * F‖ ^ 2 ≤ 1 - θ * (1 - F.re) := by
  have h := mixture_normSq_le ({()} : Finset Unit) (fun _ => θ) (fun _ => F)
    (fun _ _ => h0) (fun _ _ => hF)
  simp only [Finset.sum_singleton] at h
  have hre : F.re ≤ 1 := (Complex.re_le_norm F).trans hF
  have : 0 ≤ θ * (1 - F.re) := mul_nonneg h0 (by linarith)
  nlinarith

end Erdos312UnitFractions
