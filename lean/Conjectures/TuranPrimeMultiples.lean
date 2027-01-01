import Conjectures.TuranGrowingFacets
import Conjectures.HallTenenbaumMinimum.Primes
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Reciprocal mass with bounded prime multiplicities

The corollary of the growing-facets Turán density theorem on prime multiples, related to
Erdős problem 538. Let `P` be a set of primes and let `A ⊆ {1, …, N}` be such that every
integer has at most `s` representations `p * a` with `p ∈ P` and `a ∈ A`. The largest
value of `∑_{a ∈ A} 1 / a` is asymptotic to `log N * min 1 (s / λ)` as `s, λ → ∞`, where
`λ` is the sum of `1 / p` over the primes `p ∈ P` with `p ≤ N`.
-/

namespace TuranPrimeMultiples

open Finset TuranGrowingFacets
open Filter hiding map_map mem_sdiff
open scoped Topology

/-- Every integer has at most `s` representations `p * a` with `p ∈ P` prime, `a ∈ A`. -/
def Admissible (P : Set ℕ) (s N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ ∀ m, {p | p ∈ m.primeFactors ∧ p ∈ P ∧ m / p ∈ A}.ncard ≤ s

/-- The sum of the reciprocals. -/
noncomputable def recipSum (A : Finset ℕ) : ℝ := ∑ a ∈ A, 1 / (a : ℝ)

open Classical in
/-- The largest reciprocal sum of an admissible set. -/
noncomputable def mass (P : Set ℕ) (s N : ℕ) : ℝ :=
  ((((Icc 1 N).powerset.filter (Admissible P s N)).sup' ⟨∅, by
    refine mem_filter.2 ⟨empty_mem_powerset _, empty_subset _, fun m => ?_⟩
    simp⟩ recipSum))

open Classical in
/-- The primes of `P` up to `N`. -/
noncomputable def primesIn (P : Set ℕ) (N : ℕ) : Finset ℕ := (Nat.primesLE N).filter (· ∈ P)

/-- The sum of `1 / p` over the primes of `P` up to `N`. -/
noncomputable def lam (P : Set ℕ) (N : ℕ) : ℝ := ∑ p ∈ primesIn P N, 1 / (p : ℝ)

/-- The harmonic sum. -/
noncomputable def H (n : ℕ) : ℝ := recipSum (Icc 1 n)

theorem mem_primesIn {P : Set ℕ} {N p : ℕ} : p ∈ primesIn P N ↔ p ≤ N ∧ p.Prime ∧ p ∈ P := by
  classical
  rw [primesIn, mem_filter, Nat.mem_primesLE, and_assoc]

theorem prime_of_mem {P : Set ℕ} {N p : ℕ} (hp : p ∈ primesIn P N) : p.Prime :=
  (mem_primesIn.1 hp).2.1

theorem H_eq_harmonic (n : ℕ) : H n = (harmonic n : ℝ) := by
  rw [H, recipSum, harmonic_eq_sum_Icc]
  push_cast
  simp only [one_div]

theorem H_le (n : ℕ) : H n ≤ 1 + Real.log n := H_eq_harmonic n ▸ harmonic_le_one_add_log n

theorem log_le_H (n : ℕ) : Real.log (n + 1 : ℕ) ≤ H n :=
  H_eq_harmonic n ▸ log_add_one_le_harmonic n

theorem H_nonneg (n : ℕ) : 0 ≤ H n := by
  unfold H recipSum
  exact sum_nonneg fun _ _ => by positivity

theorem recipSum_le_mass {P : Set ℕ} {s N : ℕ} {A : Finset ℕ} (hA : Admissible P s N A) :
    recipSum A ≤ mass P s N := by
  classical
  exact le_sup' recipSum (mem_filter.2 ⟨mem_powerset.2 hA.1, hA⟩)

theorem mass_le {P : Set ℕ} {s N : ℕ} {b : ℝ} (h : ∀ A, Admissible P s N A → recipSum A ≤ b) :
    mass P s N ≤ b := by
  classical
  exact sup'_le _ _ fun A hA => h A (mem_filter.1 hA).2

theorem mass_le_H (P : Set ℕ) (s N : ℕ) : mass P s N ≤ H N :=
  mass_le fun _ hA => sum_le_sum_of_subset_of_nonneg hA.1 fun _ _ _ => by positivity

/-! ### The upper bound -/

theorem recipSum_mul_le {P : Set ℕ} {s N Y : ℕ} {A : Finset ℕ} (hA : Admissible P s N A) :
    recipSum A * lam P Y ≤ s * H (N * Y) := by
  classical
  have hmaps : ∀ x ∈ A ×ˢ primesIn P Y, x.1 * x.2 ∈ Icc 1 (N * Y) := by
    intro x hx
    obtain ⟨ha, hp⟩ := mem_product.1 hx
    have ha' := mem_Icc.1 (hA.1 ha)
    exact mem_Icc.2 ⟨Nat.mul_pos ha'.1 (prime_of_mem hp).pos,
      Nat.mul_le_mul ha'.2 (mem_primesIn.1 hp).1⟩
  rw [recipSum, lam, sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to hmaps, H,
    recipSum, mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (mem_Icc.1 hm).1; omega
  have hval : ∀ x ∈ (A ×ˢ primesIn P Y).filter (fun x => x.1 * x.2 = m),
      1 / (x.1 : ℝ) * (1 / (x.2 : ℝ)) = 1 / (m : ℝ) := by
    intro x hx
    rw [← (mem_filter.1 hx).2]
    push_cast
    rw [one_div_mul_one_div]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
  have hfin : {p | p ∈ m.primeFactors ∧ p ∈ P ∧ m / p ∈ A}.Finite :=
    m.primeFactors.finite_toSet.subset fun p hp => hp.1
  refine le_trans ?_ (hA.2 m)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine card_le_card_of_injOn Prod.snd (fun x hx => ?_) fun x hx y hy hxy => ?_
  · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨ha, hp⟩ := mem_product.1 hx1
    have hpp := prime_of_mem hp
    rw [hfin.coe_toFinset]
    refine ⟨Nat.mem_primeFactors.2 ⟨hpp, ?_, hm0⟩, (mem_primesIn.1 hp).2.2, ?_⟩
    · exact hx2 ▸ dvd_mul_left _ _
    · rwa [← hx2, Nat.mul_div_cancel _ hpp.pos]
  · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    have hpp := prime_of_mem (mem_product.1 hx1).2
    refine Prod.ext (Nat.eq_of_mul_eq_mul_right hpp.pos ?_) hxy
    rw [hx2, hxy, hy2]

/-! ### Moments of the number of prime factors from `P` -/

/-- The number of prime factors of `n` from `P`, up to `N`, with multiplicity. -/
noncomputable def X (P : Set ℕ) (N n : ℕ) : ℕ := ∑ p ∈ primesIn P N, n.factorization p

/-- The harmonic sum restricted to the multiples of `d`. -/
noncomputable def W (N d : ℕ) : ℝ := ∑ n ∈ Icc 1 N, if d ∣ n then 1 / (n : ℝ) else 0

theorem W_eq {N d : ℕ} (hd : 0 < d) : W N d = 1 / (d : ℝ) * H (N / d) := by
  have h : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨Nat.pos_of_ne_zero ?_, ?_⟩, rfl⟩
      · rintro rfl; simp at h1
      · rw [Nat.le_div_iff_mul_le hd, mul_comm]; exact h2
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le hd, mul_comm] at h2
      exact ⟨⟨Nat.mul_pos hd h1, h2⟩, dvd_mul_right _ _⟩
  rw [W, ← sum_filter, h, sum_image fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd hab, H,
    recipSum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [one_div_mul_one_div]

theorem W_le {N d : ℕ} (hd : 0 < d) : W N d ≤ H N * (1 / (d : ℝ)) := by
  rw [W_eq hd, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _))
    fun _ _ _ => by positivity

theorem sum_range_odd (v : ℕ) : ∑ j ∈ Icc 1 v, (2 * (j : ℝ) - 1) = (v : ℝ) ^ 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem sum_dvd_pow {p n N : ℕ} (hp : p.Prime) (hn : n ∈ Icc 1 N) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 N, (if p ^ j ∣ n then f j else 0) = ∑ j ∈ Icc 1 (n.factorization p), f j := by
  have hn' := mem_Icc.1 hn
  have hn0 : n ≠ 0 := by omega
  have hv : n.factorization p ≤ N := (Nat.factorization_lt p hn0).le.trans hn'.2
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hn0]
  omega

theorem factorization_eq_sum {p n N : ℕ} (hp : p.Prime) (hn : n ∈ Icc 1 N) :
    (n.factorization p : ℝ) = ∑ j ∈ Icc 1 N, if p ^ j ∣ n then (1 : ℝ) else 0 := by
  rw [sum_dvd_pow hp hn]
  simp

theorem factorization_sq_eq_sum {p n N : ℕ} (hp : p.Prime) (hn : n ∈ Icc 1 N) :
    (n.factorization p : ℝ) ^ 2 =
      ∑ j ∈ Icc 1 N, if p ^ j ∣ n then 2 * (j : ℝ) - 1 else 0 := by
  rw [sum_dvd_pow hp hn, sum_range_odd]

theorem sum_geom (p : ℕ) (hp : 2 ≤ p) (J : ℕ) :
    ∑ j ∈ Icc 1 J, (1 / (p : ℝ)) ^ j = (1 - (1 / (p : ℝ)) ^ J) / ((p : ℝ) - 1) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_Icc_succ_top (by omega), ih, pow_succ]
    field_simp
    ring

theorem sum_geom_odd (p : ℕ) (hp : 2 ≤ p) (J : ℕ) :
    ∑ j ∈ Icc 1 J, (2 * (j : ℝ) - 1) * (1 / (p : ℝ)) ^ j =
      ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 -
        (1 / (p : ℝ)) ^ J * ((2 * J + 1) / ((p : ℝ) - 1) + 2 / ((p : ℝ) - 1) ^ 2) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  induction J with
  | zero =>
    rw [Icc_eq_empty (by omega), sum_empty]
    field_simp
    push_cast
    ring
  | succ J ih =>
    have key : ∀ x : ℝ, x = 1 / (p : ℝ) →
        ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 -
            x ^ J * ((2 * J + 1) / ((p : ℝ) - 1) + 2 / ((p : ℝ) - 1) ^ 2) +
          (2 * ((J : ℝ) + 1) - 1) * (x ^ J * x) =
        ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 -
          x ^ J * x * ((2 * ((J : ℝ) + 1) + 1) / ((p : ℝ) - 1) + 2 / ((p : ℝ) - 1) ^ 2) := by
      intro x hx
      have hpx : (p : ℝ) = 1 / x := by rw [hx, one_div_one_div]
      have hx0 : x ≠ 0 := by rw [hx]; exact one_div_ne_zero h0
      have hx1 : 1 - x ≠ 0 := by
        intro h
        apply h1
        rw [hpx, show x = 1 by linarith]
        norm_num
      rw [hpx]
      field_simp
      ring
    rw [sum_Icc_succ_top (by omega), ih, pow_succ]
    push_cast
    exact key _ rfl

theorem sum_dvd_weight (N p J : ℕ) (hp : p.Prime) (f : ℕ → ℝ) (hf : ∀ j ∈ Icc 1 J, 0 ≤ f j) :
    ∑ n ∈ Icc 1 N, (∑ j ∈ Icc 1 J, if p ^ j ∣ n then f j else 0) / (n : ℝ) ≤
      H N * ∑ j ∈ Icc 1 J, f j * (1 / (p : ℝ)) ^ j := by
  simp_rw [sum_div]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h : ∑ n ∈ Icc 1 N, (if p ^ j ∣ n then f j else 0) / (n : ℝ) = f j * W N (p ^ j) := by
    rw [W, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [h]
  refine (mul_le_mul_of_nonneg_left (W_le (pow_pos hp.pos j)) (hf j hj)).trans (le_of_eq ?_)
  push_cast
  rw [one_div_pow]
  ring

/-- The expectation of the square of one exponent. -/
theorem moment_square (N p : ℕ) (hp : p.Prime) :
    ∑ n ∈ Icc 1 N, (n.factorization p : ℝ) ^ 2 / n ≤
      H N * (((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2) := by
  rw [sum_congr rfl fun n hn => by rw [factorization_sq_eq_sum hp hn]]
  have hf : ∀ j ∈ Icc 1 N, (0 : ℝ) ≤ 2 * (j : ℝ) - 1 := by
    intro j hj
    have : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
    linarith
  refine (sum_dvd_weight N p N hp _ hf).trans
    (mul_le_mul_of_nonneg_left ?_ (H_nonneg N))
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [sum_geom_odd p hp.two_le]
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  exact sub_le_self _ (by positivity)

/-- The expectation of a product of exponents of distinct primes. -/
theorem moment_cross (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∑ n ∈ Icc 1 N, (n.factorization p : ℝ) * (n.factorization q : ℝ) / n ≤
      H N * (1 / ((p : ℝ) - 1) * (1 / ((q : ℝ) - 1))) := by
  have h1 : ∀ n ∈ Icc 1 N, (n.factorization p : ℝ) * (n.factorization q : ℝ) / n =
      ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, if p ^ j * q ^ k ∣ n then 1 / (n : ℝ) else 0 := by
    intro n hn
    rw [factorization_eq_sum hp hn, factorization_eq_sum hq hn, sum_mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    have hcop : Nat.Coprime (p ^ j) (q ^ k) := Nat.coprime_pow_primes j k hp hq hpq
    have hiff : p ^ j * q ^ k ∣ n ↔ p ^ j ∣ n ∧ q ^ k ∣ n :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases ha : p ^ j ∣ n <;> by_cases hb : q ^ k ∣ n <;> simp [hiff, ha, hb]
  have h2 : ∑ n ∈ Icc 1 N, (n.factorization p : ℝ) * (n.factorization q : ℝ) / n =
      ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, W N (p ^ j * q ^ k) := by
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    rfl
  have hg : ∀ r : ℕ, r.Prime → ∑ j ∈ Icc 1 N, (1 / (r : ℝ)) ^ j ≤ 1 / ((r : ℝ) - 1) := by
    intro r hr
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    rw [sum_geom r hr.two_le]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [h2]
  calc ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, W N (p ^ j * q ^ k)
      ≤ ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, H N * ((1 / (p : ℝ)) ^ j * (1 / (q : ℝ)) ^ k) := by
        refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
        refine (W_le (Nat.mul_pos (pow_pos hp.pos j) (pow_pos hq.pos k))).trans (le_of_eq ?_)
        push_cast
        rw [one_div_pow, one_div_pow, one_div_mul_one_div]
    _ = H N * ((∑ j ∈ Icc 1 N, (1 / (p : ℝ)) ^ j) * ∑ k ∈ Icc 1 N, (1 / (q : ℝ)) ^ k) := by
        rw [sum_mul_sum, mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hg p hp) (hg q hq) ?_ ?_) (H_nonneg N)
        · exact sum_nonneg fun _ _ => by positivity
        · exact div_nonneg zero_le_one (by linarith)

theorem sum_tail_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h1 : (N : ℝ) ≠ 0 := by positivity
    have h2 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

theorem sum_tail_two (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Icc 2 N, 1 / ((n : ℝ) - 1) ^ 2 ≤ 2 - 1 / ((N : ℝ) - 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (N : ℝ) := by linarith
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    rw [add_sub_cancel_right]
    have h3 : 1 / (N : ℝ) ^ 2 ≤ 1 / ((N : ℝ) - 1) - 1 / (N : ℝ) := by
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem primesIn_subset (P : Set ℕ) (N : ℕ) : primesIn P N ⊆ Icc 2 N := fun _ hp =>
  mem_Icc.2 ⟨(prime_of_mem hp).two_le, (mem_primesIn.1 hp).1⟩

theorem sum_primes_one (P : Set ℕ) (N : ℕ) :
    ∑ p ∈ primesIn P N, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : primesIn P 0 = ∅ := subset_empty.1 ((primesIn_subset P 0).trans (by simp))
    simp [this]
  refine (sum_le_sum_of_subset_of_nonneg (primesIn_subset P N) fun n hn _ => ?_).trans ?_
  · have : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  rw [sum_tail_one N hN]
  exact sub_le_self _ (by positivity)

theorem sum_primes_two (P : Set ℕ) (N : ℕ) :
    ∑ p ∈ primesIn P N, 1 / ((p : ℝ) - 1) ^ 2 ≤ 2 := by
  rcases lt_or_ge N 2 with hN | hN
  · have : primesIn P N = ∅ := by
      refine subset_empty.1 ((primesIn_subset P N).trans ?_)
      rw [Icc_eq_empty (by omega)]
    simp [this]
  refine (sum_le_sum_of_subset_of_nonneg (primesIn_subset P N) fun n _ _ => ?_).trans ?_
  · positivity
  refine (sum_tail_two N hN).trans (sub_le_self _ ?_)
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact div_nonneg zero_le_one (by linarith)

theorem sum_inv_pred_le (P : Set ℕ) (N : ℕ) :
    ∑ p ∈ primesIn P N, 1 / ((p : ℝ) - 1) ≤ lam P N + 1 := by
  have h : ∀ p ∈ primesIn P N,
      1 / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem hp).two_le
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h0 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [sum_congr rfl h, sum_add_distrib]
  exact add_le_add le_rfl (sum_primes_one P N)

/-- The second moment of `X`. -/
theorem second_moment (P : Set ℕ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (X P N n : ℝ) ^ 2 / n ≤
      H N * ((lam P N) ^ 2 + 3 * lam P N + 6) := by
  classical
  set Q := primesIn P N with hQ
  have hpred : ∀ p ∈ Q, (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem hp).two_le
    exact div_nonneg zero_le_one (by linarith)
  have hexp : ∑ n ∈ Icc 1 N, (X P N n : ℝ) ^ 2 / n =
      ∑ p ∈ Q, ∑ q ∈ Q,
        ∑ n ∈ Icc 1 N, (n.factorization p : ℝ) * (n.factorization q : ℝ) / n := by
    have h : ∀ n ∈ Icc 1 N, (X P N n : ℝ) ^ 2 / n =
        ∑ p ∈ Q, ∑ q ∈ Q, (n.factorization p : ℝ) * (n.factorization q : ℝ) / n := by
      intro n _
      rw [X, ← hQ]
      push_cast
      rw [sq, sum_mul_sum, sum_div]
      exact sum_congr rfl fun p _ => by rw [sum_div]
    rw [sum_congr rfl h, sum_comm]
    exact sum_congr rfl fun p _ => sum_comm
  have hpair : ∀ p ∈ Q, ∀ q ∈ Q,
      ∑ n ∈ Icc 1 N, (n.factorization p : ℝ) * (n.factorization q : ℝ) / n ≤
        H N * (1 / ((p : ℝ) - 1) * (1 / ((q : ℝ) - 1))) +
          (if p = q then H N * (((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2) else 0) := by
    intro p hp q hq
    split_ifs with h
    · subst h
      have h1 := moment_square N p (prime_of_mem hp)
      simp_rw [sq (_ : ℝ)] at h1
      simp_rw [sq (_ : ℝ)]
      refine h1.trans (le_add_of_nonneg_left ?_)
      exact mul_nonneg (H_nonneg N) (mul_nonneg (hpred p hp) (hpred p hp))
    · rw [add_zero]
      exact moment_cross N p q (prime_of_mem hp) (prime_of_mem hq) h
  have hdiag : ∑ p ∈ Q, ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 ≤ lam P N + 5 := by
    have h : ∀ p ∈ Q, ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 =
        1 / ((p : ℝ) - 1) + 2 * (1 / ((p : ℝ) - 1) ^ 2) := by
      intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem hp).two_le
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [sum_congr rfl h, sum_add_distrib, ← mul_sum]
    have h1 := sum_inv_pred_le P N
    have h2 := sum_primes_two P N
    rw [← hQ] at h1 h2
    linarith
  rw [hexp]
  refine (sum_le_sum fun p hp => sum_le_sum fun q hq => hpair p hp q hq).trans ?_
  simp_rw [sum_add_distrib, sum_ite_eq]
  rw [sum_congr rfl fun p (hp : p ∈ Q) => ite_eq_left hp]
  simp_rw [← mul_sum]
  rw [← sum_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (H_nonneg N)
  have h1 := sum_inv_pred_le P N
  rw [← hQ] at h1
  have h0 : 0 ≤ ∑ p ∈ Q, 1 / ((p : ℝ) - 1) := sum_nonneg hpred
  have h2 := mul_le_mul h1 h1 h0 (h0.trans h1)
  nlinarith

/-- The first moment of `X`. -/
theorem first_moment (P : Set ℕ) {N : ℕ} (hN : 1 ≤ N) :
    lam P N * Real.log N - 2 * Real.log N ≤ ∑ n ∈ Icc 1 N, (X P N n : ℝ) / n := by
  classical
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h1 : ∑ n ∈ Icc 1 N, (X P N n : ℝ) / n =
      ∑ p ∈ primesIn P N, ∑ n ∈ Icc 1 N, (n.factorization p : ℝ) / n := by
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [X]
    push_cast
    rw [sum_div]
  have h2 : ∀ p ∈ primesIn P N, 1 / (p : ℝ) * Real.log N - Real.log p / p ≤
      ∑ n ∈ Icc 1 N, (n.factorization p : ℝ) / n := by
    intro p hp
    have hpp := prime_of_mem hp
    have hle : W N p ≤ ∑ n ∈ Icc 1 N, (n.factorization p : ℝ) / n := by
      refine sum_le_sum fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
      split_ifs with h
      · refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (hpp.dvd_iff_one_le_factorization hn0).1 h
      · positivity
    refine le_trans ?_ hle
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h3 : Real.log N - Real.log p ≤ H (N / p) := by
      rw [← Real.log_div hN0.ne' hp0.ne']
      refine le_trans ?_ (log_le_H _)
      refine Real.log_le_log (div_pos hN0 hp0) ?_
      rw [div_le_iff₀ hp0]
      exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N / p)) hpp.pos).le
    rw [W_eq hpp.pos]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
    ring
  have h4 : ∑ p ∈ primesIn P N, Real.log p / p ≤ 2 * Real.log N := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => ?_).trans
      (Erdos301Density.sum_log_div_le N)
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  rw [h1]
  refine le_trans ?_ (sum_le_sum h2)
  rw [sum_sub_distrib, ← sum_mul, lam]
  linarith

/-- The variance of `X` about `λ`. -/
theorem variance (P : Set ℕ) {N : ℕ} (hN : 2 ≤ N) (hlam : lam P N ≤ Real.log N) :
    ∑ n ∈ Icc 1 N, ((X P N n : ℝ) - lam P N) ^ 2 / n ≤ H N * (11 * lam P N + 6) := by
  set l := lam P N with hl
  have hl0 : 0 ≤ l := sum_nonneg fun _ _ => by positivity
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos hN1
  have hexp : ∑ n ∈ Icc 1 N, ((X P N n : ℝ) - l) ^ 2 / n =
      (∑ n ∈ Icc 1 N, (X P N n : ℝ) ^ 2 / n) -
        2 * l * (∑ n ∈ Icc 1 N, (X P N n : ℝ) / n) + l ^ 2 * H N := by
    rw [H, recipSum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have h1 := second_moment P N
  have h2 := first_moment P (show 1 ≤ N by omega)
  rw [← hl] at h1 h2
  have h3 : (l - 2) * (H N - 1) ≤ ∑ n ∈ Icc 1 N, (X P N n : ℝ) / n ∨ l < 2 := by
    rcases lt_or_ge l 2 with h | h
    · exact Or.inr h
    refine Or.inl (le_trans ?_ h2)
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (by have := H_le N; linarith) (by linarith)
  have h4 : (l - 2) * H N - l ≤ ∑ n ∈ Icc 1 N, (X P N n : ℝ) / n := by
    rcases h3 with h | h
    · linarith
    refine le_trans ?_ (sum_nonneg fun _ _ => by positivity)
    have := mul_nonpos_of_nonpos_of_nonneg (show l - 2 ≤ 0 by linarith) (H_nonneg N)
    linarith
  have h5 : l ≤ H N := by
    refine hlam.trans (le_trans ?_ (log_le_H N))
    exact Real.log_le_log (by linarith) (by push_cast; linarith)
  have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * l by linarith)
  have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * l by linarith)
  have h8 := H_nonneg N
  rw [hexp]
  nlinarith

/-- Chebyshev: few integers have many prime factors from `P`. -/
theorem sum_typical (P : Set ℕ) {N : ℕ} (hN : 2 ≤ N) (hlam : lam P N ≤ Real.log N)
    {t δ : ℝ} (ht : 0 < t) (htd : 11 * lam P N + 6 ≤ δ * t ^ 2) :
    (1 - δ) * H N ≤
      ∑ n ∈ (Icc 1 N).filter (fun n => (X P N n : ℝ) ≤ lam P N + t), 1 / (n : ℝ) := by
  set l := lam P N with hl
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 N)
    (fun n => (X P N n : ℝ) ≤ l + t) (fun n => 1 / (n : ℝ))
  have hbad : t ^ 2 * ∑ n ∈ (Icc 1 N).filter (fun n => ¬ (X P N n : ℝ) ≤ l + t), 1 / (n : ℝ) ≤
      ∑ n ∈ Icc 1 N, ((X P N n : ℝ) - l) ^ 2 / n := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun n hn => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => by positivity)
    have h := (mem_filter.1 hn).2
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ ht.le (by linarith) 2
  have hv := variance P hN (hl ▸ hlam)
  rw [← hl] at hv
  have h9 : ∑ n ∈ (Icc 1 N).filter (fun n => ¬ (X P N n : ℝ) ≤ l + t), 1 / (n : ℝ) ≤
      δ * H N := by
    refine le_of_mul_le_mul_left (hbad.trans (hv.trans ?_)) (pow_pos ht 2)
    have := mul_le_mul_of_nonneg_left htd (H_nonneg N)
    linarith
  have hH : H N = ∑ n ∈ Icc 1 N, 1 / (n : ℝ) := rfl
  linarith

/-! ### The lower construction -/

/-- A uniformly random permutation sends a `j`-set into `F` with probability
`|F| / binom M j`. -/
theorem card_perm {M j : ℕ} {F : Finset (Finset (Fin M))}
    (hF : (F : Set (Finset (Fin M))).Sized j) {S : Finset (Fin M)} (hS : S.card = j) :
    M.choose j * (univ.filter fun σ : Equiv.Perm (Fin M) => S.map σ.toEmbedding ∈ F).card =
      Fintype.card (Equiv.Perm (Fin M)) * F.card := by
  classical
  set c := fun S : Finset (Fin M) =>
    (univ.filter fun σ : Equiv.Perm (Fin M) => S.map σ.toEmbedding ∈ F).card with hc
  have hconst : ∀ T ∈ powersetCard j (univ : Finset (Fin M)), c T = c S := by
    intro T hT
    have hTS : T.card = S.card := by rw [(mem_powersetCard.1 hT).2, hS]
    have e : {x // x ∈ S} ≃ {x // x ∈ T} := equivOfCardEq hTS.symm
    set τ := e.extendSubtype with hτ
    have hmap : S.map τ.toEmbedding = T := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map, hTS])
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact e.extendSubtype_mem y hy
    refine card_bij (fun σ _ => τ.trans σ) (fun σ hσ => ?_) (fun σ _ σ' _ h => ?_) fun σ hσ => ?_
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [← hmap, map_map] at hσ
      exact hσ
    · exact Equiv.ext fun x => by simpa using Equiv.ext_iff.1 h (τ.symm x)
    · refine ⟨τ.symm.trans σ, ?_, Equiv.ext fun x => by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [← hmap, map_map]
      have : τ.toEmbedding.trans (τ.symm.trans σ).toEmbedding = σ.toEmbedding := by
        ext x; simp
      rwa [this]
  have htot : ∑ T ∈ powersetCard j (univ : Finset (Fin M)), c T =
      Fintype.card (Equiv.Perm (Fin M)) * F.card := by
    have h1 : ∀ σ : Equiv.Perm (Fin M),
        ((powersetCard j univ).filter fun T => T.map σ.toEmbedding ∈ F).card = F.card := by
      intro σ
      refine card_bij (fun T _ => T.map σ.toEmbedding) (fun T hT => (mem_filter.1 hT).2)
        (fun T _ T' _ h => map_injective _ h) fun U hU => ?_
      have hU' : (U.map σ.symm.toEmbedding).map σ.toEmbedding = U := by
        rw [map_map]
        have : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl _ := by
          ext x; simp
        rw [this, map_refl]
      refine ⟨U.map σ.symm.toEmbedding, mem_filter.2 ⟨mem_powersetCard.2
        ⟨subset_univ _, ?_⟩, by rwa [hU']⟩, hU'⟩
      rw [card_map]
      exact hF hU
    simp only [hc, card_filter]
    rw [sum_comm, Fintype.card, card_eq_sum_ones univ, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [one_mul, ← card_filter, h1]
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul] at htot
  exact htot

theorem exists_extremal {j s n : ℕ} (H₀ : Finset (Finset (Fin (j+1)))) (hH₀ : H₀.card = s + 1) :
    ∃ F : Finset (Finset (Fin n)), IsFree j H₀ F ∧ F.card = ex j H₀ n := by
  classical
  have hne : (univ.filter fun F : Finset (Finset (Fin n)) => IsFree j H₀ F).Nonempty := by
    refine ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [Set.Sized], fun h => ?_⟩⟩
    obtain ⟨f, hf⟩ := h
    obtain ⟨e, he⟩ := card_pos.1 (show 0 < H₀.card by omega)
    exact notMem_empty _ (hf e he)
  obtain ⟨F, hF, h⟩ := exists_mem_eq_sup _ hne card
  refine ⟨F, (mem_filter.1 hF).2, ?_⟩
  rw [ex, h]

/-- The density bound, in the form used for one slot set. -/
theorem density_bound {j s : ℕ} (hs : 2 ≤ s) (hj : s ≤ j) {H₀ : Finset (Finset (Fin (j+1)))}
    (hH₀ : (H₀ : Set (Finset (Fin (j+1)))).Sized j) (hk : H₀.card = s + 1) {t η : ℝ}
    (hjt : (j : ℝ) ≤ t) (hη : 100 * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 10) : ℝ) ≤ η) (hη1 : η ≤ 1) :
    (1 - η) * ((s : ℝ) / t) ≤ turanDensity j H₀ := by
  have h := (turanDensity_facets_bounds (r := j) (k := s + 1) (by omega) (by omega)
    hH₀ hk).1
  refine le_trans ?_ h
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have h1 : (s : ℝ) / t ≤ ((s + 1 : ℕ) : ℝ) / j := by
    refine div_le_div₀ (by positivity) ?_ hj0 hjt
    push_cast
    linarith
  rw [mul_comm]
  exact mul_le_mul h1 (by linarith) (by linarith) (by positivity)

/-- The averaged construction: a lower bound for the largest reciprocal sum. -/
theorem lower_construction (P : Set ℕ) {s N : ℕ} (hs : 2 ≤ s) {t η : ℝ} (ht : (s : ℝ) ≤ t)
    (hη : 100 * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 10) : ℝ) ≤ η) (hη1 : η ≤ 1) :
    (1 - η) * ((s : ℝ) / t) *
        (∑ n ∈ (Icc 1 N).filter (fun n => (X P N n : ℝ) ≤ t), 1 / (n : ℝ)) ≤
      mass P s N := by
  classical
  set Q := primesIn P N with hQ
  set U : Finset (Σ _ : ℕ, ℕ) := Q.sigma fun _ => range (N + 2) with hU
  set M := U.card with hM
  set e := U.equivFin with he
  set slots : ℕ → Finset (Σ _ : ℕ, ℕ) := fun n => Q.sigma fun p => range (n.factorization p)
    with hslots
  set code : ℕ → Finset (Fin M) := fun n => univ.filter fun i => (e.symm i).1 ∈ slots n
    with hcode
  have hcard : ∀ n, slots n ⊆ U → (code n).card = (slots n).card := by
    intro n hn
    refine card_bij (fun i _ => (e.symm i).1) (fun i hi => (mem_filter.1 hi).2)
      (fun a _ b _ h => e.symm.injective (Subtype.ext h)) fun z hz => ?_
    refine ⟨e ⟨z, hn hz⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩ <;> simp [hz]
  have hsub : ∀ n, (∀ p, n.factorization p < N + 2) → slots n ⊆ U := by
    intro n hn z hz
    rw [hslots, mem_sigma, mem_range] at hz
    exact mem_sigma.2 ⟨hz.1, mem_range.2 (hz.2.trans (hn _))⟩
  have hXcard : ∀ n, (slots n).card = X P N n := by
    intro n
    rw [hslots, card_sigma, X]
    exact sum_congr rfl fun p _ => card_range _
  have hsmall : ∀ a ∈ Icc 1 N, ∀ p, a.factorization p < N + 1 := by
    intro a ha p
    have := mem_Icc.1 ha
    have := Nat.factorization_lt p (show a ≠ 0 by omega)
    omega
  have hsubI : ∀ a ∈ Icc 1 N, slots a ⊆ U := fun a ha =>
    hsub a fun p => (hsmall a ha p).trans (Nat.lt_succ_self _)
  have hH : ∀ j, s ≤ j → ∃ H₀ : Finset (Finset (Fin (j+1))),
      (H₀ : Set (Finset (Fin (j+1)))).Sized j ∧ H₀.card = s + 1 := fun j hj =>
    exists_facets (by omega)
  choose H₀ hH₀s hH₀c using hH
  choose F hFfree hFcard using fun (j : ℕ) (hj : s ≤ j) =>
    exists_extremal (n := M) (H₀ j hj) (hH₀c j hj)
  set good : Equiv.Perm (Fin M) → ℕ → Prop := fun σ n =>
    X P N n < s ∨ ∃ h : s ≤ X P N n, (code n).map σ.toEmbedding ∈ F (X P N n) h with hgood
  set A : Equiv.Perm (Fin M) → Finset ℕ := fun σ => (Icc 1 N).filter (good σ) with hA
  have hadm : ∀ σ, Admissible P s N (A σ) := by
    intro σ
    refine ⟨filter_subset _ _, fun m => ?_⟩
    have hfin : {p | p ∈ m.primeFactors ∧ p ∈ P ∧ m / p ∈ A σ}.Finite :=
      m.primeFactors.finite_toSet.subset fun p hp => hp.1
    rw [Set.ncard_eq_toFinset_card _ hfin]
    set R := hfin.toFinset with hR
    have hmem : ∀ p ∈ R, p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ p ∈ P ∧ m / p ∈ A σ := by
      intro p hp
      rw [hR, hfin.mem_toFinset] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      obtain ⟨h4, h5, h6⟩ := Nat.mem_primeFactors.1 h1
      exact ⟨h4, h5, h6, h2, h3⟩
    have hdivle : ∀ p ∈ R, m / p ∈ Icc 1 N := fun p hp =>
      (mem_filter.1 (hmem p hp).2.2.2.2).1
    by_cases hbig : ∃ p ∈ R, N < p
    · obtain ⟨p, hp, hpN⟩ := hbig
      obtain ⟨hpp, hpm, hm0, -, -⟩ := hmem p hp
      have hsingle : R ⊆ {p} := by
        intro q hq
        rw [mem_singleton]
        by_contra hne
        obtain ⟨hqp, hqm, -, -, -⟩ := hmem q hq
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).2 (Ne.symm hne)
        have hpq : p * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd hpm hqm
        have h1 : p ∣ m / q := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
        have h2 := mem_Icc.1 (hdivle q hq)
        have := Nat.le_of_dvd (by omega) h1
        omega
      exact (card_le_card hsingle).trans (by simp; omega)
    push Not at hbig
    have hRQ : ∀ p ∈ R, p ∈ Q := fun p hp =>
      mem_primesIn.2 ⟨hbig p hp, (hmem p hp).1, (hmem p hp).2.2.2.1⟩
    rcases R.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · simp [h0]
    have hm0 : m ≠ 0 := (hmem p₀ hp₀).2.2.1
    have hfac : ∀ p ∈ R, ∀ q, (m / p).factorization q =
        m.factorization q - if q = p then 1 else 0 := by
      intro p hp q
      obtain ⟨hpp, hpm, -⟩ := hmem p hp
      rw [Nat.factorization_div hpm, Finsupp.tsub_apply, hpp.factorization,
        Finsupp.single_apply]
      by_cases h : q = p
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have hpos : ∀ p ∈ R, 1 ≤ m.factorization p := fun p hp =>
      ((hmem p hp).1.dvd_iff_one_le_factorization hm0).1 (hmem p hp).2.1
    have herase : ∀ p ∈ R, slots (m / p) =
        (slots m).erase ⟨p, m.factorization p - 1⟩ := by
      intro p hp
      ext ⟨q, i⟩
      simp only [hslots, mem_erase, mem_sigma, mem_range, ne_eq, Sigma.mk.injEq, heq_eq_eq,
        hfac p hp]
      by_cases h : q = p
      · subst h
        have := hpos q hp
        simp only [ite_true, true_and]
        constructor
        · rintro ⟨hq, hi⟩; exact ⟨by omega, hq, by omega⟩
        · rintro ⟨hi, hq, hi'⟩; exact ⟨hq, by omega⟩
      · simp [h]
    have hlast : ∀ p ∈ R, (⟨p, m.factorization p - 1⟩ : Σ _ : ℕ, ℕ) ∈ slots m := by
      intro p hp
      have := hpos p hp
      exact mem_sigma.2 ⟨hRQ p hp, mem_range.2 (by dsimp only; omega)⟩
    have hmU : slots m ⊆ U := by
      refine hsub m fun q => ?_
      have h1 := hfac p₀ hp₀ q
      have h2 := hsmall _ (hdivle p₀ hp₀) q
      split_ifs at h1 <;> omega
    set j := (slots m).card - 1 with hj
    have hmcard : (slots m).card = j + 1 := by
      have := card_pos.2 ⟨_, hlast p₀ hp₀⟩
      omega
    have hXdiv : ∀ p ∈ R, X P N (m / p) = j := by
      intro p hp
      rw [← hXcard, herase p hp, card_erase_of_mem (hlast p hp)]
    have hRslots : R.card ≤ (slots m).card := by
      refine card_le_card_of_injOn (fun p => ⟨p, m.factorization p - 1⟩)
        (fun p hp => hlast p hp) fun p _ q _ h => ?_
      exact congrArg Sigma.fst h
    by_cases hjs : j < s
    · omega
    push Not at hjs
    have hin : ∀ p ∈ R, (code (m / p)).map σ.toEmbedding ∈ F j hjs := by
      intro p hp
      have h := (mem_filter.1 (hmem p hp).2.2.2.2).2
      simp only [hgood, hXdiv p hp] at h
      rcases h with h | ⟨_, h⟩
      · omega
      · exact h
    have hfree := (not_contains_iff (hH₀s j hjs) (hH₀c j hjs) (hFfree j hjs).1).1
      (hFfree j hjs).2 ((code m).map σ.toEmbedding) (by rw [card_map, hcard m hmU, hmcard])
    refine Nat.le_of_lt_succ (lt_of_le_of_lt ?_ hfree)
    refine card_le_card_of_injOn (fun p => (code (m / p)).map σ.toEmbedding)
      (fun p hp => mem_filter.2 ⟨hin p hp, map_subset_map.2 fun i hi => ?_⟩) fun p hp q hq h => ?_
    · have h := (mem_filter.1 hi).2
      rw [herase p hp] at h
      exact mem_filter.2 ⟨mem_univ _, mem_of_mem_erase h⟩
    · by_contra hne
      have h' := map_injective _ h
      have hz : (⟨q, m.factorization q - 1⟩ : Σ _ : ℕ, ℕ) ∈ slots (m / p) := by
        rw [herase p hp]
        exact mem_erase.2 ⟨fun hc => hne (congrArg Sigma.fst hc).symm, hlast q hq⟩
      have hzU := hmU (hlast q hq)
      have : e ⟨_, hzU⟩ ∈ code (m / p) :=
        mem_filter.2 ⟨mem_univ _, by rw [e.symm_apply_apply]; exact hz⟩
      rw [h'] at this
      have h2 := (mem_filter.1 this).2
      rw [e.symm_apply_apply, herase q hq] at h2
      exact (mem_erase.1 h2).1 rfl
  set θ := (1 - η) * ((s : ℝ) / t) with hθ
  set Ω := Fintype.card (Equiv.Perm (Fin M)) with hΩ
  have hΩ0 : (0 : ℝ) < Ω := by exact_mod_cast Fintype.card_pos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have ht0 : 0 < t := lt_of_lt_of_le hs0 ht
  have hθ1 : θ ≤ 1 := by
    have h1 : (s : ℝ) / t ≤ 1 := (div_le_one ht0).2 ht
    have h2 : 0 ≤ η := le_trans (by positivity) hη
    calc θ ≤ 1 * 1 := mul_le_mul (by linarith) h1 (by positivity) zero_le_one
      _ = 1 := mul_one 1
  have hprob : ∀ n ∈ Icc 1 N, (X P N n : ℝ) ≤ t →
      θ * Ω ≤ (univ.filter fun σ => good σ n).card := by
    intro n hn hXt
    by_cases hXs : X P N n < s
    · have : (univ.filter fun σ => good σ n) = univ :=
        filter_true_of_mem fun σ _ => Or.inl hXs
      rw [this, card_univ, ← hΩ]
      exact mul_le_of_le_one_left hΩ0.le hθ1
    push Not at hXs
    set j := X P N n with hj
    have hcj : (code n).card = j := by rw [hcard n (hsubI n hn), hXcard]
    have hjM : j ≤ M := by
      have := card_le_univ (code n)
      rwa [hcj, Fintype.card_fin] at this
    have hfilter : (univ.filter fun σ => good σ n) =
        univ.filter fun σ : Equiv.Perm (Fin M) => (code n).map σ.toEmbedding ∈ F j hXs := by
      refine filter_congr fun σ _ => ?_
      constructor
      · rintro (h | ⟨_, h⟩)
        · omega
        · exact h
      · exact fun h => Or.inr ⟨hXs, h⟩
    have hdens : θ ≤ (F j hXs).card / (M.choose j : ℝ) := by
      refine (density_bound hs hXs (hH₀s j hXs) (hH₀c j hXs) hXt hη hη1).trans ?_
      rw [hFcard j hXs]
      exact turanDensity_le_div _ _ hjM
    have hch : (0 : ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos hjM
    have hcount := card_perm (hFfree j hXs).1 hcj
    rw [← hΩ] at hcount
    have hcount' : (M.choose j : ℝ) *
        (univ.filter fun σ : Equiv.Perm (Fin M) => (code n).map σ.toEmbedding ∈ F j hXs).card =
        Ω * (F j hXs).card := by exact_mod_cast hcount
    rw [hfilter]
    rw [le_div_iff₀ hch] at hdens
    refine le_of_mul_le_mul_left ?_ hch
    rw [hcount']
    have := mul_le_mul_of_nonneg_left hdens hΩ0.le
    linarith
  have havg : θ * Ω * (∑ n ∈ (Icc 1 N).filter (fun n => (X P N n : ℝ) ≤ t), 1 / (n : ℝ)) ≤
      Ω * mass P s N := by
    have h1 : ∑ σ : Equiv.Perm (Fin M), recipSum (A σ) =
        ∑ n ∈ Icc 1 N, ((univ.filter fun σ => good σ n).card : ℝ) * (1 / (n : ℝ)) := by
      simp only [recipSum, hA, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : ∑ σ : Equiv.Perm (Fin M), recipSum (A σ) ≤ Ω * mass P s N := by
      refine (sum_le_sum fun σ _ => recipSum_le_mass (hadm σ)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
    refine le_trans ?_ h2
    rw [h1, mul_sum]
    refine le_trans (sum_le_sum fun n hn => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n => (X P N n : ℝ) ≤ t) _)
        fun n _ _ => by positivity)
    obtain ⟨hn1, hn2⟩ := mem_filter.1 hn
    exact mul_le_mul_of_nonneg_right (hprob n hn1 hn2) (by positivity)
  refine le_of_mul_le_mul_left ?_ hΩ0
  refine le_trans (le_of_eq ?_) havg
  ring

/-! ### The asymptotic -/

/-- The conditions on `l = λ` used in both bounds. -/
theorem eventually_conditions (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℝ in atTop, 2 ≤ l ∧ Real.log l / 2 + Real.log 2 + 2 * C ≤ δ * l ∧
      1 / Real.sqrt l ≤ δ ∧ l ^ (-(1 / 3) : ℝ) ≤ δ ∧ 17 * l ^ (-(1 / 3) : ℝ) ≤ δ ∧
      l + C ≤ Real.exp (l - C) ∧ 1 / δ ≤ Real.exp (l - C) ∧
      2 * Real.sqrt l ≤ Real.exp (l - C) := by
  have hrpow : Tendsto (fun l : ℝ => l ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hlog : Tendsto (fun l : ℝ => Real.log l / l) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun l : ℝ => (Real.log 2 + 2 * C) / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hexp : ∀ᶠ l : ℝ in atTop, Real.exp C * (2 * l + |C|) ≤ Real.exp l := by
    have h := Real.tendsto_exp_div_pow_atTop 1
    filter_upwards [h.eventually_ge_atTop (Real.exp C * 3), eventually_ge_atTop |C|,
      eventually_gt_atTop (0 : ℝ)] with l h1 h2 h3
    rw [pow_one, le_div_iff₀ h3] at h1
    refine le_trans ?_ h1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos C).le
  have hsqrt : Tendsto (fun l : ℝ => 1 / Real.sqrt l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlog.eventually_le_const hδ,
    hinv.eventually_le_const (half_pos hδ), hsqrt.eventually_le_const hδ,
    hrpow.eventually_le_const hδ, hrpow.eventually_le_const (show 0 < δ / 17 by positivity),
    hexp, (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right atTop (-C)
      tendsto_id)).eventually_ge_atTop (1 / δ)] with l h1 h2 h3 h4 h5 h6 h7 h8
  have hl0 : 0 < l := by linarith
  have hE : 2 * l + |C| ≤ Real.exp (l - C) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos C), mul_comm]
    exact h7
  have hCa := le_abs_self C
  have hCb := abs_nonneg C
  refine ⟨h1, ?_, h4, h5, by linarith, by linarith, ?_, ?_⟩
  · rw [div_le_iff₀ hl0] at h2 h3
    linarith
  · simpa [sub_eq_add_neg] using h8
  · have h9 : Real.sqrt l ≤ l := by
      rw [Real.sqrt_le_left hl0.le]
      nlinarith
    linarith

/-- The two bounds with an explicit error parameter. -/
theorem bounds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ K : ℝ, ∀ (N s : ℕ) (P : Set ℕ), K ≤ s → K ≤ lam P N →
      (1 - δ) ^ 2 / (1 + δ) * (Real.log N * min 1 ((s : ℝ) / lam P N)) ≤ mass P s N ∧
      mass P s N ≤ (1 + 2 * δ) / (1 - δ) * (Real.log N * min 1 ((s : ℝ) / lam P N)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := HallTenenbaumMinimum.sum_inv_primes_bounds
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (eventually_conditions C hδ)
  have hpow : Tendsto (fun s : ℕ => 100 * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 10) : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using h.const_mul 100
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 (hpow.eventually_le_const hδ)
  refine ⟨max K₁ (max K₂ 2), fun N s P hsK hlK => ?_⟩
  set l := lam P N with hl
  obtain ⟨hl2, hllog, hlsqrt, hlr, hlv, hlexp, hldelta, hl2sqrt⟩ :=
    hK₁ l ((le_max_left _ _).trans hlK)
  have hK₂s : K₂ ≤ s := by
    have h : (K₂ : ℝ) ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hsK)
    exact_mod_cast h
  have hs2 : 2 ≤ s := by
    have h : (2 : ℝ) ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hsK)
    exact_mod_cast h
  have hηs := hK₂ s hK₂s
  have hl0 : 0 < l := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hN : 2 ≤ N := by
    by_contra h
    have : primesIn P N = ∅ := by
      refine subset_empty.1 ((primesIn_subset P N).trans ?_)
      rw [Icc_eq_empty (by omega)]
    rw [hl, lam, this, sum_empty] at hl0
    exact lt_irrefl _ hl0
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  set L := Real.log N with hL
  have hL0 : 0 < L := Real.log_pos hN1
  have hlLL : l ≤ Real.log L + C := by
    refine le_trans ?_ (hC N hN).2
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hexpL : Real.exp (l - C) ≤ L := by
    have := Real.exp_le_exp.2 (show l - C ≤ Real.log L by linarith)
    rwa [Real.exp_log hL0] at this
  have hlL : l ≤ L := by
    rcases le_total l L with h | h
    · exact h
    have := Real.log_le_sub_one_of_pos hL0
    linarith [hlexp]
  have hδL : 1 ≤ δ * L := by
    have := (div_le_iff₀ hδ).1 (hldelta.trans hexpL)
    linarith
  have hmin0 : 0 ≤ min 1 ((s : ℝ) / l) := le_min zero_le_one (by positivity)
  have hHL : L ≤ H N := by
    refine le_trans ?_ (log_le_H N)
    exact Real.log_le_log (by linarith) (by push_cast; linarith)
  have hHu : H N ≤ (1 + δ) * L := by
    have := H_le N
    rw [← hL] at this
    linarith
  constructor
  · set t := l ^ ((2 : ℝ) / 3) with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos hl0 _
    have h13 : t = l * l ^ (-(1 / 3) : ℝ) := by
      rw [ht]
      nth_rewrite 2 [← Real.rpow_one l]
      rw [← Real.rpow_add hl0]
      norm_num
    have htd : 11 * l + 6 ≤ δ * t ^ 2 := by
      have hsq : t ^ 2 = l * l ^ ((1 : ℝ) / 3) := by
        rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
        nth_rewrite 2 [← Real.rpow_one l]
        rw [← Real.rpow_add hl0]
        norm_num
      have hprod : l ^ (-(1 / 3) : ℝ) * l ^ ((1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hl0]
        norm_num
      have h1 : 17 ≤ δ * l ^ ((1 : ℝ) / 3) := by
        have h2 := mul_le_mul_of_nonneg_right hlv (Real.rpow_nonneg hl0.le ((1 : ℝ) / 3))
        rwa [mul_assoc, hprod, mul_one] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 hl0.le
      rw [hsq]
      linarith
    have htl : t ≤ δ * l := by
      rw [h13, mul_comm δ]
      exact mul_le_mul_of_nonneg_left hlr hl0.le
    have htyp := sum_typical P hN (hl ▸ hlL) ht0 (hl ▸ htd)
    rw [← hl] at htyp
    have hmain : (1 - δ) * (min 1 ((s : ℝ) / l) / (1 + δ)) * ((1 - δ) * H N) ≤
        mass P s N := by
      have hT0 : 0 ≤ (1 - δ) * H N := mul_nonneg (by linarith) (H_nonneg N)
      rcases le_total (s : ℝ) (l + t) with hcase | hcase
      · refine le_trans ?_ (lower_construction P hs2 hcase hηs (by linarith))
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by linarith)) htyp hT0
          (mul_nonneg (by linarith) (by positivity))
        rw [div_le_iff₀ (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h1 : min 1 ((s : ℝ) / l) ≤ (s : ℝ) / l := min_le_right _ _
        rw [le_div_iff₀ hl0] at h1
        have h2 := mul_le_mul_of_nonneg_left (show l + t ≤ (1 + δ) * l by linarith) hmin0
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + δ by linarith)
        linarith
      · refine le_trans ?_ (lower_construction P hs2 (le_refl (s : ℝ)) hηs (by linarith))
        rw [div_self hs0.ne', mul_one]
        refine mul_le_mul (mul_le_of_le_one_right (by linarith) ?_) ?_ hT0 (by linarith)
        · rw [div_le_one (by linarith)]
          exact (min_le_left _ _).trans (by linarith)
        · refine htyp.trans (sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
            fun _ _ _ => by positivity)
          rw [mem_filter] at hn ⊢
          exact ⟨hn.1, hn.2.trans hcase⟩
    refine le_trans ?_ hmain
    have h1 : (1 - δ) * L ≤ (1 - δ) * H N := mul_le_mul_of_nonneg_left hHL (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (1 - δ) * (min 1 ((s : ℝ) / l) / (1 + δ)) from
        mul_nonneg (by linarith) (div_nonneg hmin0 (by linarith)))
    refine le_trans (le_of_eq ?_) h2
    ring
  · have hd : 0 < 1 - δ := by linarith
    have hfac : 1 ≤ (1 + 2 * δ) / (1 - δ) := by
      rw [le_div_iff₀ hd]
      linarith
    rcases le_total 1 ((s : ℝ) / l) with hcase | hcase
    · rw [min_eq_left hcase, mul_one]
      refine (mass_le_H P s N).trans (hHu.trans (mul_le_mul_of_nonneg_right ?_ hL0.le))
      rw [le_div_iff₀ hd]
      nlinarith
    rw [min_eq_right hcase]
    have hsq0 : 0 < Real.sqrt l := Real.sqrt_pos.2 hl0
    set u := L / Real.sqrt l with hu
    have hu2 : 2 ≤ u := by
      rw [hu, le_div_iff₀ hsq0]
      exact hl2sqrt.trans hexpL
    set Y := ⌊Real.exp u⌋₊ with hY
    have hexp2 : 2 ≤ Real.exp u := by
      have := Real.add_one_le_exp u
      linarith
    have hY2 : 2 ≤ Y := Nat.le_floor (by exact_mod_cast hexp2)
    have hYle : (Y : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
    have hlogY : Real.log Y ≤ u := by
      have := Real.log_le_log hY0 hYle
      rwa [Real.log_exp] at this
    have hYlow : u / 2 ≤ Real.log Y := by
      have h1 : Real.exp u < Y + 1 := Nat.lt_floor_add_one _
      have h2 : Real.exp (u / 2) ≤ Y := by
        have h3 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
          rw [← Real.exp_add]; ring_nf
        have h4 : 2 ≤ Real.exp (u / 2) := by
          have h5 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 2 by linarith)
          nlinarith
        have h6 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (u / 2)).le
        linarith
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    have huL : u ≤ L := by
      rw [hu, div_le_iff₀ hsq0]
      have : 1 ≤ Real.sqrt l := Real.one_le_sqrt.2 (by linarith)
      exact le_mul_of_one_le_right hL0.le this
    have hYN : Y ≤ N := by
      have h1 : Real.exp u ≤ N := by
        have := Real.exp_le_exp.2 huL
        rwa [hL, Real.exp_log (by linarith)] at this
      exact_mod_cast hYle.trans h1
    have hlamY : (1 - δ) * l ≤ lam P Y := by
      have hsplit : lam P N - lam P Y ≤
          (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) - ∑ p ∈ Nat.primesLE Y, 1 / (p : ℝ) := by
        classical
        have hmono : Nat.primesLE Y ⊆ Nat.primesLE N := fun p hp => by
          rw [Nat.mem_primesLE] at hp ⊢
          exact ⟨hp.1.trans hYN, hp.2⟩
        have h1 : primesIn P Y ⊆ primesIn P N := fun p hp => by
          rw [mem_primesIn] at hp ⊢
          exact ⟨hp.1.trans hYN, hp.2⟩
        rw [lam, lam, ← sum_sdiff_eq_sub h1, ← sum_sdiff_eq_sub hmono]
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
        obtain ⟨h2, h3⟩ := mem_sdiff.1 hp
        rw [mem_primesIn] at h2 h3
        rw [mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
        exact ⟨⟨h2.1, h2.2.1⟩, fun h => h3 ⟨h.1, h.2, h2.2.2⟩⟩
      have hloglog : Real.log L - Real.log l / 2 - Real.log 2 ≤ Real.log (Real.log Y) := by
        have h1 := Real.log_le_log (by linarith : 0 < u / 2) hYlow
        rwa [Real.log_div (by linarith) two_ne_zero, hu,
          Real.log_div hL0.ne' hsq0.ne', Real.log_sqrt hl0.le] at h1
      have h1 := (hC N hN).2
      have h2 := (hC Y hY2).1
      rw [← hL] at h1
      rw [← hl] at hsplit
      linarith
    have hlamY0 : 0 < lam P Y := lt_of_lt_of_le (mul_pos hd hl0) hlamY
    have hHNY : H (N * Y) ≤ (1 + 2 * δ) * L := by
      have h1 := H_le (N * Y)
      push_cast at h1
      rw [Real.log_mul (by positivity) hY0.ne', ← hL] at h1
      have h2 : u ≤ δ * L := by
        have h3 := mul_le_mul_of_nonneg_left hlsqrt hL0.le
        rw [mul_one_div] at h3
        rw [hu, mul_comm δ]
        exact h3
      linarith
    refine mass_le fun A hA => ?_
    have h1 := recipSum_mul_le (Y := Y) hA
    have h2 : 0 ≤ recipSum A := sum_nonneg fun _ _ => by positivity
    have h3 : recipSum A * ((1 - δ) * l) ≤ s * ((1 + 2 * δ) * L) :=
      (mul_le_mul_of_nonneg_left hlamY h2).trans
        (h1.trans (mul_le_mul_of_nonneg_left hHNY hs0.le))
    have h4 : (1 + 2 * δ) / (1 - δ) * (L * ((s : ℝ) / l)) =
        s * ((1 + 2 * δ) * L) / ((1 - δ) * l) := by
      field_simp
    rw [h4, le_div_iff₀ (mul_pos hd hl0)]
    exact h3

/-- **Reciprocal mass with bounded prime multiplicities.** The largest reciprocal sum is
asymptotic to `log N * min 1 (s / λ)` as `s` and `λ` tend to infinity, with no condition on
their relative growth. -/
theorem mass_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (N s : ℕ) (P : Set ℕ), K ≤ s → K ≤ lam P N →
      (1 - ε) * (Real.log N * min 1 ((s : ℝ) / lam P N)) ≤ mass P s N ∧
      mass P s N ≤ (1 + ε) * (Real.log N * min 1 ((s : ℝ) / lam P N)) := by
  set δ := min (ε / 8) (1 / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨K, hK⟩ := bounds hδ0 (by linarith)
  refine ⟨max K 1, fun N s P hs hl => ?_⟩
  obtain ⟨h1, h2⟩ := hK N s P ((le_max_left _ _).trans hs) ((le_max_left _ _).trans hl)
  have hl0 : 0 < lam P N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hl)
  have h0 : 0 ≤ Real.log N * min 1 ((s : ℝ) / lam P N) :=
    mul_nonneg (Real.log_natCast_nonneg N) (le_min zero_le_one (by positivity))
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ h0) h1
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · refine h2.trans (mul_le_mul_of_nonneg_right ?_ h0)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem primesIn_univ (N : ℕ) : primesIn Set.univ N = Nat.primesLE N := by
  ext p
  rw [mem_primesIn, Nat.mem_primesLE]
  simp

/-- For all primes one may replace `λ` by `log log N`. -/
theorem mass_asymptotic_primes {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (N s : ℕ), K ≤ s → K ≤ Real.log (Real.log N) → 2 ≤ N →
      (1 - ε) * (Real.log N * min 1 ((s : ℝ) / Real.log (Real.log N))) ≤ mass Set.univ s N ∧
      mass Set.univ s N ≤
        (1 + ε) * (Real.log N * min 1 ((s : ℝ) / Real.log (Real.log N))) := by
  obtain ⟨C, hC0, hC⟩ := HallTenenbaumMinimum.sum_inv_primes_bounds
  set δ := min (ε / 4) (1 / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨K, hK⟩ := mass_asymptotic hδ0
  refine ⟨max (K + C) (max (C / δ + C) 1), fun N s hs hLL hN => ?_⟩
  set M := Real.log (Real.log N) with hM
  set l := lam Set.univ N with hl
  have hbounds := hC N hN
  rw [← primesIn_univ, ← lam, ← hl, ← hM] at hbounds
  have hKC : K + C ≤ M := (le_max_left _ _).trans hLL
  have hCδ : C / δ ≤ M := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hLL)
    linarith
  have hM1 : 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hLL)
  have hCM : C ≤ δ * M := by
    have := (div_le_iff₀ hδ0).1 hCδ
    linarith
  have hsK : K ≤ s := le_trans (by linarith [(le_max_left (K + C) (max (C / δ + C) 1))]) hs
  obtain ⟨h1, h2⟩ := hK N s Set.univ hsK (by rw [← hl]; linarith)
  rw [← hl] at h1 h2
  have hM0 : 0 < M := by linarith
  have hδM := mul_le_mul_of_nonneg_right hδ4 hM0.le
  have hl0 : 0 < l := by linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hL0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hup : min 1 ((s : ℝ) / l) ≤ (1 + 2 * δ) * min 1 ((s : ℝ) / M) := by
    rw [mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 1 + 2 * δ)]
    refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans ?_)
    rw [mul_div_assoc', div_le_div_iff₀ hl0 hM0]
    have h3 : M ≤ (1 + 2 * δ) * l := by
      have h4 := mul_le_mul_of_nonneg_left (show (1 - δ) * M ≤ l by linarith)
        (show 0 ≤ 1 + 2 * δ by linarith)
      have h5 : 0 ≤ δ * (1 - 2 * δ) * M :=
        mul_nonneg (mul_nonneg hδ0.le (by linarith)) hM0.le
      linarith
    have := mul_le_mul_of_nonneg_left h3 hs0
    linarith
  have hlow : (1 - δ) * min 1 ((s : ℝ) / M) ≤ min 1 ((s : ℝ) / l) := by
    refine le_min ?_ ?_
    · have := min_le_left (1 : ℝ) ((s : ℝ) / M)
      have h3 := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 - δ by linarith)
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ((s : ℝ) / M))
        (show 0 ≤ 1 - δ by linarith)
      refine h3.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ hM0 hl0]
      have h4 : (1 - δ) * l ≤ M := by
        have h5 := mul_le_mul_of_nonneg_left (show l ≤ (1 + δ) * M by linarith)
          (show 0 ≤ 1 - δ by linarith)
        have h6 : 0 ≤ δ * δ * M := mul_nonneg (mul_nonneg hδ0.le hδ0.le) hM0.le
        linarith
      have := mul_le_mul_of_nonneg_left h4 hs0
      linarith
  have hmin0 : 0 ≤ min 1 ((s : ℝ) / M) := le_min zero_le_one (div_nonneg hs0 hM0.le)
  have hbase := mul_nonneg hL0 hmin0
  constructor
  · refine le_trans ?_ h1
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hL0)
      (show 0 ≤ 1 - δ by linarith)
    refine le_trans ?_ h3
    have h4 : 1 - ε ≤ (1 - δ) * (1 - δ) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hbase
    linarith
  · refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup hL0)
      (show 0 ≤ 1 + δ by linarith)
    refine h3.trans ?_
    have h4 : (1 + δ) * (1 + 2 * δ) ≤ 1 + ε := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hbase
    linarith

end TuranPrimeMultiples
