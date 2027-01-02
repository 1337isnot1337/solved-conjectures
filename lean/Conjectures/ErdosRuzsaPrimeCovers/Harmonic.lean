import Conjectures.ErdosRuzsaPrimeCovers.Prob
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The Selberg denominator with all primes

Estimate (8) of the written proof, in the form used: if `1 ≤ Y ≤ p`, then
`∑_{d < Y, d | ∏_{q<p} q} 1/φ(d) ≥ log Y`.  Every `n < Y` has all its prime factors below `p`,
and the integers with radical `d` contribute at most `1/φ(d)` to the harmonic sum.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The integers `n < M` with set of prime factors `S` contribute at most `1/φ(S)`. -/
theorem fiber_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (M : ℕ) :
    ∑ n ∈ (Ico 1 M).filter (fun n => n.primeFactors = S), 1 / (n : ℝ) ≤ 1 / phiS S := by
  classical
  set F := (Ico 1 M).filter (fun n => n.primeFactors = S)
  let φ : ℕ → (S → ℕ) := fun n i => n.factorization i
  have hprod : ∀ n ∈ F, 1 / (n : ℝ) = ∏ i : S, (1 / ((i : ℕ) : ℝ)) ^ (φ n i) := by
    intro n hn
    obtain ⟨hn1, hnS⟩ := mem_filter.1 hn
    have hn0 : n ≠ 0 := by rw [mem_Ico] at hn1; omega
    have e := Nat.prod_primeFactors_pow_factorization hn0
    rw [hnS] at e
    conv_lhs => rw [e]
    rw [prod_coe_sort S (fun i => (1 / (i : ℝ)) ^ (n.factorization i))]
    push_cast
    rw [one_div, ← prod_inv_distrib]
    apply prod_congr rfl; intro i _
    rw [one_div, inv_pow]
  have hinj : Set.InjOn φ F := by
    intro n hn m hm h
    obtain ⟨hn1, hnS⟩ := mem_filter.1 hn
    obtain ⟨hm1, hmS⟩ := mem_filter.1 hm
    have hn0 : n ≠ 0 := by rw [mem_Ico] at hn1; omega
    have hm0 : m ≠ 0 := by rw [mem_Ico] at hm1; omega
    apply Nat.eq_of_factorization_eq hn0 hm0
    intro p
    by_cases hp : p ∈ S
    · exact congrFun h ⟨p, hp⟩
    · have h1 : p ∉ n.primeFactors := hnS ▸ hp
      have h2 : p ∉ m.primeFactors := hmS ▸ hp
      rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization]),
        Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])]
  have himg : F.image φ ⊆ Fintype.piFinset (fun _ : S => Ico 1 M) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    obtain ⟨hn1, hnS⟩ := mem_filter.1 hn
    have hn0 : n ≠ 0 := by rw [mem_Ico] at hn1; omega
    rw [Fintype.mem_piFinset]
    intro i
    have hi : (i : ℕ) ∈ n.primeFactors := hnS ▸ i.2
    rw [mem_Ico]
    refine ⟨?_, lt_of_lt_of_le (Nat.factorization_lt _ hn0) (by rw [mem_Ico] at hn1; omega)⟩
    have := Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization] : (i : ℕ) ∈
      n.factorization.support)
    exact Nat.one_le_iff_ne_zero.2 this
  calc ∑ n ∈ F, 1 / (n : ℝ)
      = ∑ n ∈ F, ∏ i : S, (1 / ((i : ℕ) : ℝ)) ^ (φ n i) := sum_congr rfl hprod
    _ = ∑ x ∈ F.image φ, ∏ i : S, (1 / ((i : ℕ) : ℝ)) ^ (x i) :=
        (sum_image (f := fun x : S → ℕ => ∏ i : S, (1 / ((i : ℕ) : ℝ)) ^ (x i)) hinj).symm
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : S => Ico 1 M), ∏ i : S, (1 / ((i : ℕ) : ℝ)) ^ (x i) := by
        apply sum_le_sum_of_subset_of_nonneg himg
        intro x _ _
        exact prod_nonneg fun i _ => pow_nonneg (by positivity) _
    _ = ∏ i : S, ∑ e ∈ Ico 1 M, (1 / ((i : ℕ) : ℝ)) ^ e :=
        (prod_univ_sum (fun _ : S => Ico 1 M) (fun i e => (1 / ((i : ℕ) : ℝ)) ^ e)).symm
    _ ≤ ∏ i : S, (1 / (((i : ℕ) : ℝ) - 1)) := by
        apply prod_le_prod₀
        · intro i _; exact sum_nonneg fun e _ => pow_nonneg (by positivity) _
        · intro i _
          have hi : (1 : ℝ) < (i : ℕ) := by exact_mod_cast (hS i i.2).one_lt
          have h0 : (0 : ℝ) ≤ 1 / ((i : ℕ) : ℝ) := by positivity
          have h1 : 1 / ((i : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hi
          refine le_trans (geom_sum_Ico_le_of_lt_one h0 h1) (le_of_eq ?_)
          field_simp
    _ = 1 / phiS S := by
        rw [prod_coe_sort S (fun i => 1 / ((i : ℝ) - 1))]
        unfold phiS
        rw [one_div, ← prod_inv_distrib]
        simp only [one_div]

/-- `log M ≤ ∑_{1 ≤ n < M} 1/n`. -/
theorem log_le_harmonic_Ico {M : ℕ} (hM : 1 ≤ M) :
    Real.log M ≤ ∑ n ∈ Ico 1 M, 1 / (n : ℝ) := by
  have h := log_add_one_le_harmonic (M - 1)
  rw [Nat.sub_add_cancel hM] at h
  refine le_trans h (le_of_eq ?_)
  unfold harmonic
  push_cast
  rw [sum_Ico_eq_sum_range]
  apply sum_congr rfl; intro i _
  rw [one_div]; push_cast; ring_nf

/-- **Estimate (8)**, lower bound: for `1 ≤ Y ≤ p`,
`G(primes below p, Y) = ∑_{d < Y} μ²(d)/φ(d) ≥ log Y`. -/
theorem log_le_Gsum_all {p : ℕ} {Y : ℝ} (hY : 1 ≤ Y) (hYp : Y ≤ p) :
    Real.log Y ≤ Gsum (Nat.primesBelow p) Y := by
  classical
  set M := ⌈Y⌉₊
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by
    intro h; have := Nat.le_ceil Y; rw [show ⌈Y⌉₊ = 0 from h] at this; norm_num at this; linarith)
  have hlog : Real.log Y ≤ Real.log M := Real.log_le_log (by linarith) (Nat.le_ceil Y)
  refine le_trans hlog (le_trans (log_le_harmonic_Ico hM1) ?_)
  have hQ : ∀ q ∈ Nat.primesBelow p, q.Prime := fun q hq => Nat.prime_of_mem_primesBelow hq
  have hmaps : ∀ n ∈ Ico 1 M, n.primeFactors ∈ Dset (Nat.primesBelow p) Y := by
    intro n hn
    rw [mem_Ico] at hn
    have hnY : (n : ℝ) < Y := by
      have := Nat.lt_ceil.1 hn.2
      exact this
    have hn0 : n ≠ 0 := by omega
    rw [Dset, mem_filter, mem_powerset]
    constructor
    · intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqn : q ≤ n := Nat.le_of_mem_primeFactors hq
      have : (q : ℝ) < p := by
        have : (q : ℝ) ≤ n := by exact_mod_cast hqn
        linarith
      exact Nat.mem_primesBelow.2 ⟨by exact_mod_cast this, hqp⟩
    · have hd : ∏ q ∈ n.primeFactors, q ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
      unfold dS
      have : ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) ≤ n := by exact_mod_cast hd
      push_cast at this
      linarith
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold Gsum
  apply sum_le_sum; intro S hS
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => hQ q (mem_powerset.1 (mem_filter.1 hS).1 hq)
  exact fiber_le S hSp M

end ErdosRuzsaPrimeCovers
