import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Linarith

/-!
# The number `e` is transcendental

Hermite's theorem, deduced from the simultaneous approximations to exponentials that Mathlib
proves in the analytic part of the Lindemann–Weierstrass theorem.
-/

namespace HarmonicOvershoots

open Polynomial Filter Topology

/-- An integer polynomial with nonzero constant coefficient does not vanish at `e`. -/
lemma aeval_exp_one_ne_zero (p : ℤ[X]) (h0 : p.coeff 0 ≠ 0) : aeval (Real.exp 1) p ≠ 0 := by
  intro hp
  set d := p.natDegree with hd
  let f : ℤ[X] := ∏ k ∈ Finset.range d, (X - C ((k : ℤ) + 1))
  have hf0 : f.eval 0 ≠ 0 := by
    simp only [f, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun k _ => by omega
  have hfm : f.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hroot : ∀ k ∈ Finset.range d, ((k + 1 : ℕ) : ℂ) ∈ f.aroots ℂ := by
    intro k hk
    rw [mem_aroots]
    refine ⟨hfm.ne_zero, ?_⟩
    simp only [f, map_prod]
    apply Finset.prod_eq_zero hk
    simp
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  -- the sum of absolute values of the coefficients
  set M : ℝ := ∑ k ∈ Finset.range d, |(p.coeff (k + 1) : ℝ)| with hM
  have hlim : Tendsto (fun q : ℕ => M * (c ^ q / ((q - 1).factorial : ℝ))) atTop (𝓝 0) := by
    have h1 := (FloorSemiring.tendsto_pow_div_factorial_atTop (c : ℝ)).const_mul (M * c)
    rw [mul_zero] at h1
    rw [← tendsto_add_atTop_iff_nat 1]
    refine h1.congr fun q => ?_
    simp only [Nat.add_sub_cancel]
    ring
  have hev := (hlim.eventually (gt_mem_nhds one_pos)).and
    ((eventually_gt_atTop (f.eval 0).natAbs).and (eventually_gt_atTop (p.coeff 0).natAbs))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes N
  obtain ⟨h1, h2, h3⟩ := hN q hqN
  obtain ⟨n, hn, g, -, hg⟩ := hc q h2 hq
  have hp' : (p.coeff 0 : ℂ) + ∑ k ∈ Finset.range d,
      (p.coeff (k + 1) : ℂ) * Complex.exp ((k + 1 : ℕ) : ℂ) = 0 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hp
    rw [aeval_eq_sum_range, Finset.sum_range_succ'] at this
    push_cast at this
    rw [← this, add_comm]
    simp only [pow_zero, zsmul_eq_mul, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_nat_mul, mul_one]
  let I : ℤ := n * p.coeff 0 + q * ∑ k ∈ Finset.range d, p.coeff (k + 1) * g.eval ((k : ℤ) + 1)
  have hI0 : I ≠ 0 := by
    intro hI
    have : (q : ℤ) ∣ n * p.coeff 0 := by
      refine ⟨-∑ k ∈ Finset.range d, p.coeff (k + 1) * g.eval ((k : ℤ) + 1), ?_⟩
      simp only [I] at hI
      linear_combination hI
    rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd this with h | h
    · exact hn h
    · have := Nat.le_of_dvd (Int.natAbs_pos.2 h0) (Int.natCast_dvd.1 h)
      omega
  have hI1 : (1 : ℝ) ≤ ‖(I : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hI0
  have hIe : (I : ℂ) = -∑ k ∈ Finset.range d, (p.coeff (k + 1) : ℂ) *
      (n • Complex.exp ((k + 1 : ℕ) : ℂ) - q • aeval ((k + 1 : ℕ) : ℂ) g) := by
    have hae : ∀ k : ℕ, aeval ((k + 1 : ℕ) : ℂ) g = ((g.eval ((k : ℤ) + 1) : ℤ) : ℂ) := by
      intro k
      have := aeval_algebraMap_apply ℂ ((k : ℤ) + 1) g
      simpa using this
    simp only [hae, I, zsmul_eq_mul, nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    push_cast
    have e1 : ∑ k ∈ Finset.range d, (p.coeff (k + 1) : ℂ) * ((n : ℂ) * Complex.exp ((k : ℂ) + 1))
        = n * ∑ k ∈ Finset.range d, (p.coeff (k + 1) : ℂ) * Complex.exp ((k : ℂ) + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ k ∈ Finset.range d, (p.coeff (k + 1) : ℂ) *
        ((q : ℂ) * ((g.eval ((k : ℤ) + 1) : ℤ) : ℂ))
        = q * ∑ k ∈ Finset.range d, (p.coeff (k + 1) : ℂ) * ((g.eval ((k : ℤ) + 1) : ℤ) : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    push_cast at hp'
    rw [e1, e2]
    linear_combination (n : ℂ) * hp'
  have : ‖(I : ℂ)‖ ≤ M * (c ^ q / ((q - 1).factorial : ℝ)) := by
    rw [hIe, norm_neg, hM, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k hk => ?_
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (hg (hroot k hk)) (abs_nonneg _)
  linarith

/-- Hermite's theorem: `e` is transcendental. -/
theorem transcendental_exp_one : Transcendental ℚ (Real.exp 1) := by
  intro halg
  obtain ⟨p, hp0, hp⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 halg
  obtain ⟨g, hg, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  rw [hg, map_mul, C_0, sub_zero, map_pow, aeval_X] at hp
  rw [C_0, sub_zero, X_dvd_iff] at hnd
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero 1)) (aeval_exp_one_ne_zero g hnd) hp

end HarmonicOvershoots
