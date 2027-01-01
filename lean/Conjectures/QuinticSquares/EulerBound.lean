import Conjectures.QuinticSquares.GoodPrimes

/-!
# Two bounded `L`-series cannot both be trivial on the good primes
-/

namespace QuinticSquares

open NumberField Filter Topology nonZeroDivisors Module

variable {K : Type*} [Field K] [NumberField K]

/-- If `ψ₁` and `ψ₂` are completely multiplicative functions on ideals, both equal to one at the
good primes and opposite at the other odd primes, then their series are not both bounded near
`s = 1`. -/
theorem not_both_bounded (ψ₁ ψ₂ : (Ideal (𝓞 K))⁰ →* ℝ) (h₁ : ∀ I, |ψ₁ I| ≤ 1)
    (h₂ : ∀ I, |ψ₂ I| ≤ 1) (hgood : ∀ p, IsGood p → ψ₁ p = 1 ∧ ψ₂ p = 1)
    (hbad : ∀ p : (Ideal (𝓞 K))⁰, Prime (p : Ideal (𝓞 K)) → (2 : 𝓞 K) ∉ (p : Ideal (𝓞 K)) →
      ¬ IsGood p → ψ₂ p = -ψ₁ p)
    {B₁ B₂ : ℝ} (hB₁ : ∀ s, 1 < s → s ≤ 2 → |idealL ψ₁ s| ≤ B₁)
    (hB₂ : ∀ s, 1 < s → s ≤ 2 → |idealL ψ₂ s| ≤ B₂) : False := by
  classical
  let x : ℝ → primes K → ℝ := fun s p ↦ nrm (p : (Ideal (𝓞 K))⁰) ^ (-s)
  have hpos : ∀ p : primes K, 0 < nrm (p : (Ideal (𝓞 K))⁰) := fun p ↦ by
    have := two_le_nrm p.2; linarith
  have hx0 : ∀ s p, 0 ≤ x s p := fun s p ↦ Real.rpow_nonneg (hpos p).le _
  have hx1 : ∀ s, 1 < s → ∀ p, x s p ≤ 1 := fun s hs p ↦
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_nrm _) (by linarith)
  let e : primes K → ℝ := fun p ↦ if (2 : 𝓞 K) ∈ (p : Ideal (𝓞 K)) then 2 else 0
  let g : ℝ → primes K → ℝ := fun s p ↦ if IsGood (p : (Ideal (𝓞 K))⁰) then x s p else 0
  have hsum₃ : Summable fun p : primes K ↦ x 2 p :=
    (summable_nrm K one_lt_two).comp_injective Subtype.val_injective
  let C : ℝ := 2 * (finite_even (K := K)).toFinset.card + ∑' p, x 2 p
  -- each pair of Euler factors
  have hfac : ∀ s, 1 < s → ∀ p : primes K,
      |(1 - ψ₁ p * x s p) * (1 - ψ₂ p * x s p)| ≤
        Real.exp (-(2 * g s p) + e p + x 2 p) := by
    intro s hs p
    have hx2 := hx0 2 p
    have a0 := hx0 s p
    have a1 := hx1 s hs p
    by_cases hg : IsGood (p : (Ideal (𝓞 K))⁰)
    · have e1 : g s p = x s p := ite_eq_left hg
      have e2 : e p = 0 := ite_eq_right hg.odd
      rw [(hgood p hg).1, (hgood p hg).2, e1, e2, one_mul,
        abs_of_nonneg (mul_self_nonneg _)]
      calc (1 - x s p) * (1 - x s p) ≤ Real.exp (-x s p) * Real.exp (-x s p) := by
            have := Real.one_sub_le_exp_neg (x s p)
            exact mul_le_mul this this (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-(2 * x s p)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    · have e1 : g s p = 0 := ite_eq_right hg
      by_cases ho : (2 : 𝓞 K) ∈ (p : Ideal (𝓞 K))
      · have e2 : e p = 2 := ite_eq_left ho
        rw [e1, e2, abs_mul]
        have b : ∀ c : ℝ, |c| ≤ 1 → |1 - c * x s p| ≤ Real.exp 1 := by
          intro c hc
          have h3 : |c * x s p| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg a0]; exact (mul_le_of_le_one_left a0 hc).trans a1
          have h4 := Real.add_one_le_exp (1 : ℝ)
          have h5 := abs_le.1 h3
          rw [abs_le]; constructor <;> linarith
        calc _ ≤ Real.exp 1 * Real.exp 1 :=
              mul_le_mul (b _ (h₁ _)) (b _ (h₂ _)) (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      · have e2 : e p = 0 := ite_eq_right ho
        rw [e1, e2, hbad p p.2 ho hg]
        have h3 : (ψ₁ p * x s p) ^ 2 ≤ x 2 p := by
          have h4 : ψ₁ p ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h₁ _)
          have h5 : x s p ^ 2 ≤ x 2 p := by
            simp only [x]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos p).le]
            exact Real.rpow_le_rpow_of_exponent_le (one_le_nrm _) (by push_cast; linarith)
          rw [mul_pow]
          calc _ ≤ 1 * x s p ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact h5
        have h6 : (1 - ψ₁ p * x s p) * (1 - -ψ₁ p * x s p) = 1 - (ψ₁ p * x s p) ^ 2 := by ring
        rw [h6]
        have h7 := Real.add_one_le_exp (x 2 p)
        have h8 : x 2 p ≤ 1 := hx1 2 one_lt_two p
        have h9 := sq_nonneg (ψ₁ p * x s p)
        rw [show -(2 * (0 : ℝ)) + 0 + x 2 p = x 2 p by ring, abs_le]
        constructor <;> linarith
  have hB1 : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 2 one_lt_two le_rfl)
  have hB2 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 2 one_lt_two le_rfl)
  have key : ∀ s, 1 < s → s ≤ 2 → ∀ S₀ : Finset (primes K),
      (∀ p ∈ S₀, IsGood (p : (Ideal (𝓞 K))⁰)) →
      Real.exp (2 * ∑ p ∈ S₀, x s p) ≤ B₁ * B₂ * Real.exp C := by
    intro s hs hs2 S₀ hS₀
    have t := (euler_ideal ψ₁ h₁ hs).mul (euler_ideal ψ₂ h₂ hs)
    rw [one_mul] at t
    have t' := t.abs
    rw [abs_one] at t'
    have hle : 1 ≤ B₁ * B₂ * Real.exp (C - 2 * ∑ p ∈ S₀, x s p) := by
      refine le_of_tendsto t' ?_
      filter_upwards [eventually_ge_atTop S₀] with S hS
      have e1 : idealL ψ₁ s * (∏ p ∈ S, (1 - ψ₁ p * nrm (p : (Ideal (𝓞 K))⁰) ^ (-s))) *
          (idealL ψ₂ s * ∏ p ∈ S, (1 - ψ₂ p * nrm (p : (Ideal (𝓞 K))⁰) ^ (-s))) =
          (idealL ψ₁ s * idealL ψ₂ s) *
            ∏ p ∈ S, ((1 - ψ₁ p * x s p) * (1 - ψ₂ p * x s p)) := by
        rw [Finset.prod_mul_distrib]; ring
      rw [e1, abs_mul, abs_mul, Finset.abs_prod]
      refine mul_le_mul (mul_le_mul (hB₁ s hs hs2) (hB₂ s hs hs2) (abs_nonneg _) hB1) ?_
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hB1 hB2)
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p _ ↦ hfac s hs p).trans ?_
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
      have b1 : ∑ p ∈ S₀, x s p ≤ ∑ p ∈ S, g s p := by
        calc ∑ p ∈ S₀, x s p = ∑ p ∈ S₀, g s p :=
              Finset.sum_congr rfl fun p hp ↦ (ite_eq_left (hS₀ p hp)).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS fun p _ _ ↦ by
              simp only [g]; split_ifs
              · exact hx0 s p
              · exact le_rfl
      have b2 : ∑ p ∈ S, e p ≤ 2 * (finite_even (K := K)).toFinset.card := by
        simp only [e]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ two_pos.le
        exact_mod_cast Finset.card_le_card fun p hp ↦ by
          simpa using (Finset.mem_filter.1 hp).2
      have b3 : ∑ p ∈ S, x 2 p ≤ ∑' p, x 2 p := hsum₃.sum_le_tsum S fun p _ ↦ hx0 2 p
      simp only [C]; linarith
    have h3 : Real.exp (C - 2 * ∑ p ∈ S₀, x s p) =
        Real.exp C / Real.exp (2 * ∑ p ∈ S₀, x s p) := Real.exp_sub _ _
    rw [h3, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), one_mul] at hle
    exact hle
  refine good_diverges K (B₁ * B₂ * Real.exp C) fun S₀ hS₀ ↦ ?_
  have lim : Tendsto (fun s : ℝ ↦ ∑ p ∈ S₀, x s p) (𝓝[>] 1)
      (𝓝 (∑ p ∈ S₀, (nrm (p : (Ideal (𝓞 K))⁰))⁻¹)) := by
    refine tendsto_finsetSum _ fun p _ ↦ ?_
    have h1 : Continuous fun s : ℝ ↦ x s p :=
      Real.continuous_const_rpow (hpos p).ne' |>.comp continuous_neg
    have h2 := (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa [x, Real.rpow_neg_one] using h2
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (one_lt_two (α := ℝ))] with s hs
  have h1 := key s hs.1 hs.2.le S₀ hS₀
  have h2 := Real.add_one_le_exp (2 * ∑ p ∈ S₀, x s p)
  have h3 : 0 ≤ ∑ p ∈ S₀, x s p := Finset.sum_nonneg fun p _ ↦ hx0 s p
  linarith

end QuinticSquares
