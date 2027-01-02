import Conjectures.ErdosBarrierHeights.SecondMoment

/-!
# Inequality (6) in full

The sieve parameters are chosen before `ξ`, and the starting point in `X` may depend on `ξ`.
-/

namespace ErdosBarrierHeights

open Filter Finset
open HallTenenbaumMinimum (pool mem_pool sum_inv_pool_bounds sum_log_pool_le)
open scoped Topology

/-- Numerical bookkeeping for the relative errors. -/
theorem error_bounds {η x y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 8) (hx : x ≤ η) (hy : y ≤ η) :
    1 - 8 * η ≤ (1 - η) * ((1 - η) * (Real.exp (-x) * (1 - y))) - η ∧
      (1 + η) * Real.exp x + η ≤ 1 + 8 * η := by
  have h1 : 1 - η ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  have h2 : Real.exp x ≤ 1 + 2 * η := by
    have h3 := Real.add_one_le_exp (-x)
    have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h5 := Real.exp_pos x
    nlinarith
  constructor
  · have h6 : (1 - η) * (1 - η) ≤ Real.exp (-x) * (1 - y) := by
      apply mul_le_mul h1 (by linarith) (by linarith) (Real.exp_pos _).le
    have h7 : (1 - η) * ((1 - η) * ((1 - η) * (1 - η))) ≤
        (1 - η) * ((1 - η) * (Real.exp (-x) * (1 - y))) := by
      have : 0 ≤ 1 - η := by linarith
      gcongr
    have h8 : 1 - 4 * η ≤ (1 - η) * ((1 - η) * ((1 - η) * (1 - η))) := by
      nlinarith [sq_nonneg η, sq_nonneg (η * (1 - η)), mul_nonneg hη.le hη.le,
        sq_nonneg (1 - η)]
    linarith
  · nlinarith

section

variable {P : Finset ℕ} {η α Q v lam q : ℝ} {P₀ E z N X t : ℕ}

theorem mean_ge (hE : SharpBound η E) (hη0 : 0 < η) (hη1 : η ≤ 1 / 8) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP₀ : 5 ≤ P₀) (hPP : ∀ p ∈ P, P₀ < p) (hQ1 : 1 < Q) (hα : 0 < α)
    (ht1 : 1 ≤ t) (hlam : ∑ p ∈ P, 1 / (p : ℝ) = lam) (hlam1 : 1 ≤ lam)
    (htα : (t : ℝ) ≤ 2 * α * lam) (hq : q = Real.exp (-lam) * (lam ^ t / t.factorial))
    (hv : (∑ p ∈ P, Real.log p / p) / Real.log Q ≤ v) (hy : 2 * α ^ 2 / P₀ + 2 * α * v ≤ η)
    (hx : 1 / (P₀ : ℝ) ≤ η) (hNX : N ≤ X) (hNη : (N : ℝ) ≤ η * X)
    (herr : Q * (z : ℝ) ^ E ≤ η * (q * X)) :
    (1 - 8 * η) * (N * q) * X ≤ ∑ n ∈ Ioc N X, ∑ h ∈ Icc 1 N, success P t Q h n := by
  have hPr : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.1 (hPz hp)).2
  have hP4 : ∀ p ∈ P, 2 * 2 < p := fun p hp => by have := hPP p hp; omega
  have hP₀1 : 1 ≤ P₀ := by omega
  have h1 := avoid_all_ge hPr hP₀1 hPP
  have h2 := goodSets_sum_ge hPr hP₀1 hPP hQ1 hα ht1 (by rw [hlam]; linarith) (hlam ▸ htα) hv
  rw [hlam] at h1 h2
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hfm := first_moment_ge (t := t) (Q := Q) hE (by linarith) hz hPz hP4 hNX (by linarith)
  refine le_trans ?_ hfm
  have hnum := (error_bounds hη0 hη1 hx hy).1
  have hprod : Real.exp (-(1 / (P₀ : ℝ))) * (1 - (2 * α ^ 2 / P₀ + 2 * α * v)) * q ≤
      (∏ p ∈ P, (1 - 1 / (p : ℝ))) * ∑ B ∈ goodSets P t Q, ∏ p ∈ B, 1 / (p : ℝ) := by
    calc _ = Real.exp (-lam - 1 / P₀) *
          ((1 - 2 * α ^ 2 / P₀ - 2 * α * v) * (lam ^ t / t.factorial)) := by
          rw [hq, show -lam - 1 / (P₀ : ℝ) = -(1 / (P₀ : ℝ)) + -lam by ring, Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul h1 h2 (mul_nonneg (by linarith) (by positivity)) ?_
          exact (Real.exp_pos _).le.trans h1
  have hXN : (1 - η) * X ≤ (X : ℝ) - N := by linarith
  have h7 : 0 ≤ 1 - η := by linarith
  have h8 : 0 ≤ Real.exp (-(1 / (P₀ : ℝ))) * (1 - (2 * α ^ 2 / P₀ + 2 * α * v)) * q :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) hq0
  have h9 : 0 ≤ (X : ℝ) - N := le_trans (by positivity) hXN
  calc (1 - 8 * η) * (N * q) * X = (1 - 8 * η) * (N * q * X) := by ring
    _ ≤ ((1 - η) * ((1 - η) * (Real.exp (-(1 / (P₀ : ℝ))) *
        (1 - (2 * α ^ 2 / P₀ + 2 * α * v)))) - η) * (N * q * X) := by gcongr
    _ = N * ((1 - η) * (((1 - η) * X) * (Real.exp (-(1 / (P₀ : ℝ))) *
        (1 - (2 * α ^ 2 / P₀ + 2 * α * v)) * q)) - η * (q * X)) := by ring
    _ ≤ _ := by gcongr

theorem mean_le (hE : SharpBound η E) (hη0 : 0 < η) (hη1 : η ≤ 1 / 8) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP₀ : 5 ≤ P₀) (hPP : ∀ p ∈ P, P₀ < p) (hQ0 : 0 ≤ Q)
    (hlam : ∑ p ∈ P, 1 / (p : ℝ) = lam) (hlam1 : 1 ≤ lam)
    (htα : (t : ℝ) ≤ 2 * α * lam) (hq : q = Real.exp (-lam) * (lam ^ t / t.factorial))
    (hx : 8 * α / P₀ ≤ η) (hNX : N ≤ X) (herr : Q * (z : ℝ) ^ E ≤ η * (q * X)) :
    ∑ n ∈ Ioc N X, ∑ h ∈ Icc 1 N, success P t Q h n ≤ (1 + 8 * η) * (N * q) * X := by
  have hP4 : ∀ p ∈ P, 2 * 2 < p := fun p hp => by have := hPP p hp; omega
  have hA := sum_inv_sub_two_le hP4 (by omega) hPP
  have hfm := first_moment_le (t := t) (Q := Q) hE hη0.le hz hPz hP4 hNX hQ0 hA
  rw [hlam] at hfm
  have hmass := pow_mass_le hlam1 (show (0 : ℝ) ≤ 4 / P₀ by positivity) htα
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hnum := (error_bounds (x := 2 * α * (4 / P₀)) (y := 0) hη0 hη1
    (by rwa [show 2 * α * (4 / (P₀ : ℝ)) = 8 * α / P₀ by ring]) hη0.le).2
  calc _ ≤ N * ((1 + η) * (X * (Real.exp (-lam) * (lam ^ t / t.factorial *
        Real.exp (2 * α * (4 / P₀))))) + η * (q * X)) := by refine hfm.trans ?_; gcongr
    _ = ((1 + η) * Real.exp (2 * α * (4 / P₀)) + η) * (N * q * X) := by rw [hq]; ring
    _ ≤ (1 + 8 * η) * (N * q * X) := by gcongr
    _ = _ := by ring

theorem pair_mean_le (hE : SharpBound η E) (hη0 : 0 < η) (hη1 : η ≤ 1 / 8) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP₀ : 5 ≤ P₀) (hPP : ∀ p ∈ P, P₀ < p) (hQ0 : 0 ≤ Q) (hα : 0 < α)
    (hlam : ∑ p ∈ P, 1 / (p : ℝ) = lam) (hlam1 : 1 ≤ lam)
    (htα : (t : ℝ) ≤ 2 * α * lam) (hq : q = Real.exp (-lam) * (lam ^ t / t.factorial))
    (hx : (16 * α + (1 + 8 * α ^ 2) * Real.exp (1 + 8 * α ^ 2)) / P₀ ≤ η) (hNX : N ≤ X)
    (herr : Q ^ 2 * (z : ℝ) ^ E ≤ η * (q ^ 2 * X)) :
    ∑ u ∈ ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun u => u.1 ≠ u.2), ∑ n ∈ Ioc N X,
      success P t Q u.1 n * success P t Q u.2 n ≤ (1 + 8 * η) * (N * q) ^ 2 * X := by
  have hP4 : ∀ p ∈ P, 2 * 2 < p := fun p hp => by have := hPP p hp; omega
  have hA := sum_inv_sub_two_le hP4 (by omega) hPP
  rw [hlam] at hA
  have hmass := pow_mass_le hlam1 (show (0 : ℝ) ≤ 4 / P₀ by positivity) htα
  have hA0 : 0 < lam + 4 / P₀ := by positivity
  have hcc : 1 + 2 * ((t : ℝ) / (lam + 4 / P₀)) ^ 2 ≤ 1 + 8 * α ^ 2 := by
    have h1 : (t : ℝ) / (lam + 4 / P₀) ≤ 2 * α := by
      rw [div_le_iff₀ hA0]
      refine htα.trans ?_
      gcongr
      linarith [show (0 : ℝ) ≤ 4 / P₀ by positivity]
    have h2 : ((t : ℝ) / (lam + 4 / P₀)) ^ 2 ≤ (2 * α) ^ 2 := by gcongr
    linarith [show (2 * α) ^ 2 = 4 * α ^ 2 by ring]
  have hsm := off_diagonal_le (t := t) (Q := Q) hE hη0.le hz hPz hP4 hNX hQ0 hA0 hA hcc
    (by omega) hPP
  rw [hlam] at hsm
  set c := 1 + 8 * α ^ 2
  have hnum := (error_bounds (y := 0) hη0 hη1 hx hη0.le).2
  have hm2 : ((lam + 4 / P₀) ^ t / t.factorial) ^ 2 ≤
      (lam ^ t / t.factorial * Real.exp (2 * α * (4 / P₀))) ^ 2 := by gcongr
  have he2 : Real.exp (-(2 * lam)) = Real.exp (-lam) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he3 : Real.exp ((16 * α + c * Real.exp c) / P₀) =
      Real.exp (2 * α * (4 / P₀)) ^ 2 * Real.exp (c * Real.exp c / P₀) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  calc _ ≤ (N : ℝ) ^ 2 * ((1 + η) * (X * (Real.exp (-(2 * lam)) *
        (lam ^ t / t.factorial * Real.exp (2 * α * (4 / P₀))) ^ 2)) *
        Real.exp (c * Real.exp c / P₀) + η * (q ^ 2 * X)) := by refine hsm.trans ?_; gcongr
    _ = ((1 + η) * Real.exp ((16 * α + c * Real.exp c) / P₀) + η) * ((N * q) ^ 2 * X) := by
        rw [hq, he2, he3]; ring
    _ ≤ (1 + 8 * η) * ((N * q) ^ 2 * X) := by gcongr
    _ = _ := by ring

/-- The additive sieve errors are negligible at the scale `T`. -/
theorem additive_errors {ξ T c₂ W Z : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hX : 0 < (X : ℝ))
    (hξ : 0 < ξ) (hT : 0 < T) (hN1 : (1 : ℝ) ≤ N) (hN : (N : ℝ) ≤ ξ * T) (hc₂ : 0 < c₂)
    (hq : c₂ ≤ N * q) (hq0 : 0 ≤ q) (hW : 1 ≤ W) (hZ : 0 ≤ Z) (hQ1 : 1 ≤ Q) (hQZ : Q ^ 2 * Z ≤ W)
    (hsmall : ξ ^ 2 * (1 + 1 / c₂ + 1 / c₂ ^ 2) / η * T ^ 2 * W ≤ X) :
    (N : ℝ) ≤ η * X ∧ N ≤ X ∧ Q * Z ≤ η * (q * X) ∧ Q ^ 2 * Z ≤ η * (q ^ 2 * X) := by
  have hcc : 0 < 1 / c₂ := by positivity
  have hcc2 : 0 < 1 / c₂ ^ 2 := by positivity
  have hsm : ∀ K' : ℝ, K' ≤ (1 + 1 / c₂ + 1 / c₂ ^ 2) * N ^ 2 → K' * W ≤ η * X := by
    intro K' hK'
    have h1 : (N : ℝ) ^ 2 ≤ ξ ^ 2 * T ^ 2 := by rw [← mul_pow]; gcongr
    calc K' * W ≤ ((1 + 1 / c₂ + 1 / c₂ ^ 2) * (ξ ^ 2 * T ^ 2)) * W := by
          gcongr; exact hK'.trans (by gcongr)
      _ = η * (ξ ^ 2 * (1 + 1 / c₂ + 1 / c₂ ^ 2) / η * T ^ 2 * W) := by field_simp
      _ ≤ _ := by gcongr
  have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith
  have hqinv : 1 ≤ N * q / c₂ := (one_le_div hc₂).2 hq
  have hW0 : 0 < W := by linarith
  have hNη : (N : ℝ) ≤ η * X := by
    refine (le_mul_of_one_le_right (by linarith) hW).trans (hsm N ?_)
    calc (N : ℝ) ≤ 1 * N ^ 2 := by linarith
      _ ≤ _ := by gcongr; linarith
  have hQQ : Q * Z ≤ Q ^ 2 * Z := by gcongr; nlinarith
  refine ⟨hNη, ?_, ?_, ?_⟩
  · have : (N : ℝ) ≤ X := hNη.trans (mul_le_of_le_one_left hX.le hη1)
    exact_mod_cast this
  · have h1 := hsm (N / c₂) (by
      calc (N : ℝ) / c₂ = 1 / c₂ * N := by ring
        _ ≤ (1 + 1 / c₂ + 1 / c₂ ^ 2) * N ^ 2 := by gcongr; linarith)
    calc Q * Z ≤ W := hQQ.trans hQZ
      _ ≤ N * q / c₂ * W := le_mul_of_one_le_left hW0.le hqinv
      _ = q * (N / c₂ * W) := by ring
      _ ≤ q * (η * X) := by gcongr
      _ = _ := by ring
  · have h1 := hsm (N ^ 2 / c₂ ^ 2) (by
      calc (N : ℝ) ^ 2 / c₂ ^ 2 = 1 / c₂ ^ 2 * N ^ 2 := by ring
        _ ≤ (1 + 1 / c₂ + 1 / c₂ ^ 2) * N ^ 2 := by gcongr; linarith)
    calc Q ^ 2 * Z ≤ W := hQZ
      _ ≤ (N * q / c₂) ^ 2 * W := le_mul_of_one_le_left hW0.le (one_le_pow₀ hqinv)
      _ = q ^ 2 * (N ^ 2 / c₂ ^ 2 * W) := by ring
      _ ≤ q ^ 2 * (η * X) := by gcongr
      _ = _ := by ring

/-- The product cutoff and the sieve error, with `Y = X ^ (1 / U)`. -/
theorem cutoff_bounds {U : ℝ} (hX : 1 < (X : ℝ)) (hU : 1 ≤ U) (hEU : (E : ℝ) / U ≤ 1 / 8)
    (hY : 4 ≤ (X : ℝ) ^ (1 / U)) :
    1 < (X : ℝ) ^ (1 / 8 : ℝ) ∧
      ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * ((⌊(X : ℝ) ^ (1 / U)⌋₊ : ℕ) : ℝ) ^ E ≤ (X : ℝ) ^ (3 / 8 : ℝ) ∧
      (∑ p ∈ pool P₀ ((X : ℝ) ^ (1 / U)), Real.log p / p) / Real.log ((X : ℝ) ^ (1 / 8 : ℝ)) ≤
        16 / U := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hU0 : 0 < U := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos hX
  refine ⟨Real.one_lt_rpow hX (by norm_num), ?_, ?_⟩
  · have hzE : ((⌊(X : ℝ) ^ (1 / U)⌋₊ : ℕ) : ℝ) ^ E ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
      calc _ ≤ ((X : ℝ) ^ (1 / U)) ^ E := by gcongr; exact Nat.floor_le (by linarith)
        _ = (X : ℝ) ^ (E / U) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX.le hEU
    calc _ ≤ ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (X : ℝ) ^ (1 / 8 : ℝ) := by gcongr
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]; norm_num
  · have h3 := sum_log_pool_le P₀ (Y := (X : ℝ) ^ (1 / U)) (by linarith)
    rw [Real.log_rpow hX0] at h3
    rw [Real.log_rpow hX0, div_le_div_iff₀ (by positivity) hU0]
    calc _ ≤ 2 * (1 / U * Real.log X) * U := by gcongr
      _ = _ := by field_simp; norm_num

end

variable {b : ℝ}

/-- The choice of the sieve parameters. -/
theorem params_exist {α η : ℝ} (hα : 0 < α) (hη0 : 0 < η) (E : ℕ) : ∃ (P₀ : ℕ) (U : ℝ),
    5 ≤ P₀ ∧ 1 ≤ U ∧ (E : ℝ) / U ≤ 1 / 8 ∧ 2 * α ^ 2 / P₀ + 2 * α * (16 / U) ≤ η ∧
      1 / (P₀ : ℝ) ≤ η ∧ 8 * α / P₀ ≤ η ∧
      (16 * α + (1 + 8 * α ^ 2) * Real.exp (1 + 8 * α ^ 2)) / P₀ ≤ η := by
  set D := (1 + 8 * α ^ 2) * Real.exp (1 + 8 * α ^ 2)
  have hD : 0 < D := by positivity
  set K : ℝ := 16 * α + D + 4 * α ^ 2 + 1 with hK
  have hα2 : 0 < α ^ 2 := by positivity
  have hK0 : 0 < K := by positivity
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hP0 : (0 : ℝ) < ((⌈K / η⌉₊ + 5 : ℕ) : ℝ) := by positivity
  have hKP : K / η ≤ ((⌈K / η⌉₊ + 5 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (K / η)]
  have hpi : ∀ x : ℝ, x ≤ K → x / ((⌈K / η⌉₊ + 5 : ℕ) : ℝ) ≤ η := by
    intro x hx
    rw [div_le_iff₀ hη0] at hKP
    rw [div_le_iff₀ hP0]
    linarith
  have h64 : 0 ≤ 64 * α / η := by positivity
  have hU0 : 0 < 8 * (E : ℝ) + 64 * α / η + 1 := by positivity
  refine ⟨⌈K / η⌉₊ + 5, 8 * E + 64 * α / η + 1, by omega, by linarith, ?_, ?_, hpi 1 (by linarith),
    hpi _ (by linarith), hpi _ (by linarith)⟩
  · rw [div_le_iff₀ hU0]; linarith
  · have h1 : 2 * α * (16 / (8 * (E : ℝ) + 64 * α / η + 1)) ≤ η / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hU0]
      have h2 : η * (64 * α / η) = 64 * α := by field_simp
      nlinarith
    have h3 := hpi (4 * α ^ 2) (by linarith)
    have h4 : 2 * α ^ 2 / ((⌈K / η⌉₊ + 5 : ℕ) : ℝ) = 4 * α ^ 2 / ((⌈K / η⌉₊ + 5 : ℕ) : ℝ) / 2 := by
      ring
    linarith

/-- Inequality (6), with the scale of Section 4. The quantity `q` is `e^{-λ} λ^t / t!` and the
sums over `n ∈ (N, X]` are `X` times the probabilities in the text. -/
theorem success_moments (hb : 1 < b) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (P₀ : ℕ) (U c₀ : ℝ), 5 ≤ P₀ ∧ 0 < U ∧ 0 < c₀ ∧ ∀ ξ : ℝ, 0 < ξ → ∀ᶠ X : ℕ in atTop,
      let T := divisorScale b (Real.log (Real.log X))
      let P := pool P₀ ((X : ℝ) ^ (1 / U))
      let lam := ∑ p ∈ P, 1 / (p : ℝ)
      let N := ⌊ξ * T⌋₊
      let t := ⌈Real.log (2 * N) / Real.log b⌉₊
      let q := Real.exp (-lam) * lam ^ t / t.factorial
      let Q := (X : ℝ) ^ (1 / 8 : ℝ)
      c₀ * ξ ^ (1 - tailExp b) ≤ N * q ∧ 1 ≤ N ∧ N ≤ X ∧ ξ * T / 2 ≤ N ∧ (2 * N : ℝ) ≤ b ^ t ∧
      (1 - δ) * (N * q) * X ≤ ∑ n ∈ Ioc N X, ∑ h ∈ Icc 1 N, success P t Q h n ∧
      ∑ n ∈ Ioc N X, ∑ h ∈ Icc 1 N, success P t Q h n ≤ (1 + δ) * (N * q) * X ∧
      ∑ u ∈ ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun u => u.1 ≠ u.2), ∑ n ∈ Ioc N X,
        success P t Q u.1 n * success P t Q u.2 n ≤ (1 + δ) * (N * q) ^ 2 * X := by
  have hα : 0 < alphaRoot b := by linarith [(alphaRoot_spec hb).1]
  have hη0 : 0 < δ / 8 := by positivity
  have hη1 : δ / 8 ≤ 1 / 8 := by linarith
  have hδ8 : 8 * (δ / 8) = δ := by ring
  obtain ⟨E, hE⟩ := sieve_sharp 2 hη0 (by linarith)
  obtain ⟨P₀, U, hP5, hU1, hEU, hy, hx1, hx2, hx3⟩ := params_exist hα hη0 E
  have hU0 : 0 < U := by linarith
  obtain ⟨C₁, hC₁, hmert⟩ := sum_inv_pool_bounds P₀
  have hlU : 0 ≤ Real.log U := Real.log_nonneg hU1
  obtain ⟨c₀, hc₀, hch⟩ := chances_ge hb (show 0 ≤ C₁ + Real.log U by positivity)
  refine ⟨P₀, U, c₀, hP5, hU0, hc₀, fun ξ hξ => ?_⟩
  have hc₂ : 0 < c₀ * ξ ^ (1 - tailExp b) := by positivity
  have hX : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop := Real.tendsto_log_atTop.comp hX
  have hL : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hYt : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / U)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp hX
  filter_upwards [hL.eventually (hch ξ hξ), hYt.eventually_ge_atTop 4,
    hlog.eventually_gt_atTop 1, eventually_ge_atTop 2, hL.eventually_ge_atTop 1,
    scale_sq_small hb (ξ ^ 2 * (1 + 1 / (c₀ * ξ ^ (1 - tailExp b)) +
      1 / (c₀ * ξ ^ (1 - tailExp b)) ^ 2) / (δ / 8)) (by positivity)]
    with X hch' hY4 hX1 hX2 hL1 hsmall
  intro T P lam N t q Q
  have hX1' : (1 : ℝ) < X := by exact_mod_cast hX2
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : 0 < Real.log X := by linarith
  have hlam : |lam - Real.log (Real.log X)| ≤ C₁ + Real.log U := by
    have h1 := hmert _ hY4
    have h2 : Real.log ((X : ℝ) ^ (1 / U)) = Real.log X / U := by rw [Real.log_rpow hX0]; ring
    rw [h2, Real.log_div hlogX.ne' hU0.ne'] at h1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨hq, ht1, htα, hlam1, hN2, hbt⟩ := hch' lam hlam
  have hT0 : 0 < T := divisorScale_pos (by linarith)
  have hq0 : 0 ≤ q := by positivity
  have hN0 : 0 < N := by
    refine Nat.pos_of_ne_zero fun h => ?_
    change c₀ * ξ ^ (1 - tailExp b) ≤ N * q at hq
    rw [h, Nat.cast_zero, zero_mul] at hq
    linarith
  have hqe : q = Real.exp (-lam) * (lam ^ t / t.factorial) := mul_div_assoc _ _ _
  obtain ⟨hQ1, hQZ, hratio⟩ := cutoff_bounds (P₀ := P₀) hX1' hU1 hEU hY4
  obtain ⟨hNη, hNX, herr1, herr2⟩ := additive_errors (q := q) (N := N) hη0 (by linarith) hX0 hξ hT0
    (by exact_mod_cast hN0) (Nat.floor_le (by positivity)) hc₂ hq hq0
    (Real.one_le_rpow hX1'.le (by norm_num)) (by positivity) hQ1.le hQZ hsmall
  have hz : 2 ≤ ⌊(X : ℝ) ^ (1 / U)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hPz : P ⊆ Nat.primesLE ⌊(X : ℝ) ^ (1 / U)⌋₊ := filter_subset _ _
  have hPP : ∀ p ∈ P, P₀ < p := fun p hp => (mem_filter.1 hp).2
  have h1 := mean_ge hE hη0 hη1 hz hPz hP5 hPP hQ1 hα ht1 rfl hlam1 htα hqe hratio hy hx1 hNX hNη
    herr1
  have h2 := mean_le hE hη0 hη1 hz hPz hP5 hPP (by linarith) rfl hlam1 htα hqe hx2 hNX herr1
  have h3 := pair_mean_le hE hη0 hη1 hz hPz hP5 hPP (by linarith) hα rfl hlam1 htα hqe hx3 hNX herr2
  rw [hδ8] at h1 h2 h3
  exact ⟨hq, hN0, hNX, hN2, hbt, h1, h2, h3⟩

end ErdosBarrierHeights
