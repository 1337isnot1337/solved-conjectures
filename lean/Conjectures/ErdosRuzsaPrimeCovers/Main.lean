import Conjectures.ErdosRuzsaPrimeCovers.Assemble

/-!
# Theorem (1): the lower sieve beyond the square root

`main_large`: for `N` beyond an absolute threshold, uniformly in the prime set and the classes,
`S(√N) ≥ (N V / L)(c M - C)`.  This is (3) minus the sum of (10) over
`N^{1/3} ≤ p ≤ √N`, followed by (2).
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

theorem survivors_eq_Acnt (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ) :
    survivors N a P r (Real.sqrt N) = Acnt N a P r (⌊Real.sqrt N⌋₊ + 1) := by
  classical
  unfold survivors Acnt Avoids
  congr 1
  ext n
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  have hmem : ∀ q : ℕ, q ∈ Nat.primesBelow (⌊Real.sqrt N⌋₊ + 1) ↔
      q.Prime ∧ (q : ℝ) ≤ Real.sqrt N := fun q => mem_primesLe (Real.sqrt_nonneg _)
  constructor
  · intro h q hq hqP
    exact h q hqP ((hmem q).1 hq).1 ((hmem q).1 hq).2
  · intro h q hqP hqp hqz
    exact h q ((hmem q).2 ⟨hqp, hqz⟩) hqP

theorem Vsel_mul_Pim (N : ℕ) (P : Finset ℕ) :
    Vsel P (Real.sqrt N) * Pim P (⌊Real.sqrt N⌋₊ + 1) =
      ∏ q ∈ primesLe (Real.sqrt N), (1 - 1 / (q : ℝ)) := by
  classical
  unfold Vsel Pim primesLe
  convert prod_filter_mul_prod_filter_not (primesLe (Real.sqrt N)) (· ∈ P)
    (fun q : ℕ => (1 - 1 / (q : ℝ))) using 2
  all_goals rfl

/-- **Theorem (1)** for `N` beyond an absolute threshold. -/
theorem main_large (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ c C N₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ),
      (N * Vsel P (Real.sqrt N) / Real.log N) * (c * Momit P (Real.sqrt N) - C) ≤
        survivors N a P r (Real.sqrt N) := by
  classical
  obtain ⟨c0, C0, hc0, hC0, hprod⟩ := primesLe_prod_bounds hM
  obtain ⟨Cb, Nb, hCb, hcube⟩ := cube_bounds hM hI
  set c4 := min (3 * (c0 / (8000 * C0))) (1 / 2) with hc4def
  have hc4 : 0 < c4 := lt_min (by positivity) (by norm_num)
  set C4 := 14400 + Cb with hC4def
  have hC4 : 0 ≤ C4 := by positivity
  set C9 := c4 / 6 * 16 + (Cb + 84 + C4) with hC9def
  refine ⟨c4 / (12 * C0), C9 / (2 * C0), max Nb (exp 1800), by positivity, by positivity, ?_⟩
  intro N hN a P r
  have hNexp : exp 1800 ≤ N := le_trans (le_max_right _ _) hN
  have hL : 1800 ≤ Real.log N := by
    rw [← Real.log_exp 1800]; exact Real.log_le_log (exp_pos _) hNexp
  obtain ⟨hA2, hA1, hab, ha1, ha2, hb1, hb2, hrange, hL2⟩ := range_facts hL
  obtain ⟨hB0lo, hB0hi⟩ := hcube N (le_trans (le_max_left _ _) hN) a P r
  set L := Real.log N with hLdef
  have hLpos : 0 < L := by linarith
  set t := L⁻¹ with htdef
  have ht : 0 ≤ t := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set m0 := ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊
  set a' := m0 - 1
  set b' := ⌊Real.sqrt N⌋₊
  set M' := Mcube N P
  -- telescoping
  have htel := Bm_telescope N a P r (show a' ≤ b' by omega)
  rw [hA1] at htel
  set T := (Ioc a' b').filter Nat.Prime
  set SD := ∑ m ∈ T, (Bm N a P r m - Bm N a P r (m + 1))
  set S1 := ∑ p ∈ T, 2 / ((L - Real.log p) * p)
  set S2 := ∑ p ∈ T, (1 : ℝ) / p
  set S3 := ∑ p ∈ T, (if p ∈ P then (0 : ℝ) else 1) / p
  set Sm := ∑ p ∈ T.filter (· ∉ P), Real.log p / p
  -- the per-prime bounds summed
  have hSD : SD ≤ N * S1 - N * (c4 * M' * t ^ 2) * S2 - N * (c4 * t) * S3 +
      N * (C4 * t ^ 2) * S2 := by
    have h1 : SD ≤ ∑ p ∈ T, (N / p) * (2 / (L - Real.log p) - c4 * M' / L ^ 2 -
        c4 * (if p ∈ P then 0 else 1) / L + C4 / L ^ 2) := by
      apply sum_le_sum; intro p hp
      obtain ⟨hpI, hpp⟩ := mem_filter.1 hp
      exact loss_uniform hc0 hC0 hCb hprod hL a P r hB0hi hpp hpI
    refine le_trans h1 (le_of_eq ?_)
    have e : ∀ p ∈ T, (N / p) * (2 / (L - Real.log p) - c4 * M' / L ^ 2 -
        c4 * (if p ∈ P then 0 else 1) / L + C4 / L ^ 2) =
        N * (2 / ((L - Real.log p) * p)) - N * (c4 * M' * t ^ 2) * (1 / p) -
          N * (c4 * t) * ((if p ∈ P then (0 : ℝ) else 1) / p) + N * (C4 * t ^ 2) * (1 / p) := by
      intro p hp
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (mem_filter.1 hp).2.ne_zero
      obtain ⟨hp1, hp2⟩ := hrange p (mem_filter.1 hp).1
      have hLp : L - Real.log p ≠ 0 := by linarith
      simp only [htdef]
      field_simp
    rw [sum_congr rfl e]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  have hS1 : S1 ≤ (2 * Real.log 2 + 84 * t) * t := by
    have := weight_sum (by linarith : (84 : ℝ) ≤ L) hA2 hab ha1 ha2 hb2
    have e : (2 * Real.log 2 + 84 / L) / L = (2 * Real.log 2 + 84 * t) * t := by
      simp only [htdef]; ring
    rw [← e]; exact this
  obtain ⟨hS2a, hS2b⟩ := recip_range (by linarith : (84 : ℝ) ≤ L) hA2 (by omega) ha1 ha2 hb1 hb2
  have hS3 : 2 * t * Sm ≤ S3 := by
    have e : S3 = ∑ p ∈ T.filter (· ∉ P), (1 : ℝ) / p := by
      rw [sum_filter]
      apply sum_congr rfl; intro p _
      by_cases h : p ∈ P <;> simp [h]
    rw [e, mul_sum]
    apply sum_le_sum; intro p hp
    obtain ⟨hp1, hp2⟩ := hrange p (mem_filter.1 (mem_filter.1 hp).1).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_filter.1 (mem_filter.1 hp).1).2.pos
    have : 2 * t * Real.log p ≤ 1 := by
      have e : 2 * t * Real.log p = 2 * Real.log p / L := by simp only [htdef]; ring
      rw [e, div_le_one hLpos]
      linarith
    calc 2 * t * (Real.log p / p) = (2 * t * Real.log p) * (1 / p) := by ring
      _ ≤ 1 * (1 / p) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 / p := one_mul _
  have hB0 : (N : ℝ) * t * (2 * Real.log 2 - Cb * t) ≤ Bm N a P r m0 := by
    have e : (N : ℝ) / L * (2 * Real.log 2 - Cb / L) = N * t * (2 * Real.log 2 - Cb * t) := by
      simp only [htdef]; ring
    rw [← e]; exact hB0lo
  have hSm : 0 ≤ Sm := sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have haux := aux_sum hB0 hSD hS1 hS2a hS2b hS3 rfl rfl hN0 ht hc4.le (Mcube_nonneg N P) hC4 hSm
  rw [← htel, sub_sub_cancel] at haux
  -- the final count
  have hMs := Momit_split hL P
  set X := c4 / 6 * Momit P (Real.sqrt N) - C9
  have hBX : (N : ℝ) * t ^ 2 * X ≤ Bm N a P r (b' + 1) := by
    refine le_trans ?_ haux
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [X, hC9def]
    have : c4 / 6 * Momit P (Real.sqrt N) ≤ c4 / 6 * (M' + 16 + Sm) :=
      mul_le_mul_of_nonneg_left hMs (by positivity)
    linarith
  have hV : Vsel P (Real.sqrt N) * Pim P (b' + 1) ≤ 2 * C0 * t := by
    rw [Vsel_mul_Pim]
    have hs : Real.sqrt N = exp (L / 2) := by
      have : (N : ℝ) = exp (L / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast
        rw [show 2 * (L / 2) = L by ring, Real.exp_log (by linarith [Real.add_one_le_exp 1800])]
      rw [this, Real.sqrt_sq (exp_pos _).le]
    have hs2 : 2 ≤ Real.sqrt N := by rw [hs]; linarith [Real.add_one_le_exp (L / 2)]
    refine le_trans (hprod _ hs2).2 (le_of_eq ?_)
    rw [hs, Real.log_exp]; simp only [htdef]; field_simp
  have hgoal : (N * Vsel P (Real.sqrt N) / L) *
      (c4 / (12 * C0) * Momit P (Real.sqrt N) - C9 / (2 * C0)) =
      N * Vsel P (Real.sqrt N) * t * X / (2 * C0) := by
    simp only [X, htdef]; field_simp; ring
  refine (le_of_eq hgoal).trans ?_
  have hsA : (survivors N a P r (Real.sqrt N) : ℝ) = (Acnt N a P r (b' + 1) : ℝ) := by
    exact_mod_cast survivors_eq_Acnt N a P r
  rw [hsA]
  by_cases hX : 0 ≤ X
  · exact aux_end (Pim_pos P (b' + 1)) rfl hBX hV hN0 ht hX hC0
  · push Not at hX
    have : N * Vsel P (Real.sqrt N) * t * X / (2 * C0) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos _ hX.le
      have := (Vsel_pos P (Real.sqrt N)).le
      positivity
    exact le_trans this (Nat.cast_nonneg _)

/-- **Theorem (1).**  There are absolute constants `c, C > 0` such that, uniformly in the
interval `(a, a + N]`, the finite set `P` of selected primes and the classes `r`,
`S(√N) ≥ (N V / log N)(c M - C)`, where `V = ∏_{q ≤ √N, q ∈ P} (1 - 1/q)` and
`M = ∑_{q ≤ √N, q ∉ P} log q / q`.  Small `N` are absorbed into `C`. -/
theorem main_theorem (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ),
      (N * Vsel P (Real.sqrt N) / Real.log N) * (c * Momit P (Real.sqrt N) - C) ≤
        survivors N a P r (Real.sqrt N) := by
  obtain ⟨c, C, N₀, hc, hC, h⟩ := main_large hM hI
  refine ⟨c, max C (c * (Real.log (max N₀ 1) / 2 + 2)), hc,
    lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro N a P r
  have hVN : 0 ≤ N * Vsel P (Real.sqrt N) / Real.log N :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N) (Vsel_pos P _).le) (Real.log_natCast_nonneg N)
  by_cases hN : N₀ ≤ N
  · refine le_trans ?_ (h N hN a P r)
    apply mul_le_mul_of_nonneg_left _ hVN
    linarith [le_max_left C (c * (Real.log (max N₀ 1) / 2 + 2))]
  · push Not at hN
    refine le_trans ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp
    apply mul_nonpos_of_nonneg_of_nonpos hVN
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h0
    have hs1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact h1
    have hMb : Momit P (Real.sqrt N) ≤ Real.log (Real.sqrt N) + 2 := by
      classical
      refine le_trans ?_ (logSum_primesLe_le hs1)
      unfold Momit
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
        div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)
    have hls : Real.log (Real.sqrt N) ≤ Real.log (max N₀ 1) / 2 := by
      rw [Real.log_sqrt (by positivity)]
      have := Real.log_le_log (by positivity) (le_trans hN.le (le_max_left N₀ 1))
      linarith
    have := mul_le_mul_of_nonneg_left (le_trans hMb (by linarith : Real.log (Real.sqrt N) + 2 ≤
      Real.log (max N₀ 1) / 2 + 2)) hc.le
    linarith [le_max_right C (c * (Real.log (max N₀ 1) / 2 + 2))]

end ErdosRuzsaPrimeCovers
