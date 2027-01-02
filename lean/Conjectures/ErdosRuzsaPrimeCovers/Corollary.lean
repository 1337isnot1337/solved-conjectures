import Conjectures.ErdosRuzsaPrimeCovers.Sparse
import Conjectures.ErdosRuzsaPrimeCovers.Main

/-!
# Exceeding the square root by a fixed power (README and sparse-gaps (4))

If the selected primes have reciprocal sum at most `K`, then arbitrary classes at the selected
primes up to `N^{1/2 + c₀ e^{-K}}` leave at least `c₁ e^{-2K} N` integers of any interval of
length `N` uncovered, provided `L e^{-K} ≥ C₀`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The arithmetic of (4). -/
theorem aux_cor {S0 Sz X W M c C C2 δL α Cm E c0 : ℝ} (hX : 0 ≤ X) (hc : 0 < c) (hα : 0 < α)
    (hS0 : X * (c * M - C) ≤ S0) (hSz : S0 - C2 * X * (δL + 1) ≤ Sz)
    (hM : α * W - Cm ≤ M) (hδ : δL = c0 * W) (hc0 : C2 * c0 ≤ c * α / 4)
    (hW : 4 * (c * Cm + C + C2) / (c * α) ≤ W) (hW0 : 0 ≤ W) (hE : X * (c * α / 2 * W) = E) :
    E ≤ Sz := by
  have h1 : c * (α * W - Cm) ≤ c * M := mul_le_mul_of_nonneg_left hM hc.le
  have h2 : C2 * δL ≤ c * α / 4 * W := by
    rw [hδ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc0 hW0
  have h3 : 4 * (c * Cm + C + C2) ≤ c * α * W := by
    rwa [div_le_iff₀ (by positivity), mul_comm W] at hW
  have h4 : c * α / 2 * W ≤ c * M - C - C2 * (δL + 1) := by nlinarith
  have h5 : X * (c * α / 2 * W) ≤ X * (c * M - C - C2 * (δL + 1)) :=
    mul_le_mul_of_nonneg_left h4 hX
  rw [← hE]
  nlinarith

/-- **Bounded reciprocal cost beyond the square root** (README; sparse-gaps (4)). -/
theorem bounded_cost (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ c0 c1 C0 : ℝ, 0 < c0 ∧ 0 < c1 ∧ ∀ K : ℝ, 0 ≤ K →
      ∀ (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ), (∀ p ∈ P, p.Prime) →
        ∑ p ∈ P, 1 / (p : ℝ) ≤ K → C0 ≤ Real.log N * Real.exp (-K) →
          c1 * N * Real.exp (-2 * K) ≤
            survivors N a P r ((N : ℝ) ^ (1 / 2 + c0 * Real.exp (-K))) := by
  classical
  obtain ⟨c, C, N₀, hc, hC, hmain⟩ := main_large hM hI
  obtain ⟨C2, N2, hC2, hbey⟩ := survivors_beyond hM hI
  obtain ⟨Cm, hCm, hMom⟩ := Momit_ge hM
  set α := 1 / (2 * Real.exp 2)
  have hα : 0 < α := by positivity
  set c0 := min (1 / 10) (c * α / (4 * C2))
  have hc0 : 0 < c0 := lt_min (by norm_num) (by positivity)
  set D := c * Cm + C + C2
  refine ⟨c0, c * α / (2 * Real.exp 2), max (4 * D / (c * α))
    (Real.log (max (max N₀ N2) 1) + 1), hc0, by positivity, ?_⟩
  intro K hK N a P r hP hPK hW
  set W := Real.log N * Real.exp (-K)
  set L := Real.log N
  have hW1 : 4 * D / (c * α) ≤ W := le_trans (le_max_left _ _) hW
  have hW2 : Real.log (max (max N₀ N2) 1) + 1 ≤ W := le_trans (le_max_right _ _) hW
  have heK : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hLW : W ≤ L := by
    have h0 : 0 ≤ W := le_trans (by
      have := Real.log_nonneg (le_max_right (max N₀ N2) 1); linarith) hW2
    have hL0 : 0 ≤ L := by
      by_contra h; push Not at h
      have : W < 0 := mul_neg_of_neg_of_pos h (exp_pos _)
      linarith
    exact mul_le_of_le_one_right hL0 heK
  have hLpos : 0 < L := by
    have := Real.log_nonneg (le_max_right (max N₀ N2) 1); linarith
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg N)
    simp only [L, this, Real.log_zero] at hLpos; linarith
  have hNbig : max (max N₀ N2) 1 ≤ N := by
    have h := (Real.log_le_log_iff (by positivity) hNpos).1
      (show Real.log (max (max N₀ N2) 1) ≤ Real.log N by linarith)
    exact h
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNbig
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNbig
  have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_right _ _) hNbig
  -- the cutoff
  set δ := c0 * Real.exp (-K)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 10 := by
    have : c0 ≤ 1 / 10 := min_le_left _ _
    calc δ ≤ c0 * 1 := mul_le_mul_of_nonneg_left heK hc0.le
      _ ≤ 1 / 10 := by linarith
  set z := (N : ℝ) ^ (1 / 2 + δ)
  have hsq : Real.sqrt N = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hz1 : Real.sqrt N ≤ z := by
    rw [hsq]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hz2 : z ≤ (N : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hlz : Real.log (z / Real.sqrt N) = δ * L := by
    rw [Real.log_div (by positivity) (Real.sqrt_pos.2 hNpos).ne', hsq,
      Real.log_rpow hNpos, Real.log_rpow hNpos]
    ring
  have hSz := hbey N hN2 a P r z hz1 hz2
  rw [hlz] at hSz
  have hS0 := hmain N hN0 a P r
  have hPf : P.filter Nat.Prime = P := filter_true_of_mem hP
  have hM' := hMom N P K hK (by rw [hPf]; exact hPK)
  have hV := Vsel_ge_exp P hP hPK (Real.sqrt N)
  set V := Vsel P (Real.sqrt N)
  have hX : 0 ≤ N * V / L := div_nonneg (mul_nonneg hNpos.le (Vsel_pos _ _).le) hLpos.le
  have hc0' : C2 * c0 ≤ c * α / 4 := by
    have : c0 ≤ c * α / (4 * C2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have key := aux_cor (E := N * V * (c * α / 2) * Real.exp (-K)) hX hc hα hS0
    hSz (by
      have e : α * W = Real.log N * Real.exp (-K) / (2 * Real.exp 2) := by
        simp only [α, W]; ring
      rw [e]; exact hM') (show δ * L = c0 * W by simp only [δ, W, L]; ring) hc0' hW1
    (le_trans (by have := Real.log_nonneg (le_max_right (max N₀ N2) 1); linarith) hW2) (by
      have hLne : Real.log N ≠ 0 := hLpos.ne'
      simp only [W, L]; field_simp)
  refine le_trans ?_ key
  -- `V ≥ e^{-K-2}`
  have e1 : c * α / (2 * Real.exp 2) * N * Real.exp (-2 * K) =
      N * Real.exp (-K - 2) * (c * α / 2) * Real.exp (-K) := by
    rw [show -K - 2 = -K + -2 by ring, Real.exp_add, show -2 * K = -K + -K by ring,
      Real.exp_add, Real.exp_neg 2]
    field_simp
  rw [e1]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hV hNpos.le

/-- **Estimate (2)** of the sparse-gaps note: for `√N ≤ z ≤ N^{3/5}`,
`S(z) ≥ (N V / L)(c M - C (1 + log (z / √N)))`. -/
theorem estimate_two (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ c C N₂ : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, N₂ ≤ N → ∀ (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ)
      (z : ℝ), Real.sqrt N ≤ z → z ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
        (N * Vsel P (Real.sqrt N) / Real.log N) *
            (c * Momit P (Real.sqrt N) - C * (1 + Real.log (z / Real.sqrt N))) ≤
          survivors N a P r z := by
  obtain ⟨c, C, N₀, hc, hC, hmain⟩ := main_large hM hI
  obtain ⟨C2, N2, hC2, hbey⟩ := survivors_beyond hM hI
  refine ⟨c, C + C2, max (max N₀ N2) 1, hc, by positivity, ?_⟩
  intro N hN a P r z hz1 hz2
  have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hS0 := hmain N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) a P r
  have hSz := hbey N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN) a P r z hz1 hz2
  have hX : 0 ≤ N * Vsel P (Real.sqrt N) / Real.log N :=
    div_nonneg (mul_nonneg hNpos.le (Vsel_pos _ _).le) (Real.log_natCast_nonneg N)
  have hl : 0 ≤ Real.log (z / Real.sqrt N) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (Real.sqrt_pos.2 hNpos)]; linarith
  have h1 : (N * Vsel P (Real.sqrt N) / Real.log N) * (C * Real.log (z / Real.sqrt N)) ≥ 0 := by
    positivity
  nlinarith

/-- **Estimate (5)** of the sparse-gaps note: a full cover by selected primes at most
`z ∈ [√N, N^{3/5}]` has reciprocal cost at least `log log N - log (1 + log (z/√N)) - O(1)`. -/
theorem cover_cost (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ C5 N5 : ℝ, ∀ N : ℕ, N5 ≤ N → ∀ (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ) (z : ℝ),
      (∀ p ∈ P, p.Prime) → Real.sqrt N ≤ z → z ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
        survivors N a P r z = 0 →
          Real.log (Real.log N) - Real.log (1 + Real.log (z / Real.sqrt N)) - C5 ≤
            ∑ p ∈ P, 1 / (p : ℝ) := by
  classical
  obtain ⟨c, C, N₂, hc, hC, h2⟩ := estimate_two hM hI
  obtain ⟨Cm, hCm, hMom⟩ := Momit_ge hM
  set B := Cm + C / c + 1
  have hB : 0 < B := by positivity
  refine ⟨Real.log (2 * Real.exp 2 * B), max N₂ (Real.exp 1), ?_⟩
  intro N hN a P r z hP hz1 hz2 h0
  have hNe : Real.exp 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (exp_pos _) hNe
  have hL1 : 1 ≤ Real.log N := by rw [← Real.log_exp 1]; exact Real.log_le_log (exp_pos _) hNe
  set K := ∑ p ∈ P, 1 / (p : ℝ)
  have hK : 0 ≤ K := sum_nonneg fun p _ => by positivity
  have hPf : P.filter Nat.Prime = P := filter_true_of_mem hP
  have hM' := hMom N P K hK (by rw [hPf])
  have hS := h2 N (le_trans (le_max_left _ _) hN) a P r z hz1 hz2
  rw [h0, Nat.cast_zero] at hS
  set ℓ := Real.log (z / Real.sqrt N)
  have hl : 0 ≤ ℓ := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (Real.sqrt_pos.2 hNpos)]; linarith
  have hX : 0 < N * Vsel P (Real.sqrt N) / Real.log N :=
    div_pos (mul_pos hNpos (Vsel_pos _ _)) (by linarith)
  have hcM : c * Momit P (Real.sqrt N) ≤ C * (1 + ℓ) := by
    by_contra h
    push Not at h
    have := mul_pos hX (sub_pos.2 h)
    linarith
  have hMle : Momit P (Real.sqrt N) ≤ C / c * (1 + ℓ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  -- `L e^{-K} ≤ 2 e² B (1 + ℓ)`
  have hE2 : (0 : ℝ) < 2 * Real.exp 2 := by positivity
  have h3 : Real.log N * Real.exp (-K) / (2 * Real.exp 2) ≤ B * (1 + ℓ) := by
    have : Cm ≤ Cm * (1 + ℓ) := le_mul_of_one_le_right hCm (by linarith)
    have : 0 ≤ 1 + ℓ := by linarith
    simp only [B]; nlinarith
  rw [div_le_iff₀ hE2] at h3
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by linarith) (exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) hE2.ne', Real.log_mul hB.ne' (by linarith),
    Real.log_mul (by norm_num) (exp_pos _).ne'] at h4
  rw [Real.log_mul (by positivity) hB.ne', Real.log_mul (by norm_num) (exp_pos _).ne']
  linarith

end ErdosRuzsaPrimeCovers

/-! ### The form with a threshold for each budget -/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- `S(z)` never exceeds the interval length. -/
theorem survivors_le_length (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ) (z : ℝ) :
    survivors N a P r z ≤ N := by
  classical
  unfold survivors
  refine le_trans (card_filter_le _ _) ?_
  simp

/-- The README form of `bounded_cost`: for each fixed `K ≥ 0` there is a threshold `N_K`
beyond which primes of reciprocal cost at most `K`, up to `N^{1/2 + c₀ e^{-K}}`, leave at least
the proportion `c₁ e^{-2K}` of every interval of length `N` uncovered. -/
theorem bounded_cost_eventually (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ c0 c1 : ℝ, 0 < c0 ∧ 0 < c1 ∧ ∀ K : ℝ, 0 ≤ K → ∃ NK : ℕ, ∀ N : ℕ, NK ≤ N →
      ∀ (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ), (∀ p ∈ P, p.Prime) →
        ∑ p ∈ P, 1 / (p : ℝ) ≤ K →
          c1 * Real.exp (-2 * K) * N ≤
            survivors N a P r ((N : ℝ) ^ (1 / 2 + c0 * Real.exp (-K))) := by
  obtain ⟨c0, c1, C0, hc0, hc1, h⟩ := bounded_cost hM hI
  refine ⟨c0, c1, hc0, hc1, fun K hK => ⟨⌈Real.exp (max C0 0 * Real.exp K)⌉₊ + 1, ?_⟩⟩
  intro N hN a P r hP hPK
  have hNr : Real.exp (max C0 0 * Real.exp K) ≤ N := by
    have h1 := Nat.le_ceil (Real.exp (max C0 0 * Real.exp K))
    have h2 : ((⌈Real.exp (max C0 0 * Real.exp K)⌉₊ : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (Nat.le_succ _).trans hN
    linarith
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNr
  have hlog : max C0 0 * Real.exp K ≤ Real.log N := by
    rw [← Real.log_exp (max C0 0 * Real.exp K)]
    exact Real.log_le_log (Real.exp_pos _) hNr
  have hC0 : C0 ≤ Real.log N * Real.exp (-K) := by
    have e : Real.exp K * Real.exp (-K) = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right hlog (Real.exp_pos (-K)).le
    rw [mul_assoc, e, mul_one] at this
    exact le_trans (le_max_left _ _) this
  have := h K hK N a P r hP hPK hC0
  linarith [show c1 * Real.exp (-2 * K) * N = c1 * N * Real.exp (-2 * K) by ring]

end ErdosRuzsaPrimeCovers
