import Conjectures.ErdosRuzsaPrimeCovers.Progression
import Conjectures.ErdosRuzsaPrimeCovers.Recip

/-!
# Sparse-gaps (1)–(3)

* `survivors_sqrt_le`: the survivors at `√N` are at most the survivors at `z` plus the survivors
  in the classes of the selected primes in `(√N, z]`.
* `survivors_beyond` (estimate (2), in the form used for (4)): for `√N ≤ z ≤ N^{3/5}`,
  `S(z) ≥ S(√N) - C N V (log(z/√N) + 1) / L`.
* `Momit_ge` (estimate (3)): if the selected primes have reciprocal sum at most `K`, then
  `M ≥ c L e^{-K} - C`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The union bound over the selected primes in `(√N, z]`. -/
theorem survivors_sqrt_le (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ) {z : ℝ}
    (hz : Real.sqrt N ≤ z) :
    survivors N a P r (Real.sqrt N) ≤ survivors N a P r z +
      ∑ p ∈ (primesLe z).filter (fun p : ℕ => Real.sqrt N < p ∧ p ∈ P), classSurv N a P r p := by
  classical
  unfold survivors classSurv
  refine le_trans (card_le_card ?_) (le_trans (card_union_le _ _)
    (Nat.add_le_add_left card_biUnion_le _))
  intro n hn
  obtain ⟨hnI, hav⟩ := mem_filter.1 hn
  by_cases hz' : Avoids P r z n
  · exact mem_union_left _ (mem_filter.2 ⟨hnI, hz'⟩)
  · apply mem_union_right
    unfold Avoids at hz'
    push Not at hz'
    obtain ⟨p, hpP, hpp, hpz, hnp⟩ := hz'
    have hps : Real.sqrt N < p := by
      by_contra h
      exact hav p hpP hpp (not_lt.1 h) hnp
    refine mem_biUnion.2 ⟨p, mem_filter.2 ⟨?_, hps, hpP⟩, mem_filter.2 ⟨hnI, hnp, hav⟩⟩
    rw [mem_primesLe (le_trans (Real.sqrt_nonneg _) hz)]
    exact ⟨hpp, hpz⟩

/-- **Estimate (2)** of the sparse-gaps note, for `√N ≤ z ≤ N^{3/5}`. -/
theorem survivors_beyond (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ C2 N2 : ℝ, 0 < C2 ∧ ∀ N : ℕ, N2 ≤ N → ∀ (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ) (z : ℝ),
      Real.sqrt N ≤ z → z ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
        (survivors N a P r (Real.sqrt N) : ℝ) -
            C2 * (N * Vsel P (Real.sqrt N) / Real.log N) * (Real.log (z / Real.sqrt N) + 1) ≤
          survivors N a P r z := by
  classical
  obtain ⟨CA, NA, hCA, hA⟩ := classSurv_bound hM hI
  obtain ⟨Cr, hCr, hR⟩ := recip_interval_le hM
  refine ⟨2 * CA * max Cr 1, max NA (Real.exp (2 * (max Cr 1) + 2)), by positivity, ?_⟩
  intro N hN a P r z hz1 hz2
  have hNA : NA ≤ N := le_trans (le_max_left _ _) hN
  have hNe : Real.exp (2 * (max Cr 1) + 2) ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (exp_pos _) hNe
  set L := Real.log N
  have hL : 2 * (max Cr 1) + 2 ≤ L := by
    simp only [L]; rw [← Real.log_exp (2 * (max Cr 1) + 2)]
    exact Real.log_le_log (exp_pos _) hNe
  have hm1 : 1 ≤ max Cr 1 := le_max_right _ _
  have hLpos : 0 < L := by linarith
  have hls : Real.log (Real.sqrt N) = L / 2 := Real.log_sqrt hNpos.le
  have hs2 : 2 ≤ Real.sqrt N := by
    have : 1 ≤ Real.log (Real.sqrt N) := by rw [hls]; linarith
    have h := Real.add_one_le_exp (Real.log (Real.sqrt N))
    rw [Real.exp_log (Real.sqrt_pos.2 hNpos)] at h
    linarith
  set T := (primesLe z).filter (fun p : ℕ => Real.sqrt N < p ∧ p ∈ P)
  have hU := survivors_sqrt_le N a P r hz1
  have hUr : (survivors N a P r (Real.sqrt N) : ℝ) ≤ survivors N a P r z +
      ∑ p ∈ T, (classSurv N a P r p : ℝ) := by exact_mod_cast hU
  have hzpos : 0 < z := lt_of_lt_of_le (by linarith) hz1
  have hT : ∑ p ∈ T, (classSurv N a P r p : ℝ) ≤
      CA * N * Vsel P (Real.sqrt N) * ∑ p ∈ T, 1 / (p : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum; intro p hp
    obtain ⟨hp1, hp2, _⟩ := mem_filter.1 hp
    rw [mem_primesLe hzpos.le] at hp1
    refine le_trans (hA N hNA a P r p hp1.1 hp2 (le_trans hp1.2 hz2)) (le_of_eq ?_)
    ring
  have hT2 : ∑ p ∈ T, 1 / (p : ℝ) ≤
      ∑ p ∈ (primesLe z).filter (fun p : ℕ => Real.sqrt N < p), 1 / (p : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨h1, h2, _⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨h1, h2⟩
    · intro p _ _; positivity
  have hR' := hR (Real.sqrt N) z hs2 hz1 (by rw [hls]; linarith [le_max_left Cr 1])
  rw [hls] at hR'
  have hlz : Real.log (Real.log z / (L / 2)) ≤ 2 / L * Real.log (z / Real.sqrt N) := by
    have hlz0 : 0 < Real.log z := by
      have := Real.log_le_log (by linarith) hz1; rw [hls] at this; linarith
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.log z / (L / 2) by positivity)
    rw [Real.log_div hzpos.ne' (Real.sqrt_pos.2 hNpos).ne', hls]
    have e : Real.log z / (L / 2) - 1 = 2 / L * (Real.log z - L / 2) := by field_simp
    linarith
  have hsum : ∑ p ∈ T, 1 / (p : ℝ) ≤ 2 * max Cr 1 / L * (Real.log (z / Real.sqrt N) + 1) := by
    have h1 : Cr / (L / 2) ≤ 2 * max Cr 1 / L := by
      rw [div_le_div_iff₀ (by positivity) hLpos]; nlinarith [le_max_left Cr 1]
    have h2 : 0 ≤ Real.log (z / Real.sqrt N) := by
      apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith
    have h3 : 2 / L * Real.log (z / Real.sqrt N) ≤
        2 * max Cr 1 / L * Real.log (z / Real.sqrt N) := by
      apply mul_le_mul_of_nonneg_right _ h2
      exact div_le_div_of_nonneg_right (by linarith) hLpos.le
    have e : 2 * max Cr 1 / L * (Real.log (z / Real.sqrt N) + 1) =
        2 * max Cr 1 / L * Real.log (z / Real.sqrt N) + 2 * max Cr 1 / L := by ring
    linarith
  have hV := (Vsel_pos P (Real.sqrt N)).le
  have hfin : CA * N * Vsel P (Real.sqrt N) * ∑ p ∈ T, 1 / (p : ℝ) ≤
      2 * CA * max Cr 1 * (N * Vsel P (Real.sqrt N) / L) * (Real.log (z / Real.sqrt N) + 1) := by
    have := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ CA * N * Vsel P (Real.sqrt N) by positivity)
    refine le_trans this (le_of_eq ?_)
    field_simp
  linarith

/-- **Estimate (3)** of the sparse-gaps note: `M ≥ L e^{-K} / (2 e²) - C`. -/
theorem Momit_ge (hM : MertensProductTheorem) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (N : ℕ) (P : Finset ℕ) (K : ℝ), 0 ≤ K →
      ∑ p ∈ P.filter Nat.Prime, 1 / (p : ℝ) ≤ K →
        Real.log N * Real.exp (-K) / (2 * Real.exp 2) - Cm ≤ Momit P (Real.sqrt N) := by
  classical
  obtain ⟨Cg, hCg, hR⟩ := recip_interval_ge hM
  refine ⟨max Cg 1, le_trans zero_le_one (le_max_right _ _), ?_⟩
  intro N P K hK hPK
  set ε := Real.log N * Real.exp (-K) / (2 * Real.exp 2)
  have hM0 := Momit_nonneg P (Real.sqrt N)
  by_cases hε : ε < max Cg 1
  · linarith
  push Not at hε
  have hε1 : 1 ≤ ε := le_trans (le_max_right _ _) hε
  have hεC : Cg ≤ ε := le_trans (le_max_left _ _) hε
  have hE2 : (0 : ℝ) < 2 * Real.exp 2 := by positivity
  have hLpos : 0 < Real.log N := by
    by_contra h
    push Not at h
    have : ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (exp_pos _).le) hE2.le
    linarith
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg N)
    rw [this, Real.log_zero] at hLpos; linarith
  set u := Real.exp ε
  have hu2 : 2 ≤ u := by have := Real.add_one_le_exp ε; linarith
  have hls : Real.log (Real.sqrt N) = Real.log N / 2 := Real.log_sqrt hNpos.le
  have hεL : ε ≤ Real.log N / 2 := by
    have h1 : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 2 ≤ 2 * Real.exp 2 := by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); linarith
    simp only [ε]
    rw [div_le_div_iff₀ hE2 (by norm_num)]
    nlinarith
  have hus : u ≤ Real.sqrt N := by
    rw [← Real.exp_log (Real.sqrt_pos.2 hNpos), hls]
    exact Real.exp_le_exp.2 hεL
  have hR' := hR u (Real.sqrt N) hu2 hus (by simp only [u]; rw [Real.log_exp]; exact hεC)
  simp only [u] at hR'
  rw [Real.log_exp, hls] at hR'
  have hratio : Real.log (Real.log N / 2 / ε) = K + 2 := by
    have e : Real.log N / 2 / ε = Real.exp (K + 2) := by
      simp only [ε]
      rw [Real.exp_add]
      have : Real.exp (-K) * Real.exp K = 1 := by rw [← Real.exp_add]; simp
      field_simp
      nlinarith [this]
    rw [e, Real.log_exp]
  rw [hratio] at hR'
  have hCε : Cg / ε ≤ 1 := by rw [div_le_one (by linarith)]; exact hεC
  set F := (primesLe (Real.sqrt N)).filter (fun p : ℕ => Real.exp ε < p)
  have hsplit := sum_filter_add_sum_filter_not F (· ∈ P) (fun p : ℕ => 1 / (p : ℝ))
  have hin : ∑ p ∈ F.filter (· ∈ P), 1 / (p : ℝ) ≤ K := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity) hPK
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨h2, Nat.prime_of_mem_primesBelow (mem_filter.1 h1).1⟩
  have hout : 1 ≤ ∑ p ∈ F.filter (· ∉ P), 1 / (p : ℝ) := by linarith
  have hsub : F.filter (· ∉ P) ⊆ (primesLe (Real.sqrt N)).filter (· ∉ P) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
  have hMom : Momit P (Real.sqrt N) = ∑ q ∈ (primesLe (Real.sqrt N)).filter (· ∉ P),
      Real.log q / q := by unfold Momit; rfl
  have h1 : ∑ p ∈ F.filter (· ∉ P), Real.log p / p ≤ Momit P (Real.sqrt N) := by
    rw [hMom]
    exact sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
      div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)
  have h2 : ε * ∑ p ∈ F.filter (· ∉ P), 1 / (p : ℝ) ≤ ∑ p ∈ F.filter (· ∉ P), Real.log p / p := by
    rw [mul_sum]
    apply sum_le_sum; intro p hp
    have hpu := (mem_filter.1 (mem_filter.1 hp).1).2
    have hp0 : (0 : ℝ) < p := lt_trans (exp_pos _) hpu
    have : ε ≤ Real.log p := by
      rw [← Real.log_exp ε]; exact Real.log_le_log (exp_pos _) hpu.le
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right this hp0.le
  have h3 : ε ≤ ε * ∑ p ∈ F.filter (· ∉ P), 1 / (p : ℝ) := by nlinarith
  have h4 : (0 : ℝ) ≤ max Cg 1 := le_trans zero_le_one (le_max_right _ _)
  linarith

end ErdosRuzsaPrimeCovers
