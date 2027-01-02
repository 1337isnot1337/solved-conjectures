import Conjectures.ErdosRuzsaPrimeCovers.Loss

/-!
# Auxiliary steps for the summation of section 4
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The omitted mass up to `√N` splits at the cube root:
`M ≤ M' + 16 + ∑_{N^{1/3} ≤ p ≤ √N, p ∉ P} log p / p`. -/
theorem Momit_split {N : ℕ} (hL : 1800 ≤ Real.log N) (P : Finset ℕ) :
    Momit P (Real.sqrt N) ≤ Mcube N P + 16 +
      ∑ p ∈ ((Ioc (⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1) ⌊Real.sqrt N⌋₊).filter Nat.Prime).filter
        (· ∉ P), Real.log p / p := by
  classical
  obtain ⟨_, hA1, _, _, _, _, _, _, _⟩ := range_facts hL
  set a' := ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1
  set m0 := ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊
  set b' := ⌊Real.sqrt N⌋₊
  have hnn : ∀ q : ℕ, 0 ≤ Real.log q / q := fun q =>
    div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)
  set F := (primesLe (Real.sqrt N)).filter (· ∉ P)
  have hM : Momit P (Real.sqrt N) = ∑ q ∈ F, Real.log q / q := by
    unfold Momit; rfl
  rw [hM, ← sum_filter_add_sum_filter_not F (fun q => q ≤ a')]
  have h1 : ∑ q ∈ F.filter (fun q => q ≤ a'), Real.log q / q ≤ Mcube N P + 16 := by
    have hsub : F.filter (fun q => q ≤ a') ⊆ (Nat.primesBelow m0).filter (· ∉ P) := by
      intro q hq
      obtain ⟨hqF, hqa⟩ := mem_filter.1 hq
      obtain ⟨hq1, hq2⟩ := mem_filter.1 hqF
      refine mem_filter.2 ⟨?_, hq2⟩
      have hqp : q.Prime := Nat.prime_of_mem_primesBelow hq1
      rw [Nat.mem_primesBelow]; exact ⟨by omega, hqp⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hnn q) ?_
    rw [← sum_filter_add_sum_filter_not ((Nat.primesBelow m0).filter (· ∉ P))
      (fun q : ℕ => 14 ≤ Real.log q)]
    have e : ((Nat.primesBelow m0).filter (· ∉ P)).filter (fun q : ℕ => 14 ≤ Real.log q) =
        (Nat.primesBelow m0).filter (fun q : ℕ => q ∉ P ∧ 14 ≤ Real.log q) := by
      rw [filter_filter]
    have hMc : Mcube N P = ∑ q ∈ (Nat.primesBelow m0).filter
        (fun q : ℕ => q ∉ P ∧ 14 ≤ Real.log q), Real.log q / q := by
      unfold Mcube; rfl
    rw [e, ← hMc]
    have hsub2 : ((Nat.primesBelow m0).filter (· ∉ P)).filter (fun q : ℕ => ¬ 14 ≤ Real.log q) ⊆
        primesLe (exp 14) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
      have hqp := Nat.prime_of_mem_primesBelow (mem_filter.1 hq1).1
      rw [mem_primesLe (exp_pos _).le]
      refine ⟨hqp, ?_⟩
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      rw [← Real.exp_log hq0]
      exact Real.exp_le_exp.2 (not_le.1 hq2).le
    have h16 := logSum_primesLe_le (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 14))
    rw [Real.log_exp] at h16
    have := sum_le_sum_of_subset_of_nonneg hsub2 fun q _ _ => hnn q
    linarith
  have h2 : ∑ q ∈ F.filter (fun q => ¬ q ≤ a'), Real.log q / q ≤
      ∑ p ∈ ((Ioc a' b').filter Nat.Prime).filter (· ∉ P), Real.log p / p := by
    apply sum_le_sum_of_subset_of_nonneg _ fun q _ _ => hnn q
    intro q hq
    obtain ⟨hqF, hqa⟩ := mem_filter.1 hq
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hqF
    have hq1' : q ∈ Nat.primesBelow (b' + 1) := hq1
    rw [Nat.mem_primesBelow] at hq1'
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, hq1'.2⟩, hq2⟩
  linarith

/-- Arithmetic of the summation. -/
theorem aux_sum {B0 SD N t S1 S2 S3 α γ c4 Mp Sm Cb C4 l2 : ℝ}
    (hB0 : N * t * (2 * l2 - Cb * t) ≤ B0)
    (hSD : SD ≤ N * S1 - N * α * S2 - N * (c4 * t) * S3 + N * γ * S2)
    (hS1 : S1 ≤ (2 * l2 + 84 * t) * t) (hS2a : 1 / 6 ≤ S2) (hS2b : S2 ≤ 1) (hS3 : 2 * t * Sm ≤ S3)
    (hα : α = c4 * Mp * t ^ 2) (hγ : γ = C4 * t ^ 2) (hN : 0 ≤ N) (ht : 0 ≤ t) (hc4 : 0 ≤ c4)
    (hMp : 0 ≤ Mp) (hC4 : 0 ≤ C4) (hSm : 0 ≤ Sm) :
    N * t ^ 2 * (c4 / 6 * (Mp + Sm) - (Cb + 84 + C4)) ≤ B0 - SD := by
  subst hα hγ
  have hα0 : 0 ≤ c4 * Mp * t ^ 2 := by positivity
  have hγ0 : 0 ≤ C4 * t ^ 2 := by positivity
  have e1 : N * (c4 * Mp * t ^ 2) * (1 / 6) ≤ N * (c4 * Mp * t ^ 2) * S2 :=
    mul_le_mul_of_nonneg_left hS2a (by positivity)
  have e2 : N * (C4 * t ^ 2) * S2 ≤ N * (C4 * t ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left hS2b (by positivity)
  have e3 : N * (c4 * t) * (2 * t * Sm) ≤ N * (c4 * t) * S3 :=
    mul_le_mul_of_nonneg_left hS3 (by positivity)
  have e4 : N * S1 ≤ N * ((2 * l2 + 84 * t) * t) := mul_le_mul_of_nonneg_left hS1 hN
  have e5 : 0 ≤ N * t ^ 2 * c4 * Sm := by positivity
  linarith

/-- The last step: from the expected count to the survivors. -/
theorem aux_end {A Pim V N t X C0 B : ℝ} (hPim : 0 < Pim) (hB : B = A * Pim)
    (hBX : N * t ^ 2 * X ≤ B) (hV : V * Pim ≤ 2 * C0 * t) (hN : 0 ≤ N) (ht : 0 ≤ t)
    (hX : 0 ≤ X) (hC0 : 0 < C0) : N * V * t * X / (2 * C0) ≤ A := by
  have h1 : N * V * t * X / (2 * C0) * Pim = (N * t * X / (2 * C0)) * (V * Pim) := by ring
  have h2 : (N * t * X / (2 * C0)) * (V * Pim) ≤ (N * t * X / (2 * C0)) * (2 * C0 * t) :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  have h3 : (N * t * X / (2 * C0)) * (2 * C0 * t) = N * t ^ 2 * X := by field_simp
  have h4 : N * V * t * X / (2 * C0) * Pim ≤ A * Pim := by
    rw [h1, ← hB]; linarith
  exact le_of_mul_le_mul_right h4 hPim

end ErdosRuzsaPrimeCovers
