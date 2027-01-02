import Conjectures.ErdosRuzsaPrimeCovers.PerPrime

/-!
# Estimate (3): the expected count at the cube root

`(N/L)(2 log 2 - O(1/L)) ≤ B₀ ≤ (N/L)(2 + O(1/L))`, from Iwaniec's linear sieve at `s = 3`
(through `sieve_bounds`) and Mertens' product theorem.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- **Estimate (3).** -/
theorem cube_bounds (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ),
      (N / Real.log N) * (2 * Real.log 2 - C / Real.log N) ≤
          Bm N a P r ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ ∧
        Bm N a P r ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ ≤ (N / Real.log N) * (2 + C / Real.log N) := by
  classical
  obtain ⟨C1, y0, hs⟩ := sieve_bounds hI
  obtain ⟨C2, hC2, hm⟩ := mertens_strict hM
  set K1 := |C1|
  have hK1 : 0 ≤ K1 := abs_nonneg _
  refine ⟨6 * C2 + 3 * K1 * (1 + 3 * C2), max y0 27, by positivity, ?_⟩
  intro N hN a P r
  have hN27 : (27 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hNy : y0 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N
  have hL1 : 1 ≤ L := by
    have : Real.log 27 ≤ L := Real.log_le_log (by norm_num) hN27
    have h3 : (1 : ℝ) ≤ Real.log 27 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hLpos : 0 < L := by linarith
  set z := (N : ℝ) ^ (1 / 3 : ℝ)
  have hlz : Real.log z = L / 3 := by
    simp only [z, L]; rw [Real.log_rpow hNpos]; ring
  have hz3 : 3 ≤ z := by
    have hzpos : 0 < z := Real.rpow_pos_of_pos hNpos _
    have : Real.log 3 ≤ Real.log z := by
      rw [hlz]
      have : Real.log 27 = 3 * Real.log 3 := by
        rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_le_log (by norm_num) hN27
      linarith
    exact (Real.log_le_log_iff (by norm_num) hzpos).1 this
  obtain ⟨hlo, hhi⟩ := hs N hNy a P r
  have hmz := hm z hz3
  rw [hlz] at hmz
  set V := Vb z
  set g := Real.exp eulerMascheroniConstant
  have hg1 : 1 ≤ g := one_le_expγ
  have hV0 : 0 < V := Vb_pos z
  set t := V * g * (L / 3)
  have ht : |t - 1| ≤ C2 / (L / 3) := hmz
  rw [abs_le] at ht
  have e3 : C2 / (L / 3) = 3 * C2 / L := by field_simp
  rw [e3] at ht
  have hC2L : 3 * C2 / L ≤ 3 * C2 := div_le_self (by positivity) hL1
  have hVt : V = 3 * t / (g * L) := by simp only [t]; field_simp
  have ht0 : 0 < t := by simp only [t]; positivity
  have hVle : V ≤ 3 * t / L := by
    rw [hVt]
    apply div_le_div_of_nonneg_left (by linarith) hLpos
    nlinarith
  have hB : Bm N a P r ⌈z⌉₊ = (((Ioc a (a + N)).filter (fun n => ∀ q ∈ Nat.primesBelow ⌈z⌉₊,
      q ∈ P → ¬ n ≡ r q [ZMOD q])).card : ℝ) *
      ∏ q ∈ (Nat.primesBelow ⌈z⌉₊).filter (· ∉ P), (1 - 1 / (q : ℝ)) := by
    unfold Bm Acnt Pim; congr 2
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [hB]
    refine le_trans ?_ hlo
    have h1 : (N : ℝ) * V * (2 * g * Real.log 2 / 3 - K1 / L) ≤
        (N : ℝ) * V * (2 * g * Real.log 2 / 3 - C1 / L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : C1 ≤ K1 := le_abs_self C1
      have : C1 / L ≤ K1 / L := div_le_div_of_nonneg_right this hLpos.le
      linarith
    refine le_trans ?_ h1
    have e : (N : ℝ) * V * (2 * g * Real.log 2 / 3 - K1 / L) =
        (N / L) * (2 * Real.log 2 * t - V * K1) := by
      simp only [t]; field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hVK : V * K1 ≤ 3 * (1 + 3 * C2) * K1 / L := by
      have : V ≤ 3 * (1 + 3 * C2) / L := le_trans hVle
        (div_le_div_of_nonneg_right (by linarith) hLpos.le)
      calc V * K1 ≤ 3 * (1 + 3 * C2) / L * K1 := mul_le_mul_of_nonneg_right this hK1
        _ = _ := by ring
    have h2 : 2 * Real.log 2 * (1 - 3 * C2 / L) ≤ 2 * Real.log 2 * t :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
    have h3 : 2 * Real.log 2 * (3 * C2 / L) ≤ 6 * C2 / L := by
      rw [show 6 * C2 / L = 2 * (3 * C2 / L) by ring]
      have : 0 ≤ 3 * C2 / L := by positivity
      nlinarith
    have e2 : (6 * C2 + 3 * K1 * (1 + 3 * C2)) / L = 6 * C2 / L + 3 * (1 + 3 * C2) * K1 / L := by
      field_simp
    rw [e2]
    nlinarith
  · rw [hB]
    refine le_trans hhi ?_
    have h1 : (N : ℝ) * V * (2 * g / 3 + C1 / L) ≤ (N : ℝ) * V * (2 * g / 3 + K1 / L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : C1 ≤ K1 := le_abs_self C1
      have : C1 / L ≤ K1 / L := div_le_div_of_nonneg_right this hLpos.le
      linarith
    refine le_trans h1 ?_
    have e : (N : ℝ) * V * (2 * g / 3 + K1 / L) = (N / L) * (2 * t + V * K1) := by
      simp only [t]; field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hVK : V * K1 ≤ 3 * (1 + 3 * C2) * K1 / L := by
      have : V ≤ 3 * (1 + 3 * C2) / L := le_trans hVle
        (div_le_div_of_nonneg_right (by linarith) hLpos.le)
      calc V * K1 ≤ 3 * (1 + 3 * C2) / L * K1 := mul_le_mul_of_nonneg_right this hK1
        _ = _ := by ring
    have e2 : (6 * C2 + 3 * K1 * (1 + 3 * C2)) / L = 6 * C2 / L + 3 * (1 + 3 * C2) * K1 / L := by
      field_simp
    rw [e2]
    have : 2 * t ≤ 2 + 6 * C2 / L := by
      have := ht.2
      rw [show 6 * C2 / L = 2 * (3 * C2 / L) by ring]; linarith
    linarith

end ErdosRuzsaPrimeCovers
