import Conjectures.Erdos866PairwiseSums.Dichotomy

/-!
# Erdős #866: seven summands reduce to five

Formalization of the reduction theorem (the "Reduction" display and the general comparison)
of `results/erdos-866-pairwise-sums/README.md`.  This is not the whole headline result of that
page: the rigidity statements of `results/erdos-866-pairwise-sums/rigidity.md` (a single residue
class modulo four for extremal sets, stability near the maximum, boundedly many missing odd
numbers, `g_7(N) = F_5(⌈N/2⌉) + O(1)`) are not formalized, and the upper bound for seven
summands is conditional on the published lower bound `T_7(N) ≫ N^{2/3}` (hypothesis `hlower`).

Definitions (`Erdos866PairwiseSums.Basic`): `pos = false` is `D = ℤ` (van Doorn's `g_k`),
`pos = true` is `D = ℤ_{>0}` (van Doorn's `h_k`); `T pos k N` is the threshold `T_k(N)`
(characterized by `T_spec`), and `F pos s n` is `F_s(n)`.

Proved here, for both conventions:
* `F_add_one_le_T` : `F_s(⌈N/2⌉) + 1 ≤ T_{s+2}(N)` for every `s ≥ 2` and `N`;
* `T_le_F_add` : `T_{s+2}(N) ≤ F_s(N) + O_s(1)` for `s ≥ 4`;
* `seven_dichotomy` (unconditional) : every `A ⊆ [1,2N]` avoiding seven summands has
  `|A| ≤ N + max(C √N log(2N), F_5(⌈N/2⌉) + C log(2N))`;
* `T7_le_F5_add_log_of_lower` : assuming the published lower bound `T_7(N) ≫ N^{2/3}`
  (Koch, Theorem 3; mnn31) as an explicit hypothesis,
  `T_7(N) ≤ F_5(⌈N/2⌉) + O(log 2N)`;
* `erdos866_seven_reduction` : the two-sided statement
  `F_5(⌈N/2⌉) + 1 ≤ T_7(N) ≤ F_5(⌈N/2⌉) + O(log 2N)` under the same hypothesis.
-/

namespace Erdos866PairwiseSums

open Finset

/-- `C √N log(2N) + 1 < c N^{2/3}` for all large `N`. -/
lemma eventually_dominated (C0 c : ℝ) (hC0 : 0 ≤ C0) (hc : 0 < c) :
    ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
      C0 * √(N : ℝ) * Real.log (2 * N) + 1 < c * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  set K : ℝ := 24 * C0 + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨⌈(K / c) ^ 12⌉₊ + 1, ?_⟩
  intro N hN
  have hNbig : (K / c) ^ 12 < (N : ℝ) := by
    have h1 : (K / c) ^ 12 ≤ (⌈(K / c) ^ 12⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(K / c) ^ 12⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hN
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by linarith
  -- `log(2N) ≤ 24 N^{1/12}`
  have hlog : Real.log (2 * N) ≤ 24 * (N : ℝ) ^ ((1 : ℝ) / 12) := by
    have h1 := Real.log_le_rpow_div (x := 2 * (N : ℝ)) (ε := 1 / 12) (by positivity) (by norm_num)
    have h2 : (2 * (N : ℝ)) ^ ((1 : ℝ) / 12) = 2 ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 12) :=
      Real.mul_rpow (by norm_num) hN0.le
    have h3 : (2 : ℝ) ^ ((1 : ℝ) / 12) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 12) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h4 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_nonneg hN0.le _
    rw [h2] at h1
    have : 2 ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 12) / (1 / 12) ≤
        24 * (N : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    linarith
  have hsq : √(N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hp1 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 12) = (N : ℝ) ^ ((7 : ℝ) / 12) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hp2 : (N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((7 : ℝ) / 12) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 12) := Real.one_le_rpow hN1 (by norm_num)
  have hlhs : C0 * √(N : ℝ) * Real.log (2 * N) + 1 ≤ K * (N : ℝ) ^ ((7 : ℝ) / 12) := by
    have h1 : C0 * √(N : ℝ) * Real.log (2 * N) ≤ C0 * √(N : ℝ) * (24 * (N : ℝ) ^ ((1 : ℝ) / 12)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : C0 * √(N : ℝ) * (24 * (N : ℝ) ^ ((1 : ℝ) / 12)) =
        24 * C0 * (N : ℝ) ^ ((7 : ℝ) / 12) := by
      rw [hsq, ← hp1]; ring
    rw [hK]
    nlinarith
  have hroot : K / c < (N : ℝ) ^ ((1 : ℝ) / 12) := by
    by_contra hle
    push Not at hle
    have h1 : (N : ℝ) = ((N : ℝ) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    have h2 : ((N : ℝ) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) ≤ (K / c) ^ 12 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hle 12
    linarith
  have h7 : 0 < (N : ℝ) ^ ((7 : ℝ) / 12) := Real.rpow_pos_of_pos hN0 _
  have : K * (N : ℝ) ^ ((7 : ℝ) / 12) < c * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← hp2]
    have : K < c * (N : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [div_lt_iff₀ hc] at hroot; linarith
    nlinarith
  linarith

/-- **Upper half of the reduction for seven summands.**  Assume the published lower bound
`T_7(N) ≥ c N^{2/3}` for `N ≥ N₀` (Koch, Theorem 3, or the cubic-field construction of mnn31),
which is not formalized here and enters only as the hypothesis `hlower`.  Then
`T_7(N) ≤ F_5(⌈N/2⌉) + C log(2N)` for all `N ≥ 1`. -/
theorem T7_le_F5_add_log_of_lower (pos : Bool)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      c * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ T pos 7 N) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → (T pos 7 N : ℝ) ≤ F pos 5 ((N + 1) / 2) + C * Real.log (2 * N) := by
  obtain ⟨C0, hC0, hdich⟩ := seven_dichotomy
  obtain ⟨c, hc, N0, hN0⟩ := hlower
  obtain ⟨N1, hN1⟩ := eventually_dominated C0 c hC0 hc
  set N2 := max N0 N1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C0 * √(N2 : ℝ) + C0 + 1 / Real.log 2, ?_⟩
  intro N hN
  obtain ⟨A, hA, hav, hc'⟩ := exists_maxAvoid pos (by norm_num : 2 ≤ 7) N
  have hbound := hdich pos N A hN hA hav
  have hT : (T pos 7 N : ℝ) = A.card - N + 1 := by
    unfold T; rw [hc']; push_cast; ring
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * N) := by linarith
  have hone : (1 : ℝ) ≤ 1 / Real.log 2 * Real.log (2 * N) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hl2]; linarith
  have hX0 : 0 ≤ C0 * √(N : ℝ) * Real.log (2 * N) := by positivity
  have hY0 : 0 ≤ (F pos 5 ((N + 1) / 2) : ℝ) + C0 * Real.log (2 * N) := by positivity
  have hextra : 0 ≤ C0 * √(N2 : ℝ) * Real.log (2 * N) := by positivity
  by_cases hlarge : N2 ≤ N
  · rcases le_max_iff.1 (show (A.card : ℝ) - N ≤ max (C0 * √(N : ℝ) * Real.log (2 * N))
        ((F pos 5 ((N + 1) / 2) : ℝ) + C0 * Real.log (2 * N)) by linarith) with h | h
    · exfalso
      have h1 := hN1 N (le_trans (le_max_right _ _) hlarge)
      have h2 := hN0 N (le_trans (le_max_left _ _) hlarge)
      linarith
    · nlinarith
  · push Not at hlarge
    have hsq : √(N : ℝ) ≤ √(N2 : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hlarge.le)
    have hX : C0 * √(N : ℝ) * Real.log (2 * N) ≤ C0 * √(N2 : ℝ) * Real.log (2 * N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC0) hlog0
    have hmax : max (C0 * √(N : ℝ) * Real.log (2 * N))
        ((F pos 5 ((N + 1) / 2) : ℝ) + C0 * Real.log (2 * N)) ≤
        C0 * √(N : ℝ) * Real.log (2 * N) + ((F pos 5 ((N + 1) / 2) : ℝ) + C0 * Real.log (2 * N)) :=
      max_le (by linarith) (by linarith)
    nlinarith

/-- **Erdős #866, seven summands (the reduction theorem of the result page).**  For either convention
(`pos = false`: integer summands, `g_7`; `pos = true`: positive summands, `h_7`), under the
published lower bound `T_7(N) ≫ N^{2/3}` taken as the hypothesis `hlower`,
`F_5(⌈N/2⌉) + 1 ≤ T_7(N) ≤ F_5(⌈N/2⌉) + O(log 2N)`.  The lower inequality is unconditional. -/
theorem erdos866_seven_reduction (pos : Bool)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      c * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ T pos 7 N) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (F pos 5 ((N + 1) / 2) : ℝ) + 1 ≤ T pos 7 N ∧
      (T pos 7 N : ℝ) ≤ F pos 5 ((N + 1) / 2) + C * Real.log (2 * N) := by
  obtain ⟨C, hC⟩ := T7_le_F5_add_log_of_lower pos hlower
  refine ⟨C, fun N hN => ⟨?_, hC N hN⟩⟩
  have := F_add_one_le_T pos (by norm_num : 2 ≤ 5) N
  exact_mod_cast this

/-- **General comparison** (both halves): for `s ≥ 4`,
`F_s(⌈N/2⌉) + 1 ≤ T_{s+2}(N) ≤ F_s(N) + O_s(1)`. -/
theorem general_comparison (s : ℕ) (hs : 4 ≤ s) : ∃ C : ℝ, ∀ (pos : Bool) (N : ℕ),
    (F pos s ((N + 1) / 2) : ℝ) + 1 ≤ T pos (s + 2) N ∧
    (T pos (s + 2) N : ℝ) ≤ F pos s N + C := by
  obtain ⟨C, hC⟩ := T_le_F_add s hs
  refine ⟨C, fun pos N => ⟨?_, hC pos N⟩⟩
  have := F_add_one_le_T pos (by omega : 2 ≤ s) N
  exact_mod_cast this

end Erdos866PairwiseSums

