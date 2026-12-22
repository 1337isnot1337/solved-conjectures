import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleFiveClique
import Conjectures.RainbowSevenCycleBipartite
import Conjectures.RainbowSevenCycleQualStab
import Conjectures.RainbowSevenCycleStabCorePaths
import Conjectures.RainbowSevenCycleStabPaths
import Conjectures.RainbowSevenCycleStabCharge
import Conjectures.RainbowSevenCycleStabCore
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified linear stability and threshold consequences (`PROOF.md` §§3–6, `EXACT.md` §2.4)

Exports all five main stability and threshold theorems:
- `unified_linear_stability_of_cleaning`
- `threshold_linear_stability_of_cleaning`
- `threshold_above_compatible_family_of_cleaning`
- `threshold_palette_linear_error_of_cleaning`
- `threshold_qualitative_stability_of_cleaning`.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical


/-! ## 4. Main exported stability and threshold theorems (`PROOF.md` §§3–6, `EXACT.md` §2) -/

/-- **Unified Linear Stability Theorem (`PROOF.md` Main Theorem + `EXACT.md` §2.4)**:
assuming `hclean : WalkToCycleCleaningProp`, there exist universal constants `c₀, c, C > 0`
such that for all `n`, all odd `ℓ` with `7 ≤ ℓ ≤ c₀ * n`, and every `G : SimpleGraph (Fin n)`
with `G.edgeFinset.card = n ^ 2 / 4 + 1`,
`n² / 8 + c * D(G) - C * n ≤ k_ℓ(G)`. -/
theorem unified_linear_stability_of_cleaning (hclean : WalkToCycleCleaningProp) :
    ∃ (c₀ c C : ℝ), 0 < c₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (n ℓ : ℕ) (G : SimpleGraph (Fin n)),
        7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c₀ * (n : ℝ) →
        G.edgeFinset.card = n ^ 2 / 4 + 1 →
        (n : ℝ) ^ 2 / 8 + c * (twoCliqueEditDist G : ℝ) - C * (n : ℝ) ≤
          (maxCompatible G ℓ : ℝ) := by
  let K : ℕ := 2080
  obtain ⟨αK, hαK_eq⟩ : ∃ αK : ℝ, αK = (1 / 2 : ℝ) ^ K := ⟨(1 / 2 : ℝ) ^ K, rfl⟩
  have hαK_pos : 0 < αK := by rw [hαK_eq]; exact pow_pos (by norm_num) K
  -- Choose `z₀ > 0` small enough for ALL side inequalities in `linear_stab_core_contradiction`!
  let z₀ : ℝ := min (1 / 10 ^ 8) (min (1 / 2000000) ((K : ℝ) ^ 4 * αK ^ 4 / (10 ^ 8)))
  have hz₀_pos : 0 < z₀ := by positivity
  have hz₀_1 : z₀ ≤ 1 / 10 ^ 8 := min_le_left _ _
  have hz₀_2 : z₀ ≤ 1 / 2000000 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hz₀_3 : z₀ ≤ (K : ℝ) ^ 4 * αK ^ 4 / (10 ^ 8) := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨δ_q, c₀_q, n₀_q, hδ_q_pos, hc₀_q_pos, hqual⟩ :=
    unified_qualitative_stability_of_cleaning hclean z₀ hz₀_pos
  let c₀ : ℝ := min c₀_q (1 / 100)
  have hc₀_pos : 0 < c₀ := by positivity
  let c : ℝ := min (1 / 100) δ_q
  have hc_pos : 0 < c := by positivity
  let n₀ : ℕ := max 400 (max n₀_q (Nat.ceil (100000 / αK ^ 4)))
  let C : ℝ := max 200000 (n₀ : ℝ)
  have hC_pos : 0 < C := by positivity
  refine ⟨c₀, c, C, hc₀_pos, hc_pos, hC_pos, ?_⟩
  intro n ℓ G hℓ7 hℓodd hℓc₀ hedge
  by_contra hk_lt
  push Not at hk_lt
  -- Handle `n < n₀` immediately (since `C ≥ n₀` and `c ≤ 1/100`)!
  by_cases hn_lt : n < n₀
  · have hD_sq : (twoCliqueEditDist G : ℝ) ≤ (n : ℝ) ^ 2 := twoCliqueEditDist_le_sq G
    have hc_le : c ≤ 1 / 100 := min_le_left _ _
    have hn_le_C : (n : ℝ) ≤ C := le_trans (by exact_mod_cast le_of_lt hn_lt) (le_max_right _ _)
    have hk_nn : (0 : ℝ) ≤ (maxCompatible G ℓ : ℝ) := Nat.cast_nonneg _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push Not at hn_lt
    have hn400 : 400 ≤ n := le_trans (le_max_left _ _) hn_lt
    have hn_q : n₀_q ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_lt
    have hn_α : 100000 / αK ^ 4 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_lt)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hℓ_c₀q : (ℓ : ℝ) ≤ c₀_q * (n : ℝ) :=
      le_trans hℓc₀ (mul_le_mul_of_nonneg_right (min_le_left c₀_q (1 / 100)) (le_of_lt hn_pos))
    have hℓ_100 : (ℓ : ℝ) ≤ (n : ℝ) / 100 := by
      have := le_trans hℓc₀ (mul_le_mul_of_nonneg_right (min_le_right c₀_q (1 / 100)) (le_of_lt hn_pos))
      linarith only [this]
    -- Qualitative stability yields `D ≤ z₀ * n²`!
    have hk_qual : (maxCompatible G ℓ : ℝ) ≤ (1 / 8 + δ_q) * (n : ℝ) ^ 2 := by
      have hD_sq := twoCliqueEditDist_le_sq G
      have hc_le : c ≤ δ_q := min_le_right _ _
      nlinarith only [hk_lt, hD_sq, hc_le, hc_pos, hC_pos, hn_pos]
    have hD_le_z₀ : (twoCliqueEditDist G : ℝ) ≤ z₀ * (n : ℝ) ^ 2 :=
      hqual n ℓ G hn_q hℓ7 hℓodd hℓ_c₀q hedge hk_qual
    obtain ⟨A₀, hA₀⟩ := exists_min_twoCliqueEditDist G
    have hD_small : (twoCliqueEditDist G : ℝ) ≤ (n : ℝ) ^ 2 / 10000 := by
      nlinarith only [hD_le_z₀, hz₀_1, sq_nonneg (n : ℝ)]
    -- Larger-part bound gives `0 < D`, `n < D`, `n * d < 86 * D`!
    have hLP := larger_part_compatible_bound G A₀ hn400 hℓ7 (by linarith only [hℓ_100]) (by rwa [hA₀])
    rw [hA₀] at hLP
    have hc_100 : c ≤ 1 / 100 := min_le_left _ _
    have hC_ge : 200000 ≤ C := le_max_left _ _
    have hD_pos : (0 : ℝ) < (twoCliqueEditDist G : ℝ) := by
      have h1 : (C - 2) * (n : ℝ) < (42 + c) * (twoCliqueEditDist G : ℝ) := by
        nlinarith only [hLP, hk_lt, hn_pos, abs_nonneg ((A₀.card : ℝ) - (n : ℝ) / 2)]
      nlinarith only [h1, hC_ge, hc_100, hn_pos, hc_pos]
    have hn_lt_D : (n : ℝ) < (twoCliqueEditDist G : ℝ) := by
      have h1 : (C - 2) * (n : ℝ) < (42 + c) * (twoCliqueEditDist G : ℝ) := by
        nlinarith only [hLP, hk_lt, hn_pos, abs_nonneg ((A₀.card : ℝ) - (n : ℝ) / 2)]
      nlinarith only [h1, hC_ge, hc_100, hn_pos, hD_pos]
    have hnd : (n : ℝ) * |(A₀.card : ℝ) - (n : ℝ) / 2| < 86 * (twoCliqueEditDist G : ℝ) := by
      nlinarith only [hLP, hk_lt, hC_ge, hc_100, hn_pos, hD_pos]
    -- Dyadic threshold selection at `τ₀ = √(√z)`!
    let z : ℝ := (twoCliqueEditDist G : ℝ) / (n : ℝ) ^ 2
    have hz_pos : 0 < z := div_pos hD_pos (sq_pos_of_pos hn_pos)
    have hz_le : z ≤ z₀ := (div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr hD_le_z₀
    let τ₀ : ℝ := Real.sqrt (Real.sqrt z)
    have hτ₀_pos : 0 < τ₀ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hz_pos)
    have hτ₀_sq : τ₀ ^ 2 = Real.sqrt z := Real.sq_sqrt (Real.sqrt_nonneg z)
    have hτ₀_pow4 : τ₀ ^ 4 = z := by
      calc τ₀ ^ 4 = (τ₀ ^ 2) ^ 2 := by ring
      _ = (Real.sqrt z) ^ 2 := by rw [hτ₀_sq]
      _ = z := Real.sq_sqrt (le_of_lt hz_pos)
    obtain ⟨k, hkK, hdyad⟩ := exists_dyadic_threshold G A₀ K (by omega) hτ₀_pos
    dsimp only at hdyad
    rw [hA₀] at hdyad
    let τ : ℝ := τ₀ * ((1 / 2 : ℝ) ^ k)
    have hτ_ge : αK * τ₀ ≤ τ := by
      have hpow : αK ≤ (1 / 2 : ℝ) ^ k := by
        rw [hαK_eq]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hkK)
      calc αK * τ₀ = τ₀ * αK := mul_comm _ _
        _ ≤ τ₀ * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow (le_of_lt hτ₀_pos)
    have hτ_le_τ₀ : τ ≤ τ₀ := by
      dsimp only [τ]
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      nlinarith only [hpow, hτ₀_pos]
    have hτ_hi : τ ≤ 1 / 100 := by
      have hsq : τ₀ ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by rw [hτ₀_pow4]; linarith only [hz_le, hz₀_1]
      have h1 : τ₀ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        have h4 : (τ₀ ^ 2) ^ 2 ≤ ((1 / 100 : ℝ) ^ 2) ^ 2 := by nlinarith only [hsq]
        nlinarith only [h4, sq_nonneg τ₀]
      have h2 : τ₀ ≤ 1 / 100 := by nlinarith only [h1, hτ₀_pos]
      linarith only [hτ_le_τ₀, h2]
    have hτ_lo : 10 ≤ τ * (n : ℝ) := by
      have hpow4 : (10 : ℝ) ^ 4 ≤ (τ * (n : ℝ)) ^ 4 := by
        have h1 : (αK * τ₀ * (n : ℝ)) ^ 4 ≤ (τ * (n : ℝ)) ^ 4 := by
          have ha : 0 ≤ αK * τ₀ * (n : ℝ) := by positivity
          have hb : αK * τ₀ * (n : ℝ) ≤ τ * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hτ_ge (le_of_lt hn_pos)
          exact pow_le_pow_left₀ ha hb 4
        have h2 : (αK * τ₀ * (n : ℝ)) ^ 4 = αK ^ 4 * ((twoCliqueEditDist G : ℝ) * (n : ℝ) ^ 2) := by
          have hmul : (αK * τ₀ * (n : ℝ)) ^ 4 = αK ^ 4 * (τ₀ ^ 4 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
            generalize αK = a; ring
          rw [hmul, hτ₀_pow4]
          have hzn : z * (n : ℝ) ^ 2 = (twoCliqueEditDist G : ℝ) :=
            div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hn_pos))
          rw [hzn]
        have h3 : αK ^ 4 * (n : ℝ) ≥ 100000 := by
          have := (div_le_iff₀ (by positivity : 0 < αK ^ 4)).mp hn_α; linarith only [this]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h4 : (n : ℝ) ≤ (twoCliqueEditDist G : ℝ) * (n : ℝ) ^ 2 := by
          nlinarith only [hn_lt_D, hn1]
        have h5 : αK ^ 4 * (n : ℝ) ≤ αK ^ 4 * ((twoCliqueEditDist G : ℝ) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith only [h1, h2, h3, h5]
      have hnn : 0 ≤ τ * (n : ℝ) := by positivity
      have hsq : (10 : ℝ) ^ 2 ≤ (τ * (n : ℝ)) ^ 2 := by
        have h4 : ((10 : ℝ) ^ 2) ^ 2 ≤ ((τ * (n : ℝ)) ^ 2) ^ 2 := by linarith only [hpow4]
        nlinarith only [h4, sq_nonneg (τ * (n : ℝ))]
      nlinarith only [hsq, hnn]
    -- Check `hd_sq`, `hd_small`, `hr_sq`, `hr_small`!
    have hd_small : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 20 := by
      have h1 : (n : ℝ) * |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) * ((n : ℝ) / 20) := by
        nlinarith only [hnd, hD_small]
      exact le_of_mul_le_mul_left h1 hn_pos
    have hd_sq : 22 * ((A₀.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤ (1 / 10 : ℝ) * (twoCliqueEditDist G : ℝ) := by
      have h1 : ((n : ℝ) * |(A₀.card : ℝ) - (n : ℝ) / 2|) ^ 2 ≤ (86 * (twoCliqueEditDist G : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hnd) 2
      have h2 : (n : ℝ) ^ 2 * ((A₀.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤
          7396 * (twoCliqueEditDist G : ℝ) ^ 2 := by
        have heq1 : ((n : ℝ) * |(A₀.card : ℝ) - (n : ℝ) / 2|) ^ 2 =
            (n : ℝ) ^ 2 * ((A₀.card : ℝ) - (n : ℝ) / 2) ^ 2 := by rw [mul_pow, sq_abs]
        have heq2 : (86 * (twoCliqueEditDist G : ℝ)) ^ 2 = 7396 * (twoCliqueEditDist G : ℝ) ^ 2 := by ring
        linarith only [h1, heq1, heq2]
      have h3 : (n : ℝ) ^ 2 * (22 * ((A₀.card : ℝ) - (n : ℝ) / 2) ^ 2) ≤
          (n : ℝ) ^ 2 * ((1 / 10 : ℝ) * (twoCliqueEditDist G : ℝ)) := by
        have h22 : 22 * 7396 * z₀ ≤ 1 / 10 := by linarith only [hz₀_2]
        have hmul1 : 22 * (7396 * (twoCliqueEditDist G : ℝ) ^ 2) ≤
            (22 * 7396 * z₀) * (n : ℝ) ^ 2 * (twoCliqueEditDist G : ℝ) := by
          have : 22 * (7396 * (twoCliqueEditDist G : ℝ) ^ 2) =
              (22 * 7396) * (twoCliqueEditDist G : ℝ) * (twoCliqueEditDist G : ℝ) := by ring
          nlinarith only [this, hD_le_z₀, hD_pos]
        have hmul2 : (22 * 7396 * z₀) * (n : ℝ) ^ 2 * (twoCliqueEditDist G : ℝ) ≤
            (1 / 10 : ℝ) * (n : ℝ) ^ 2 * (twoCliqueEditDist G : ℝ) := by
          have hnn : 0 ≤ (n : ℝ) ^ 2 * (twoCliqueEditDist G : ℝ) := by positivity
          nlinarith only [h22, hnn]
        linarith only [h2, hmul1, hmul2]
      exact le_of_mul_le_mul_left h3 (sq_pos_of_pos hn_pos)
    let missOwn : Fin n → ℕ := fun x =>
      if x ∈ A₀ then A₀.card - 1 - (G.neighborFinset x ∩ A₀).card
      else A₀ᶜ.card - 1 - (G.neighborFinset x ∩ A₀ᶜ).card
    let R : Finset (Fin n) := Finset.univ.filter (fun x => τ * (n : ℝ) < (missOwn x : ℝ))
    have hsqrtz_le : Real.sqrt z ≤ (K : ℝ) ^ 2 * αK ^ 2 / 10000 := by
      have hsq : (Real.sqrt z) ^ 2 ≤ ((K : ℝ) ^ 2 * αK ^ 2 / 10000) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hz_pos)]
        have : ((K : ℝ) ^ 2 * αK ^ 2 / 10000) ^ 2 = (K : ℝ) ^ 4 * αK ^ 4 / (10 ^ 8) := by ring
        linarith only [this, hz_le, hz₀_3]
      nlinarith only [hsq, Real.sqrt_nonneg z, show (0 : ℝ) ≤ (K : ℝ) ^ 2 * αK ^ 2 / 10000 by positivity]
    have hr_sq : 62 * (R.card : ℝ) ^ 2 ≤ (1 / 10 : ℝ) * (twoCliqueEditDist G : ℝ) := by
      have hsq : ((R.card : ℝ) * τ * (n : ℝ)) ^ 2 ≤ ((4 / (K : ℝ)) * (twoCliqueEditDist G : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdyad 2
      have hτ2 : αK ^ 2 * Real.sqrt z ≤ τ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hτ_ge 2
        rw [mul_pow, hτ₀_sq] at this; exact this
      have h1 : (R.card : ℝ) ^ 2 * (αK ^ 2 * Real.sqrt z) * (n : ℝ) ^ 2 ≤
          (16 / (K : ℝ) ^ 2) * (twoCliqueEditDist G : ℝ) ^ 2 := by
        have hmul : (R.card : ℝ) ^ 2 * (αK ^ 2 * Real.sqrt z) * (n : ℝ) ^ 2 ≤
            ((R.card : ℝ) * τ * (n : ℝ)) ^ 2 := by
          have : ((R.card : ℝ) * τ * (n : ℝ)) ^ 2 = (R.card : ℝ) ^ 2 * τ ^ 2 * (n : ℝ) ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ2 (sq_nonneg _)) (sq_nonneg _)
        have hrhs : ((4 / (K : ℝ)) * (twoCliqueEditDist G : ℝ)) ^ 2 =
            (16 / (K : ℝ) ^ 2) * (twoCliqueEditDist G : ℝ) ^ 2 := by ring
        linarith only [hsq, hmul, hrhs]
      have hD_rew : (twoCliqueEditDist G : ℝ) ^ 2 = (Real.sqrt z * Real.sqrt z) * (n : ℝ) ^ 2 * (twoCliqueEditDist G : ℝ) := by
        rw [Real.mul_self_sqrt (le_of_lt hz_pos)]; dsimp only [z]; field_simp
      rw [hD_rew] at h1
      have hfac_pos : 0 < αK ^ 2 * Real.sqrt z * (n : ℝ) ^ 2 := by
        exact mul_pos (mul_pos (sq_pos_of_pos hαK_pos) (Real.sqrt_pos.mpr hz_pos)) (sq_pos_of_pos hn_pos)
      have hR2_le : (R.card : ℝ) ^ 2 * (αK ^ 2 * Real.sqrt z * (n : ℝ) ^ 2) ≤
          ((16 / ((K : ℝ) ^ 2 * αK ^ 2)) * Real.sqrt z * (twoCliqueEditDist G : ℝ)) *
            (αK ^ 2 * Real.sqrt z * (n : ℝ) ^ 2) := by
        have hrhs : ((16 / ((K : ℝ) ^ 2 * αK ^ 2)) * Real.sqrt z * (twoCliqueEditDist G : ℝ)) *
            (αK ^ 2 * Real.sqrt z * (n : ℝ) ^ 2) =
            (16 / (K : ℝ) ^ 2) * (Real.sqrt z * Real.sqrt z * (n : ℝ) ^ 2 * (twoCliqueEditDist G : ℝ)) := by
          field_simp
        rw [hrhs]; linarith only [h1]
      have hR2 : (R.card : ℝ) ^ 2 ≤ (16 / ((K : ℝ) ^ 2 * αK ^ 2)) * Real.sqrt z * (twoCliqueEditDist G : ℝ) :=
        le_of_mul_le_mul_right hR2_le hfac_pos
      have hcoeff : 62 * ((16 / ((K : ℝ) ^ 2 * αK ^ 2)) * Real.sqrt z) ≤ 1 / 10 := by
        have hpos : 0 < (K : ℝ) ^ 2 * αK ^ 2 := by positivity
        have hmul : (16 / ((K : ℝ) ^ 2 * αK ^ 2)) * Real.sqrt z ≤ 16 / 10000 := by
          calc
            (16 / ((K : ℝ) ^ 2 * αK ^ 2)) * Real.sqrt z
                ≤ (16 / ((K : ℝ) ^ 2 * αK ^ 2)) * ((K : ℝ) ^ 2 * αK ^ 2 / 10000) :=
              mul_le_mul_of_nonneg_left hsqrtz_le (by positivity)
            _ = 16 / 10000 := by
              rw [div_mul_div_comm, mul_comm (16 : ℝ), mul_div_mul_left _ _ (ne_of_gt hpos)]
        linarith only [hmul]
      nlinarith only [hR2, hcoeff, hD_pos]
    have hr_small : (R.card : ℝ) ≤ (n : ℝ) / 20 := by
      have h1 : (R.card : ℝ) ^ 2 ≤ ((n : ℝ) / 20) ^ 2 := by
        nlinarith only [hr_sq, hD_small]
      nlinarith only [h1, Nat.cast_nonneg (α := ℝ) R.card, hn_pos]
    exact linear_stab_core_contradiction G A₀ hA₀ hn400 hℓ7 hℓ_100 hedge hc_pos hc_100 hC_ge
      hk_lt hD_small hτ_lo hτ_hi (by dsimp only [K] at hdyad; norm_num at hdyad ⊢; exact hdyad)
      hd_sq hr_sq hr_small hd_small

/-- **`PROOF.md` Main Theorem (Threshold Linear Stability for `C_7`)**:
there exist `c, C > 0` such that every `n`-vertex graph with `⌊n²/4⌋ + 1` edges satisfies
`n² / 8 + c * D(G) - C * n ≤ k_7(G)`. -/
theorem threshold_linear_stability_of_cleaning (hclean : WalkToCycleCleaningProp) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.edgeFinset.card = n ^ 2 / 4 + 1 →
        (n : ℝ) ^ 2 / 8 + c * (twoCliqueEditDist G : ℝ) - C * (n : ℝ) ≤
          (maxCompatible G 7 : ℝ) := by
  obtain ⟨c₀, c, C, hc₀, hc, hC, hunif⟩ := unified_linear_stability_of_cleaning hclean
  let c' : ℝ := min c (1 / 8)
  let C' : ℝ := max C (7 / c₀)
  refine ⟨c', C', by positivity, by positivity, ?_⟩
  intro n G hedge
  by_cases h7 : (7 : ℝ) ≤ c₀ * (n : ℝ)
  · have h := hunif n 7 G le_rfl ⟨3, rfl⟩ h7 hedge
    have hc' : c' ≤ c := min_le_left _ _
    have hC' : C ≤ C' := le_max_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) (twoCliqueEditDist G), Nat.cast_nonneg (α := ℝ) n]
  · push Not at h7
    have hn_le : (n : ℝ) ≤ C' := by
      have : (n : ℝ) < 7 / c₀ := (lt_div_iff₀ hc₀).mpr (by linarith)
      exact le_trans (le_of_lt this) (le_max_right _ _)
    have hD_sq := twoCliqueEditDist_le_sq G
    have hc' : c' ≤ 1 / 8 := min_le_right _ _
    have hk_nn : (0 : ℝ) ≤ (maxCompatible G 7 : ℝ) := Nat.cast_nonneg _
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **`PROOF.md` §6, Question 3 (Above-threshold compatible family)**:
every `n`-vertex graph with strictly more than `⌊n²/4⌋` edges contains a `7`-compatible
edge family of size at least `n² / 8 - C * n`. -/
theorem threshold_above_compatible_family_of_cleaning (hclean : WalkToCycleCleaningProp) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        n ^ 2 / 4 < G.edgeFinset.card →
        (n : ℝ) ^ 2 / 8 - C * (n : ℝ) ≤ (maxCompatible G 7 : ℝ) := by
  obtain ⟨c, C, hc, hC, hstab⟩ := threshold_linear_stability_of_cleaning hclean
  refine ⟨C, hC, ?_⟩
  intro n G hgt
  obtain ⟨H, hHG, hHcard⟩ := exists_subgraph_of_card_le G (by omega : n ^ 2 / 4 + 1 ≤ G.edgeFinset.card)
  have h1 := hstab n H hHcard
  have hmono : (maxCompatible H 7 : ℝ) ≤ (maxCompatible G 7 : ℝ) := by
    exact_mod_cast maxCompatible_mono hHG 7
  have hD_nn : (0 : ℝ) ≤ (twoCliqueEditDist H : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **`PROOF.md` §6, Question 4 (Threshold palette size up to linear error)**:
`χ_S(n, ⌊n²/4⌋ + 1, C_7) = n² / 8 + O(n)` for all `n ≥ 4`. -/
theorem threshold_palette_linear_error_of_cleaning (hclean : WalkToCycleCleaningProp) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (n : ℕ), 4 ≤ n →
        |(chiS7 n (n ^ 2 / 4 + 1) : ℝ) - (n : ℝ) ^ 2 / 8| ≤ C * (n : ℝ) := by
  obtain ⟨c, C₁, hc, hC₁, hstab⟩ := threshold_linear_stability_of_cleaning hclean
  refine ⟨max C₁ 2, by positivity, ?_⟩
  intro n hn
  have hC1 : C₁ ≤ max C₁ 2 := le_max_left _ _
  have hC2 : (2 : ℝ) ≤ max C₁ 2 := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Upper bound from `threshold_upper_construction`
  have hup_nat : chiS7 n (n ^ 2 / 4 + 1) ≤ (n / 2 + 2).choose 2 :=
    threshold_upper_construction hn 7
  have hup_r : (chiS7 n (n ^ 2 / 4 + 1) : ℝ) ≤ (n : ℝ) ^ 2 / 8 + 2 * (n : ℝ) := by
    have h1 : (chiS7 n (n ^ 2 / 4 + 1) : ℝ) ≤ (((n / 2 + 2).choose 2 : ℕ) : ℝ) := by exact_mod_cast hup_nat
    rw [choose_two_cast] at h1
    have hm : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have hr : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hm0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at h1
    nlinarith
  -- Lower bound: exhibit a graph with `n ^ 2 / 4 + 1` edges, extract minimizer of `chiS7`!
  have hne_G : ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = n ^ 2 / 4 + 1 := by
    have hfrom : ∀ G₀ : SimpleGraph (Fin n), (∀ u v, u ≠ v → G₀.Adj u v) →
        ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = n ^ 2 / 4 + 1 := by
      intro G₀ hcomp
      have heq : G₀.edgeFinset = inducedEdgeFinset G₀ Finset.univ := by
        ext e; simp [inducedEdgeFinset]
      have hcard : G₀.edgeFinset.card = n.choose 2 := by
        rw [heq, card_inducedEdgeFinset_clique (fun u _ v _ h => hcomp u v h)]
        simp
      have hle : n ^ 2 / 4 + 1 ≤ G₀.edgeFinset.card := by
        rw [hcard]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have h2ch : 2 * (m + 4).choose 2 = (m + 4) * (m + 3) := by
          rw [Nat.choose_two_right]
          have hsub : m + 4 - 1 = m + 3 := by omega
          rw [hsub]
          rcases Nat.even_mul_pred_self (m + 4) with ⟨r, hr⟩
          rw [hsub] at hr
          omega
        have hdiv : 4 * ((m + 4) ^ 2 / 4) ≤ (m + 4) ^ 2 := Nat.mul_div_le _ _
        nlinarith only [h2ch, hdiv]
      obtain ⟨G, _, hGcard⟩ := exists_subgraph_of_card_le G₀ hle
      exact ⟨G, hGcard⟩
    exact hfrom ⊤ (fun _ _ h => h)
  have hne_S : {k : ℕ | ∃ G : SimpleGraph (Fin n),
      G.edgeFinset.card = n ^ 2 / 4 + 1 ∧ minRainbowColors G 7 = k}.Nonempty := by
    obtain ⟨G, hG⟩ := hne_G
    exact ⟨minRainbowColors G 7, G, hG, rfl⟩
  obtain ⟨G, hGcard, hGmin⟩ := Nat.sInf_mem hne_S
  have hlo_r : (n : ℝ) ^ 2 / 8 - C₁ * (n : ℝ) ≤ (chiS7 n (n ^ 2 / 4 + 1) : ℝ) := by
    have h1 := hstab n G hGcard
    have h2 : (maxCompatible G 7 : ℝ) ≤ (minRainbowColors G 7 : ℝ) := by
      exact_mod_cast maxCompatible_le_minRainbowColors G 7
    have h3 : (minRainbowColors G 7 : ℝ) = (chiS7 n (n ^ 2 / 4 + 1) : ℝ) := by
      exact_mod_cast hGmin
    have hD_nn : (0 : ℝ) ≤ (twoCliqueEditDist G : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- **`PROOF.md` §6, Question 2 (Qualitative Stability for rainbow `C_7` colorings)**:
any `n`-vertex graph with `⌊n²/4⌋ + 1` edges and `χ_7(G) ≤ (1/8 + δ) n²` is within
`ε n²` edge edits of two vertex-disjoint cliques of balanced sizes `n/2 ± ε n`. -/
theorem threshold_qualitative_stability_of_cleaning (hclean : WalkToCycleCleaningProp) :
    ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
        G.edgeFinset.card = n ^ 2 / 4 + 1 →
        (minRainbowColors G 7 : ℝ) ≤ (1 / 8 + δ) * (n : ℝ) ^ 2 →
        ∃ A : Finset (Fin n),
          (editDistToTwoCliques G A : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
          |(A.card : ℝ) - (n : ℝ) / 2| ≤ ε * (n : ℝ) := by
  intro ε hε
  let ε' : ℝ := min ε (ε ^ 2 / 2)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨δ, c₀, n₀_q, hδ_pos, hc₀_pos, hqual⟩ :=
    unified_qualitative_stability_of_cleaning hclean ε' hε'_pos
  let n₀ : ℕ := max n₀_q (max (Nat.ceil (7 / c₀)) (max 4 (Nat.ceil (4 / ε ^ 2))))
  refine ⟨δ, n₀, hδ_pos, ?_⟩
  intro n hn G hedge hchi
  have hn_q : n₀_q ≤ n := le_trans (le_max_left _ _) hn
  have h7_le : (7 : ℝ) ≤ c₀ * (n : ℝ) := by
    have h1 : 7 / c₀ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    linarith [(div_le_iff₀ hc₀_pos).mp h1]
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hε_n_nat : Nat.ceil (4 / ε ^ 2) ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hε_n : 4 / ε ^ 2 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hε_n_nat)
  have hk_le : (maxCompatible G 7 : ℝ) ≤ (1 / 8 + δ) * (n : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast maxCompatible_le_minRainbowColors G 7) hchi
  have hD_le : (twoCliqueEditDist G : ℝ) ≤ ε' * (n : ℝ) ^ 2 :=
    hqual n 7 G hn_q le_rfl ⟨3, rfl⟩ h7_le hedge hk_le
  obtain ⟨A, hA⟩ := exists_min_twoCliqueEditDist G
  rw [← hA] at hD_le
  have hε'_le1 : ε' ≤ ε := min_le_left _ _
  have hε'_le2 : ε' ≤ ε ^ 2 / 2 := min_le_right _ _
  have hed_le : (editDistToTwoCliques G A : ℝ) ≤ ε * (n : ℝ) ^ 2 := by nlinarith
  have hbal := stab_part_balance_of_editDist G A hedge
  have hsq_le : ((A.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤ (ε * (n : ℝ)) ^ 2 := by
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have h4 : 4 ≤ ε ^ 2 * (n : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hε_n; linarith
    have hn_le : (n : ℝ) / 2 + 1 ≤ (ε ^ 2 / 2) * (n : ℝ) ^ 2 := by nlinarith
    have h1 : (editDistToTwoCliques G A : ℝ) ≤ (ε ^ 2 / 2) * (n : ℝ) ^ 2 := by nlinarith
    have h2 : (ε * (n : ℝ)) ^ 2 = ε ^ 2 * (n : ℝ) ^ 2 := by ring
    linarith
  have habs_le : |(A.card : ℝ) - (n : ℝ) / 2| ≤ ε * (n : ℝ) :=
    abs_le_of_sq_le_sq hsq_le (by positivity)
  exact ⟨A, hed_le, habs_le⟩

end RainbowSevenCycle
