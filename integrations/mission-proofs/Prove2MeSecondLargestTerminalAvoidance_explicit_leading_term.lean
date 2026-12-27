-- SPDX-License-Identifier: Apache-2.0
-- Corollary by OpenAI Codex for Cinna Davis, 27 December 2026.
-- Both inputs come from Jaaaayden's proofs in PR 3077.
-- https://github.com/1337isnot1337/solved-conjectures/pull/3077
import Prove2MeSecondLargestTerminalAvoidance_all_pattern_lengths
import Prove2MeThirdLargestTerminalAvoidance_explicit_leading_term

open Prove2MeSecondLargestTerminalAvoidance

/-- The d = 3 comparison contributes n / 6. Regev's constant is
81 √3 / (16 π), so the second-largest-terminal constant is 27 √3 / (32 π). -/
theorem Prove2MeSecondLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 4 : ℝ) /
      scale (27*Real.sqrt 3/(32*Real.pi)) 9 3 n) Filter.atTop (nhds 1) := by
  have hr : Filter.Tendsto (fun n : ℕ => (increasingAvoidance n 3 : ℝ) /
      scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 n) Filter.atTop (nhds 1) :=
    Prove2MeThirdLargestTerminalAvoidance.Proof_explicit_leading_term.regev_d3
  have h := (all_pattern_lengths 3 (by decide)).mul hr
  rw [one_mul] at h
  have hpos : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (increasingAvoidance n 3 : ℝ) /
      scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 n :=
    hr.eventually (lt_mem_nhds (by norm_num))
  apply h.congr'
  filter_upwards [hpos, Filter.eventually_ge_atTop 1] with n hp hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf : (increasingAvoidance n 3 : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hp
    exact lt_irrefl _ hp
  have hpi := Real.pi_pos
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  have pow3 : (n : ℝ) ^ (-(3 : ℝ)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.rpow_neg hn'.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  have pow4 : (n : ℝ) ^ (-(4 : ℝ)) = 1 / (n : ℝ) ^ 4 := by
    rw [Real.rpow_neg hn'.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  unfold scale
  rw [pow3, pow4]
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
  field_simp <;> ring
