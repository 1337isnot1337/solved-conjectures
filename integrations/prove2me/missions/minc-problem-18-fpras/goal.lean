import Definitions.Def_Prove2MeMincFPRAS

open Prove2MeMincFPRAS

theorem Prove2MeMincFPRAS.compound_perron_root_fpras :
    ∃ (budget : Polynomial ℕ) (algorithm : SamplingInput × List Bool → ℚ)
      (zeroDetector : CompoundInput → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeSeeded encodeRat algorithm) ∧
      Nonempty (Turing.TM2ComputableInPolyTime encodeCompound (fun b => [b]) zeroDetector) ∧
      (∀ input : CompoundInput, Nonnegative input →
        (zeroDetector input = true ↔ radius input = 0)) ∧
      ∀ input : SamplingInput, Nonnegative input.compound →
        (∀ seed, 0 ≤ estimate algorithm budget input seed) ∧
        (radius input.compound = 0 → ∀ seed, estimate algorithm budget input seed = 0) ∧
        (1 - input.failure.val) * (2 : ℚ) ^ seedSize budget input ≤
          (goodSeeds algorithm budget input : ℚ) := by sorry
