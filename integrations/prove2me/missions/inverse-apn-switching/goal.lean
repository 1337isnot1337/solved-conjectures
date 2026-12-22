import Definitions.Def_Prove2MeAffineOrbitRecognition

open Prove2MeAffineOrbitRecognition

theorem Prove2MeAffineOrbitRecognition.orbit_criterion {K : Type*} [Field K] [Fintype K]
    [CharP K 2] (n : ℕ) (hn : Odd n) (h5 : 5 ≤ n) (hq : Fintype.card K = 2 ^ n)
    (S : Set (K × K)) (hs : S.ncard = 2 ^ n) (h4 : noQuad S) :
    (∃ (e : (K × K) ≃ (K × K)) (a : K), affineBinary e ∧ a ≠ 0 ∧
      (∀ b : K, b ≠ 0 → ∃ i : ℕ, a ^ i = b) ∧
      ∀ p ∈ e '' S, (a * p.1, a⁻¹ * p.2) ∈ e '' S) ↔
    ∃ e : (K × K) ≃ (K × K), affineBinary e ∧
      e '' S = Set.range (fun x : K => (x, x⁻¹)) := by sorry
