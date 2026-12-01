import Definitions.Def_Prove2MeSteinerbergerHyperbolicGeodesics

open Prove2MeSteinerbergerHyperbolicGeodesics

open scoped BigOperators

theorem Prove2MeSteinerbergerHyperbolicGeodesics.nonattaining_base_function {Γ : Type*} [Group Γ] [MulAction Γ Half]
    (D : Set Plane) (hΓ : CompactHyperbolicAction Γ) (hD : FundamentalRegion Γ D) :
    ∃ f : Plane → ℝ, SmoothMeanZero Γ D f ∧ ∃ M : ℝ, 0 < M ∧
      (∀ c : ℝ → Half, ∀ T : ℝ, Closed Γ c T → |mean f c T| < M) ∧
      (∀ ε : ℝ, 0 < ε → ∃ c : ℝ → Half, ∃ T : ℝ,
        SimpleClosed Γ c T ∧ M-ε < mean f c T) ∧
      ∀ L : ℝ, 0 < L → ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ → Half, ∀ T : ℝ,
        Closed Γ c T → T ≤ L → |mean f c T| ≤ M-η := by sorry
