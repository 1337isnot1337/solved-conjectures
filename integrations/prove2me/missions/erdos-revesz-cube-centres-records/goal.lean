import Definitions.Def_Prove2MeErdosReveszCubeCentres

open Filter Prove2MeErdosReveszCubeCentres

theorem Prove2MeErdosReveszCubeCentres.escape_and_record_cluster_set
    (d : ℕ) (hd : 3 ≤ d) :
    (∀ (ω : Steps d) (n : ℕ), 1 ≤ n → (maxCentres ω n).Nonempty) ∧
    (∀ᵐ ω ∂(walkLaw d hd),
      (∀ r : ℕ, ∃ n : ℕ, IsFirstRadius ω r n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z ∈ maxCentres ω n,
        |Real.log (1 + ‖asVector z‖) / Real.log (n : ℝ) - 1 / 2| < ε) ∧
      (∀ v : Space d, ∃ r t : ℕ → ℕ, StrictMono r ∧ StrictMono t ∧
        (∀ j : ℕ, 1 ≤ r j ∧ IsFirstRadius ω (r j) (t j)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ z ∈ maxCentres ω (t j),
          ‖scaledCentre (t j) z - v‖ < ε)) := by sorry
