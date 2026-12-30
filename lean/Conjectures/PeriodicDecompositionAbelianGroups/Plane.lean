import Conjectures.PeriodicDecompositionAbelianGroups.Necessity

/-!
# Theorem 1

`BC(ℝ²)` fails the `2`-decomposition property for the steps `(1, 0)` and `(√2, 0)`, and the same holds
for `ℝ^d` with `d ≥ 2`.
-/

open Filter Topology Set

namespace PeriodicDecompositionAbelianGroups

/-- A line is not open if there is another line that meets it only at `0`. -/
lemma not_isOpen_range {A : Type*} [AddCommGroup A] [TopologicalSpace A] {φ : ℝ →+ A} {ψ : ℝ → A}
    (hψ : Continuous ψ) (h0 : ψ 0 = 0) (h : ∀ t, ψ t ∈ range φ → t = 0) : ¬ IsOpen (range φ) := by
  intro ho
  have h1 : ψ ⁻¹' range φ = {0} := by
    ext t
    exact ⟨h t, by rintro rfl; exact ⟨0, by rw [map_zero, h0]⟩⟩
  exact not_isOpen_singleton (0 : ℝ) (h1 ▸ ho.preimage hψ)

/-- **Theorem 1.** There is a bounded continuous `f` on the plane with `Δ_a Δ_b f = 0`, where
`a = (1, 0)` and `b = (√2, 0)`, that is not a sum of an `a`-periodic and a `b`-periodic continuous
function, bounded or not. -/
theorem plane_no_decomposition : NoDecomposition ((1, 0) : ℝ × ℝ) (√2, 0) := by
  have hφ : IsClosedEmbedding (AddMonoidHom.inl ℝ ℝ) := by
    have h1 : Function.LeftInverse Prod.fst (AddMonoidHom.inl ℝ ℝ) := fun t => rfl
    exact h1.isClosedEmbedding continuous_fst (Continuous.prodMk continuous_id continuous_const)
  exact line_case hφ (not_isOpen_range (ψ := fun t => (0, t)) (by fun_prop) rfl fun t => by
    rintro ⟨s, hs⟩; exact (congrArg Prod.snd hs).symm)

/-- `BC(ℝ²)` does not have the `2`-decomposition property. -/
theorem plane_not_decompositionProperty : ¬ DecompositionProperty 2 (ℝ × ℝ) :=
  plane_no_decomposition.not_dec

/-- **Theorem 1**, in every dimension `d ≥ 2`, for the steps `(1, 0, …, 0)` and `(√2, 0, …, 0)`. -/
theorem space_no_decomposition (d : ℕ) :
    NoDecomposition (Pi.single 0 1 : Fin (d + 2) → ℝ) (Pi.single 0 √2) := by
  have hφ : IsClosedEmbedding (AddMonoidHom.single (fun _ : Fin (d + 2) => ℝ) 0) := by
    have h1 : Function.LeftInverse (fun x : Fin (d + 2) → ℝ => x 0)
        (AddMonoidHom.single (fun _ : Fin (d + 2) => ℝ) 0) := fun t => by simp
    exact h1.isClosedEmbedding (by fun_prop)
      (continuous_single (A := fun _ : Fin (d + 2) => ℝ) 0)
  exact line_case hφ (not_isOpen_range (ψ := fun t => Pi.single 1 t)
    (continuous_single (A := fun _ : Fin (d + 2) => ℝ) 1)
    (Pi.single_zero _) fun t => by
      rintro ⟨s, hs⟩
      have := congrFun hs 1
      simpa using this.symm)

/-- `BC(ℝ^d)` does not have the `2`-decomposition property for `d ≥ 2`. -/
theorem space_not_decompositionProperty (d : ℕ) : ¬ DecompositionProperty 2 (Fin (d + 2) → ℝ) :=
  (space_no_decomposition d).not_dec

end PeriodicDecompositionAbelianGroups
