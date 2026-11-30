import Mathlib

namespace Prove2MeConjugatePower

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def word {n : ℕ} (σ τ : Perm n) : Perm n := σ * τ * σ^2 * τ^2

noncomputable def wordMass (n : ℕ) (π : Perm n) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Perm n × Perm n)).filter
    (fun p => word p.1 p.2 = π)).card : ℝ) / (Fintype.card (Perm n) : ℝ)^2

noncomputable def wordTV (n : ℕ) : ℝ :=
  (∑ π : Perm n, |wordMass n π - 1 / (Fintype.card (Perm n) : ℝ)|) / 2


noncomputable def cycleLength {n : ℕ} (π : Perm n) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => π.SameCycle i j).card

noncomputable def markedCycleCDF (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact ∑ π : Perm (n+1),
    if (cycleLength π 0 : ℝ) / (n+1) ≤ x then wordMass (n+1) π else 0

noncomputable def rankedCycles (n : ℕ) (π : Perm (n+1)) (k : ℕ) : ℝ := by
  classical
  let reps : Finset (Fin (n+1)) := Finset.univ.filter
    (fun i => ∀ j, π.SameCycle i j → i ≤ j)
  let lengths := (reps.toList.map (cycleLength π)).mergeSort (· ≥ ·)
  exact (lengths[k]?.getD 0 : ℝ) / (n+1)

noncomputable def unitUniform : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc 0 1)

instance : MeasureTheory.IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform, Real.volume_Icc]⟩

noncomputable def stickWeights (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  u k * ∏ i ∈ Finset.range k, (1 - u i)

noncomputable def rankedSticks (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ ∃ I : Finset ℕ, I.card = k+1 ∧ ∀ i ∈ I, a ≤ stickWeights u i}

end Prove2MeConjugatePower
