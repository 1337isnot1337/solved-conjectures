module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/ExperimentLimit.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66StageErrors

/-! From the common finite experiments to one set of positive integers.
The union covers every ordered target at once, prior to compactness. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66.Experiment
open Grid

variable {B : ℕ → ℕ} {A : Library} {c η : ℝ}

theorem all_errors (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hf : Far c B A)
    (he : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ N > j,
      eventMass (S B (N+1)).powerset (bernoulliWeight (S B (N+1)) (p c B A))
        (fun C ↦ ¬StageGood c (X B) (selected B A C) j η) ≤ (1/4:ℝ)*(1/2)^j := by
  obtain ⟨γ,hγ,htail⟩ := near hc ht hA he
  obtain ⟨J,hJ⟩ := eventually_atTop.mp htail
  filter_upwards [eventually_ge_atTop J,exponential B hγ,inverse_sq B,hf η he]
    with j hj hγ' hu hfar
  intro N hN
  have h₁ := (hJ (j+1) (by omega) _ (neighbors_refl _) (N+1) (by omega)).trans hγ'
  have h₂ := (hJ j hj _ (neighbors_succ _) (N+1) (by omega)).trans hγ'
  have h₃ := (hfar (N+1) (by omega)).trans hu
  have hw := (bernoulli_law _ _ (prob hc ht hA (N+1))).nonneg
  refine (eventMass_mono hw (fun C _ h ↦ union C h)).trans ((eventMass_or hw _ _).trans ?_)
  refine (add_le_add ((eventMass_or hw _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j]

theorem limit (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hf : Far c B A) :
    ∃ M : Set ℕ, (∀ a ∈ M, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun u ↦ u.1 ∈ M ∧ u.2 ∈ M)).card : ℝ) / log n) atTop (𝓝 c) := by
  refine ordered_limit_of_finite_experiments (Ω := fun _ ↦ Finset V)
    (s := fun N ↦ (S B (N+1)).powerset) (w := fun N ↦ bernoulliWeight (S B (N+1)) (p c B A))
    (A := fun _ ↦ selected B A) hc (strict_X B) (gap_X B)
    (fun N ↦ (bernoulli_law _ _ (prob hc ht hA (N+1))).nonneg)
    (fun _ ↦ bernoulli_total _ _) ?_ (fun _ ↦ all_errors hc ht hA hf)
  rintro _ C _ x ⟨j,hj,_⟩
  exact (X_pos B j).trans_le hj

end Erdos66.Experiment
