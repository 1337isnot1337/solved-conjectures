module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/ExperimentNear.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66ExperimentColumns

/-! Uniform concentration on the actual set, for both transition types. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Experiment
open Grid Digit

variable {B : ℕ → ℕ} {A : Library} {c η : ℝ} {i j N : ℕ}

private theorem tile_inj {q : ℕ} {F G : Tile q} {hf : F.Periodic} {hg : G.Periodic}
    (h : Word.mk q F hf = Word.mk q G hg) : F = G := by cases h; rfl

theorem data (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (hn : j < N) (h : Neighbors i j) :
    ∃ (T : NearData V (Q B j)) (z r : ℕ),
      T.Sized (schedule B i).d (L B j) (P B i j) (precision (schedule B i).d) (W B i) z r (K B i) ∧
      T.Sampling c (S B N) (p c B A) ∧ T.error c = discrepancy c B A i j := by
  obtain ⟨z,r,hz,hr,F,G,hf,hg,hF,hG,hd,he⟩ := h.match_pair ht hA
  have h₁ : Fits (word B A i) F :=
    ⟨hf,hF ▸ represents (B := B) A h.1⟩
  have h₂ : Fits (word B A j) G :=
    ⟨hg,hG ▸ represents (B := B) A (le_refl j)⟩
  refine ⟨pair B A i j F G,z,r,?_,sampling hc ht hA hn h h₁ h₂,error_eq c h h₁ h₂⟩
  refine ⟨hd,?_,hz,(precision_pos _).le,precision_le _,h.step_low B,h.step_high B,
    (W_eq B _).le,h.start B le_rfl,h.start B h.1,h.columns B,hr,h.length B⟩
  rcases h.cases with rfl | rfl
  · have hh : F = G := tile_inj (hF.symm.trans hG)
    subst G
    exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl,he⟩
  · exact Or.inr le_rfl

def nearEvent (c η : ℝ) (B : ℕ → ℕ) (A : Library) (i j : ℕ) (C : Finset V) :=
  ∃ n : ℕ, η*L B j < discrepancy c B A i j C n

theorem near (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in atTop, ∀ j, Neighbors i j → ∀ N > j,
      eventMass (S B N).powerset (bernoulliWeight (S B N) (p c B A)) (nearEvent c η B A i j)
        ≤ exp (-γ * L B j) := by
  obtain ⟨γ,hγ,hγ'⟩ := near_tail V hc hη
  refine ⟨γ,hγ,?_⟩
  filter_upwards [(grow_d B).eventually hγ'] with i hi
  intro j h N hN
  obtain ⟨T,z,r,hs,hp,he⟩ := data hc ht hA hN h
  have hd := hi hs hp (ready ht h.1).minLength (h.P_sq ht)
  rw [he] at hd
  exact hd

end Erdos66.Experiment
