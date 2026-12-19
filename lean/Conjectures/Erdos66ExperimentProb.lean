module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/ExperimentProb.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GridBudget

/-! The probabilities are the unmodified analytic rates, including
at the first finite stage and on the unused labels. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Experiment
open Grid Digit

variable {B : ℕ → ℕ} {c : ℝ} {A : Library}

theorem radix (hA : Prepared B A) (j : ℕ) : (word B A j).q = Q B j :=
  lower_radix (valid B j) hA.radix

theorem scale_lo (ht : Timing c B) (hA : Prepared B A) (j : ℕ) :
    1 ≤ (word B A j).tile.scale := by
  obtain ⟨_,_,_,_,F,G,hf,hg,_,hG,h,_⟩ := (neighbors_refl j).match_pair ht hA
  rw [word,hG]
  exact h.right

theorem energy (hc : 0 < c) (B : ℕ → ℕ) (j : ℕ) :
    c * log ((X B (j+1):ℝ)+2) ≤ c*(64*L B j) := by
  have h := (neighbors_refl j).length B
  have hu := Nat.mul_div_cancel' ((neighbors_refl j).dvd B (show j ≤ j+1 by omega))
  have hu' : (Q B j:ℝ)*(X B (j+1)/Q B j:ℕ) = (X B (j+1):ℝ) := by exact_mod_cast hu
  rw [hu'] at h
  exact mul_le_mul_of_nonneg_left ((log_le_log (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q B j), Nat.cast_nonneg (α := ℝ) (X B (j+1))])).trans h) hc.le

theorem prob (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (N : ℕ) :
    ∀ v ∈ S B N, p c B A v ∈ Set.Icc (0:ℝ) 1 := by
  rintro ⟨j,n⟩ hv
  obtain ⟨_,hn,hn'⟩ := (mem_S B).mp hv
  have hs := scale_lo ht hA j
  have h := (neighbors_refl j).scales hc ht
  have hq : K B j ≤ n / (word B A j).q := by
    rw [radix hA]
    exact ((neighbors_refl j).start B le_rfl).trans (Nat.div_le_div_right hn)
  have he := sample_le hc hs (K_pos B j) hq (Nat.mod_lt n (word B A j).pos) (dvd_refl _)
    ((Nat.mod_add_div _ _).trans_le hn'.le) (energy hc B j)
  rw [Nat.mod_add_div] at he
  refine ⟨sample_nonneg _ _ (Tile.density_pos hs).le _, he.trans ?_⟩
  refine (div_le_one (zero_lt_one.trans_le hs)).mpr (le_trans ?_ hs)
  have he' := h.small
  rw [pow_zero,one_mul] at he'
  exact Real.sqrt_le_one.mpr (he'.trans (exp_le_one_iff.mpr (neg_nonpos.mpr h.R_pos.le)))

end Erdos66.Experiment
