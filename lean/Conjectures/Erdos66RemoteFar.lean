module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteFar.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteExperiment
public import Conjectures.Erdos66StageErrors

/-! The far estimate for the very same sample used by the adjacent
stages. The test holds simultaneously at all integer targets. -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Experiment

open Grid Remote

variable {B : ℕ → ℕ} {A : Library} {j N : ℕ} {c h ε : ℝ}

theorem far_at (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B (j+1)) h 27 ε)
    (hL : 80 ≤ log (L B (j+1))) (hc' : 128*c ≤ L B (j+1)) (hj : j < N) :
    eventMass (S B N).powerset (bernoulliWeight (S B N) (p c B A)) (farEvent ε B A j) ≤
      1/(X B (j+1):ℝ)^2 := by
  have law := bernoulli_law _ _ (prob hc ht hA N)
  exact (stageLayout hc ht hA H hL hc').far (M := selected B A) H law
    (network_vertices hA (by omega : j+1 < N+2) (cutoff h))
    (cutoff_before H) ((strict_X B).monotone (by omega : j ≤ j+2))
    (Nat.cast_pos.mpr (X_pos B (j+1))) rfl (target_count B (j+1))
    (fun C _ ↦ network_left B A j (cutoff h) C)
    (fun C _ ↦ network_right B A (j+1) (cutoff h) C)

theorem far (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) : Far c B A := by
  intro ε hε
  have hx : Tendsto (fun j ↦ X B (j+1)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans ((strict_X B).id_le _)) tendsto_id
  have hl : Tendsto (fun j ↦ L B (j+1)) atTop atTop := log_nat_atTop.comp hx
  filter_upwards [hl.eventually (eventually_large 27 hε),
    (tendsto_log_atTop.comp hl).eventually_ge_atTop 80, hl.eventually_ge_atTop (128*c)]
    with j h hL hc'
  obtain ⟨r,hr⟩ := h
  exact fun _ hj ↦ far_at hc ht hA hr hL hc' hj

end Erdos66.Experiment
