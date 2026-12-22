import Conjectures.PCFEraseTail
import Conjectures.PCFFirstLaw

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type}

/-- Pair the two outer vertices with their anchors. Anchors may coincide. -/
abbrev Witness (V : Type) := (V × V) × (V × V)

def Distinct (t : Witness V) :=
  t.1.2 ≠ t.1.1 ∧ t.1.2 ≠ t.2.1 ∧ t.2.2 ≠ t.1.1 ∧ t.2.2 ≠ t.2.1 ∧ t.1.2 ≠ t.2.2

def hit (P : V → W → Finset C) (t : Witness V) (ω : V → W) : Prop :=
  (∃ c ∈ P t.1.1 (ω t.1.1), c ∈ P t.1.2 (ω t.1.2)) ∧
  (∃ c ∈ P t.2.1 (ω t.2.1), c ∈ P t.2.2 (ω t.2.2))

structure Mask [Fintype W] (P : V → W → Finset C) (Q J : ℕ) : Prop where
  size : ∀ x w, (P x w).card ≤ J
  atom : ∀ x c, prob (fun w => c ∈ P x w) ≤ J / (Q:ℝ)

variable [DecidableEq V]

def feet (t : Witness V) : Finset V := {t.1.1,t.1.2,t.2.1,t.2.2}

theorem feet_size (t : Witness V) : (feet t).card ≤ 4 := by
  unfold feet
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (card_insert_le _ _).trans (by simp)

theorem hit_local (P : V → W → Finset C) (t : Witness V) :
    Reads (feet t) (hit P t) := by
  intro u v eq
  unfold hit
  rw [eq t.1.1 (by simp [feet]),eq t.1.2 (by simp [feet]),eq t.2.1 (by simp [feet]),
    eq t.2.2 (by simp [feet])]

theorem mem_feet {x : V} {t : Witness V} :
    x ∈ feet t ↔ x = t.1.1 ∨ x = t.1.2 ∨ x = t.2.1 ∨ x = t.2.2 := by simp [feet]

end
end PCF
