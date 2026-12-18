module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsPeriodic.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTileBounds

/-! Representatives of digit labels can be chosen periodic without
changing any list or any tally on the support. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Tile

variable {q r : ℕ} {A : Tile q} {B : Tile r}

def Periodic (A : Tile q) : Prop := ∀ x, A.τ (x%q) = A.τ x

def modulo (A : Tile q) : Tile q := { A with τ := fun x ↦ A.τ (x%q) }

theorem periodic_modulo (A : Tile q) : A.modulo.Periodic := by
  intro x
  simp [modulo]

theorem periodic_free (hq : 0 < q) : (free q hq).Periodic := by
  intro x
  apply Fin.ext
  rw [free_val, free_val, Nat.mod_mod]

theorem Periodic.join (_ha : A.Periodic) (hb : B.Periodic) : (A.join B).Periodic := by
  intro x
  rw [join_eq, Nat.mod_mod_of_dvd x (dvd_mul_right q r), Nat.mod_mul_right_div_self]
  exact ⟨rfl,hb _⟩

theorem modulo_eq (A : Tile q) {x : ℕ} (hx : x ∈ A.D) : A.modulo.τ x = A.τ x := by
  simp [modulo, Nat.mod_eq_of_lt (A.lt _ hx)]

theorem modulo_entry (A B : Tile q) :
    (A.modulo.table B.modulo).entry = (A.table B).entry := by
  funext t h e u v
  rw [Labeled.entry_eq, Labeled.entry_eq]
  congr 1
  ext x
  simp only [mem_filter]
  apply and_congr_right
  intro hx
  obtain ⟨hx,hy⟩ := (Block.mem_pairs.mp hx).1
  change (A.modulo.τ x.1,B.modulo.τ x.2) = (u,v) ↔ (A.τ x.1,B.τ x.2) = (u,v)
  rw [A.modulo_eq hx, B.modulo_eq hy]

theorem Good.modulo {δ C : ℝ} (h : A.Good δ C) : A.modulo.Good δ C where
  lo := h.lo
  hi := h.hi
  det := by
    unfold Labeled.Deterministic
    rw [modulo_entry]
    exact h.det
  edge := by rw [modulo_entry]; exact h.edge
  flat := h.flat
  repeats := by
    unfold Labeled.heavy Labeled.heavyRow
    rw [modulo_entry]
    exact h.repeats
  records := by
    unfold Labeled.rows
    rw [modulo_entry]
    exact h.records

end Erdos66.Digit.Tile
