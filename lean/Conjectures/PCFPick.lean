import Conjectures.PCFProbTail
import Mathlib.Data.Fintype.Perm

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {D : Type} [Fintype D] {S T : Finset D} {w : Equiv.Perm D} {x : D}

def rankAt (w : Equiv.Perm D) (x : D) := Fintype.equivFin D (w x)

theorem rank_inj (w : Equiv.Perm D) : Function.Injective (rankAt w) :=
  (Fintype.equivFin D).injective.comp w.injective

def pick (S : Finset D) (w : Equiv.Perm D) : Option D :=
  if h : S.Nonempty then some (S.exists_min_image (rankAt w) h).choose else none

theorem pick_none : pick S w = none ↔ S = ∅ := by
  unfold pick
  split
  · next h => simp [h.ne_empty]
  · next h => simp [not_nonempty_iff_eq_empty.mp h]

theorem pick_some : pick S w = some x ↔ x ∈ S ∧ ∀ y ∈ S, rankAt w x ≤ rankAt w y := by
  unfold pick
  split
  · next h =>
    obtain ⟨hm,hl⟩ := (S.exists_min_image (rankAt w) h).choose_spec
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ And.intro hm hl,fun g =>
      rank_inj w (le_antisymm (hl x g.1) (g.2 _ hm))⟩
  · next h => simp [not_nonempty_iff_eq_empty.mp h]

theorem pick_mem (h : pick S w = some x) : x ∈ S := (pick_some.mp h).1

theorem pick_subset (sub : T ⊆ S) (h : pick S w = some x) (hx : x ∈ T) :
    pick T w = some x :=
  pick_some.mpr ⟨hx,fun y hy => (pick_some.mp h).2 y (sub hy)⟩

theorem pick_exists (h : S.Nonempty) (w : Equiv.Perm D) : ∃ x ∈ S, pick S w = some x := by
  cases e : pick S w with
  | none => exact False.elim (h.ne_empty (pick_none.mp e))
  | some x => exact ⟨x,pick_mem e,rfl⟩

end
end PCF
