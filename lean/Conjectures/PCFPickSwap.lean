import Conjectures.PCFPick

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {D : Type} [Fintype D] {S T : Finset D} {w : Equiv.Perm D} {x y : D}

def reorder (e : Equiv.Perm D) : Equiv.Perm (Equiv.Perm D) where
  toFun w := e.trans w
  invFun w := e.symm.trans w
  left_inv w := by ext; simp
  right_inv w := by ext; simp

theorem pick_reorder (e : Equiv.Perm D) (h : ∀ i, i ∈ S ↔ e i ∈ T) :
    pick S (reorder e w) = some x ↔ pick T w = some (e x) := by
  rw [pick_some,pick_some,h]
  constructor
  · rintro ⟨hx,hl⟩
    refine ⟨hx,fun y hy => ?_⟩
    obtain ⟨z,rfl⟩ := e.surjective y
    exact hl z ((h z).mpr hy)
  · rintro ⟨hx,hl⟩
    exact ⟨hx,fun y hy => hl _ ((h y).mp hy)⟩

variable [DecidableEq D]

omit [Fintype D] in
theorem swap_mem (hx : x ∈ S) (hy : y ∈ S) (i : D) :
    i ∈ S ↔ Equiv.swap x y i ∈ S := by
  by_cases h : i = x
  · simp [h,hx,hy]
  by_cases k : i = y
  · simp [k,hx,hy]
  rw [Equiv.swap_apply_of_ne_of_ne h k]

theorem pick_equal (hx : x ∈ S) (hy : y ∈ S) :
    prob (fun w => pick S w = some x) = prob (fun w => pick S w = some y) := by
  rw [← prob_equiv (reorder (Equiv.swap x y)) (fun w => pick S w = some x)]
  simp only [pick_reorder _ (swap_mem hx hy),Equiv.swap_apply_left]

end
end PCF
