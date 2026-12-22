import Conjectures.EightCycleParametersColor
import Conjectures.EightCycleParametersDesign
import Conjectures.EightCycleModel

/-! Combining the high-girth base, shift space, copy design and
rectangle bound at a common finite scale. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

open Base Shifts

variable {p k U y : ℕ}

def rawOrder (p k U y : ℕ) :=
  Fintype.card (Ground (p^colors k)) * (p^row k)^2 * (y^area k U * p^E k)

def rawLimit (p k U y : ℕ) :=
  Net.limit (p^colors k) (p^J k * p^E k) (2*escape k)
    (p^J k) (y^area k U) (p^E k) (y^10) (rectangle k U)

theorem raw_example [Fact p.Prime] (hk : 0 < k) (hy : 1 < y) (large : 2*escape k+1 < p)
    (upper : p ≤ 2*y^P k U) (room : 2^row k ≤ y)
    (built : Built (p^J k) (y^area k U) (p^E k) (y^10)) :
    Example (rawOrder p k U y) (p^one k * y^area k U) (2*y) (rawLimit p k U y) := by
  obtain ⟨I,O,fi,fo,ne,rel,hd⟩ := built
  have pos : 0 < B k := by unfold B; have := E_pos k; positivity
  obtain ⟨F,f,ff,card⟩ := field_at p (B k) pos
  have hp : 1 < p := by omega
  obtain ⟨S⟩ := spaces_at hk hp large card
  have size := population_at card
  have test := rectangles_at hy (size.le.trans (prime_power upper room))
  have fit : (Fintype.card (Fin (p^colors k)))^2 ≤ Fintype.card F := by
    rw [Fintype.card_fin,card]
    have h := field_size k hp
    omega
  have h := model (frame _) S hd le_rfl fit (by positivity) (by omega)
    (show 0 < rectangle k U by unfold rectangle; omega) test
  rw [size,Fintype.card_fin,← pow_add] at h
  exact h

end
end EightCycle.Power
