import Conjectures.GrekosGrowthLimit
import Conjectures.GrekosGrowthGroups
import Conjectures.GrekosGrowthConstruction

/-! Simultaneous prescriptions for all subsets of the sequence of marks. -/

namespace GrekosOrderGrowth

theorem prescribed_nat {h : ℕ} (hh : 3 ≤ h) (k : ℕ → ℕ)
    (hk : ∀ i, h ≤ k i ∧ k i ≤ 2*h-2) :
    ∃ A : Set ℕ, ∃ b : ℕ → ℕ, Prescribed A b h k := by
  have block : BlockSupply h := fun op R => new_block hh op R
  have gap : GapSupply h := fun op hs hl hu hb alt => make_gap hh op hs hl hu hb alt
  obtain ⟨u,a⟩ := Schedule.build hh hk block gap
  exact ⟨_,_,a.prescribed⟩

end GrekosOrderGrowth
