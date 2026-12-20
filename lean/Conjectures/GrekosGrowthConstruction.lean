import Conjectures.GrekosGrowthRemove
import Conjectures.GrekosGrowthFill

/-! Assemble the modular row construction and the digit device.
When k = h, even the two ordinary rows with the same residue can be
used. Their positions are distinguished by the two labels. -/

namespace GrekosOrderGrowth
open Finset
open scoped Classical
noncomputable section

variable {P S T : Set ℕ} {h k m R b H N : ℕ}

theorem make_gap (hh : 3 ≤ h) (op : Ordinary P h m) (hs : P ⊆ S)
    (hk : h ≤ k) (hu : k ≤ 2*h-2) (hb : b ≤ R)
    (alt : (k=h ∧ b=0) ∨ Separated S h m b) :
    ∃ T H N, Gap P S T h k m R b H N := by
  obtain ⟨a,c⟩ := GapRows.rows hh op hk alt
  let _ : Nonempty (Fin m) := ⟨⟨0,op.pos⟩⟩
  obtain ⟨T,H,N,d⟩ := device a hh op R (k-1) (by omega) (by omega)
    (fun i => ⟨le_trans (by omega) (c.lengths i).1,(c.lengths i).2.trans hu⟩) c.allowed
  exact ⟨T,H,N,c.gap d hh op hs hu hb⟩
end
end GrekosOrderGrowth
