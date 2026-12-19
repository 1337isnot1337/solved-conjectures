module

public import Conjectures.MajorityTournament.CostData

/-! # Kernel verification of the finite score tables -/

@[expose] public section

namespace MajorityTournament.Charge

def Checked (c lo hi : ℕ) :=
  ∀ d, lo ≤ d → d < hi → check (early c (min (d-c) 81)) (late c) c d = true

theorem checked_block {c lo hi : ℕ} (h : all (hi-lo) (fun i =>
    check (early c (min (lo+i-c) 81)) (late c) c (lo+i)) = true) :
    Checked c lo hi := by
  intro d hd he
  have a := all_ok h (d-lo) (by omega)
  rwa [Nat.add_sub_of_le hd] at a

theorem checked_join {c lo mid hi : ℕ} (h : Checked c lo mid)
    (t : Checked c mid hi) : Checked c lo hi := by
  intro d hd he
  by_cases hlt : d < mid
  · exact h d hd hlt
  · exact t d (by omega) he

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem safe_tables : safe early late = true := by decide +kernel

end MajorityTournament.Charge
