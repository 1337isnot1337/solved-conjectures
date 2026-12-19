import Conjectures.CoverProductNineCheck
import Conjectures.CoverProductNineLRAT

namespace CoverProduct.Nine
open Finset
noncomputable section


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem inspected : initial.all (fun c => check c) = true := by decide +kernel

theorem Form.impossible {N : Block → Prop} (h : Form N) : False := by
  apply contradiction (val N)
  exact ⟨fun c hc => h.valid c (List.all_eq_true.mp inspected _ hc)⟩

end
end CoverProduct.Nine
