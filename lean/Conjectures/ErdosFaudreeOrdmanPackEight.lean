import Conjectures.ErdosFaudreeOrdmanPackOverlap

namespace ErdosFaudreeOrdmanRectangle.Packing
open Lift
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem valid_eight : Valid 8 320 := by decide +kernel

theorem data_eight :
    Data (masks 8) coord (fun i j => (priceCode 8 i.card j.card : ℝ)/1000)
      (fun i => (capCode 8 i.card : ℝ)/1000) (320/1000) := by
  simpa only [Nat.cast_ofNat] using data (by decide) valid_eight

end
end ErdosFaudreeOrdmanRectangle.Packing
