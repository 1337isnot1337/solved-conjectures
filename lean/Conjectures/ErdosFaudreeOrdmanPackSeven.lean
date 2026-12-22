import Conjectures.ErdosFaudreeOrdmanPackOverlap

namespace ErdosFaudreeOrdmanRectangle.Packing
open Lift
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem valid_seven : Valid 7 354 := by decide +kernel

theorem data_seven :
    Data (masks 7) coord (fun i j => (priceCode 7 i.card j.card : ℝ)/1000)
      (fun i => (capCode 7 i.card : ℝ)/1000) (354/1000) := by
  simpa only [Nat.cast_ofNat] using data (by decide) valid_seven

end
end ErdosFaudreeOrdmanRectangle.Packing
