import Conjectures.Erdos1032ScaleParameters
import Conjectures.Erdos1032ScaleTransfer
import Conjectures.Erdos1032JoinLower
import Conjectures.Erdos1032TableWidths
import Conjectures.Erdos1032TableSize
import Conjectures.Erdos1032TableSeats

/-! The varying padding widths realize a whole interval of orders at every large dyadic scale. -/

namespace Erdos1032
open Finset
open scoped Classical
noncomputable section

open Filter

def Construction : Prop :=
  ∀ {k H R m : ℕ} [NeZero k], 0 < m → ∀ (_a : Address k H R m) (w : Width H m)
    (t : Table.Slots (Digit k) H) (_E : Seats k H R m),
    ∃ F : World k → Vertex k R w → Hue, Certificate F (Vertex.Mark w t) m

theorem interval (done : Construction) : Interval := by
  obtain ⟨C,_,param⟩ := parameters
  obtain ⟨K,pos,fit⟩ := widths C
  refine ⟨K,pos,?_⟩
  filter_upwards [param,eventually_ge_atTop 1] with h data ph
  obtain ⟨k,H,R,pk,hh,pr,rc,hc,light,⟨a⟩,bound⟩ := data
  let : NeZero k := ⟨pk.ne'⟩
  have pm : 0 < 2^h := Nat.pow_pos (by decide)
  obtain ⟨t⟩ := Table.slots (D:=Digit k) light
  obtain ⟨E⟩ := seats (k:=k) (ph.trans hh) pr pm bound
  obtain ⟨N,W,lo,hi,span,fill⟩ := fit (k:=k) ph hh pr rc hc light
  refine ⟨N,W,lo,hi,span,?_⟩
  intro j hj
  obtain ⟨w,size⟩ := fill j hj
  obtain ⟨_,cert⟩ := done pm a w t E
  exact cert.on_fin size

end
end Erdos1032
