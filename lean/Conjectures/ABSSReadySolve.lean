import Conjectures.ABSSReadyRows
import Conjectures.ABSSLabelComplete

/-! Use the remaining window to finish at the last round. -/

namespace ABSS.Window
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {B d Q p K ε : ℝ}

variable (a : Window S B d Q p K ε) (room : Room B p K ε)

include a room

theorem solve {b : ℕ} (rows : Rows.Budget B d p K b)
    (labels : Label.Budget B d Q p K b 1600) : S.solved := by
  have h := a.ready room
  obtain ⟨g,r⟩ := Rows.subdivide h room.k1.le (fun _ hi => a.weight room true hi)
    (fun i _ j _ => by
      have pos := a.line_pos room true i
      change S.correlation i j ≤ _
      rw [mul_add,mul_one,relative,mul_div_cancel₀ _ pos.ne']
      linarith only [le_max_left (S.correlation i j - ((S.line true i).card:ℝ)) 0]) rows
  exact finish h r labels

end
end ABSS.Window
