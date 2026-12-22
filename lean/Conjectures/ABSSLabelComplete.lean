import Conjectures.ABSSLabelSelect
import Conjectures.ABSSFlowComplete

/-! The completion step, including guest edges whose endpoints have the same parent group. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}

theorem finish (ready : Label.Ready S B d Q p K e)
    (rows : Label.Rows S g b C e) (budget : Label.Budget B d Q p K b C) :
    S.solved := by
  obtain ⟨h,blocks,rare,parent⟩ := Label.partition ready rows budget
  obtain ⟨f,bij,entry,good⟩ := assign_blocks S.X S.I g h G.R G.L (fun x i => S.w (x,i))
    budget.pb (fun _ _ => G.rs) (fun _ _ => G.ls) rows.apart blocks rare
  refine ⟨f,bij,?_,good⟩
  intro x hx
  obtain ⟨eq,pos⟩ := entry x hx
  refine ⟨?_,pos⟩
  exact (parent (f x) (bij.mapsTo hx)).symm.trans
    ((congrArg G.g eq).trans (rows.parent x hx))

end
end ABSS
