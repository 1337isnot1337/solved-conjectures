import Conjectures.KitaevCeiling
import Conjectures.KitaevPendingRun

/-! At even order, the deferred pieces are used only for their
balanced covers. The restoration argument is reserved for odd order. -/

namespace KitaevTours
open Finset Surplus

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : List V}

theorem SemiTransitive.even_bound (D : SemiTransitive G)
    (hn : 4 ≤ Fintype.card V) (even : Fintype.card V % 2 = 0) :
    WithinBound G := by
  obtain ⟨X,Y,opt,run,_⟩ := reduction D
  obtain ⟨W,H,f⟩ := run.frontier opt
  exact run.terminal.even_word f.portions (k:=Fintype.card V / 2) (by omega) (by omega)

theorem Represents.even_order (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (even : Fintype.card V % 2 = 0) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out :=
  hw.orientation.even_bound hn even

end KitaevTours
