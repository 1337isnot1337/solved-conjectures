import Conjectures.FourierDepthBatch

/-! A query on the quotient can be made on any chosen representative.
The answer is adjusted by the known linear shift of the input. -/

namespace FourierDim.Depth.Tree
open Finset Project
noncomputable section

variable {G H : Type} (r : H → G) (off : H → ZMod 2)

def transport : Tree H → Tree G
  | leaf v => leaf v
  | query a branches => query (r a) fun i => transport (branches (i - off a))

theorem depth_transport (T : Tree H) : (T.transport r off).depth ≤ T.depth := by
  induction T with
  | leaf => exact le_rfl
  | query a f ih =>
    simp only [transport,depth]
    exact Nat.add_le_add_left (Finset.sup_le fun i _ =>
      (ih _).trans (Finset.le_sup (f:=fun j => (f j).depth) (mem_univ _))) _

theorem run_transport [AddCommGroup G] [Module (ZMod 2) G] [AddCommGroup H] [Module (ZMod 2) H]
    (x : Input G) (y : Input H) (eq : ∀ a, x (r a) - off a = y a)
    (T : Tree H) : (T.transport r off).run x = T.run y := by
  induction T with
  | leaf => rfl
  | query a f ih => rw [transport,run,run,eq,ih]

end
end FourierDim.Depth.Tree
