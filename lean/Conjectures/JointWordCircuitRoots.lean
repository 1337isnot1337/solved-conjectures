import Conjectures.JointWordCircuitTrace
import Conjectures.JointWordBlockPeriod

/-! Distinct blocks give distinct circuits, even when one of the readings
runs backwards. Minimality rules out distinct equal phases within a block. -/

namespace FerayNonpower.Joint.BlockCircuit

open Equiv FreeGroup
open scoped Classical
noncomputable section

variable {α J : Type} (b : J → List (α × Bool))
    (hp : ∀ j, 0 < (b j).length) (hr : ∀ j, IsCyclicallyReduced (b j))

theorem match_forward (p q : Phase b) (hl : len b p = len b q)
    (he : ∀ k < len b p, (circuit b hr).forward p k = (circuit b hr).forward q k) :
    SameRoot (mk (b p.1)) (mk (b q.1)) := by
  have heq : reading b p = reading b q := by
    apply List.ext_getElem (by rw [reading_length,reading_length,hl])
    intro k hk _
    rw [forward_reading b hr, forward_reading b hr]
    exact he k (hk.trans_eq (reading_length b p))
  have hs := reading_root b p
  rw [heq] at hs
  exact hs.trans (reading_root b q).symm

theorem match_backward (p q : Phase b) (hl : len b p = len b q)
    (he : ∀ k < len b p, (circuit b hr).forward p k = (circuit b hr).backward q k) :
    SameRoot (mk (b p.1)) (mk (b q.1)) := by
  have heq : reading b p = invRev (reading b q) := by
    apply List.ext_getElem (by rw [invRev_length,reading_length,reading_length,hl])
    intro k hk _
    rw [forward_reading b hr, backward_reading b hr]
    exact he k (hk.trans_eq (reading_length b p))
  have hs := reading_root b p
  rw [heq, ← inv_mk] at hs
  exact hs.trans (reading_root b q).reverse.symm

include hp in
theorem roots
    (hmin : ∀ j (L : List (α × Bool)) (d : ℕ), 0 < d → SameRoot (mk (b j)) (mk L ^ d) →
      (b j).length ≤ L.length)
    (hd : ∀ i j, SameRoot (mk (b i)) (mk (b j)) → i = j) :
    (circuit b hr).Roots (len b) := by
  refine ⟨?_,fun p => hp p.1,closes b hr,least b hr,?_,?_,?_⟩
  · intro a
    exact not_inverse (x := a) (y := a) (fun _ => rfl)
  · rintro ⟨i,u⟩ ⟨j,v⟩ hs he
    have hij : i = j := (same_block b hp hr _ _).mp hs
    subst j
    apply congrArg (Sigma.mk i)
    apply rotation_rigid (b i) (hp i) (hmin i)
    intro k hk
    simpa only [forward_val] using he k hk
  · intro p q hl he
    exact (same_block b hp hr p q).mpr (hd _ _ (match_forward b hr p q hl he))
  · intro p q hl he
    exact (same_block b hp hr p q).mpr (hd _ _ (match_backward b hr p q hl he))

end
end FerayNonpower.Joint.BlockCircuit
