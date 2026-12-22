import Conjectures.Erdos1032Propagate
import Conjectures.Erdos1032TableDigit
import Conjectures.Erdos1032MoveForced

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m} {t : Slots (Digit k) H}
  {E : Seats k H R m} {F : World k → Vertex k R w → Hue}
  {s : World k} {g : Vertex k R w → Hue}

theorem Circuit.forced [NeZero k] (ok : Circuit a w t E F)
    (g : Vertex k R w → Hue) (resp : Respects F g) :
    ∃ x y, Mark w t x y ∧ g x = g y := by
  obtain ⟨σ,s,known⟩ := Table.force (Choice := Mode) (Digit := Digit k)
    (fun x => g (lamp x)) (fun x y e =>
      resp _ _ (fun u => by rw [ok.light,ok.light]; exact e u))
  let p := fun x => σ.symm (g x)
  have l : ∀ x, p (lamp x) = Table.eval x s := fun x => by
    dsimp only [p]
    rw [known x,σ.symm_apply_apply]
  obtain ⟨x,y,h,e⟩ := conflict (t := t) (a := a) s p l
    (fun f dest => ok.propagate (resp.permute σ.symm) l f dest)
  exact ⟨x,y,h,σ.symm.injective e⟩

end
end Erdos1032
