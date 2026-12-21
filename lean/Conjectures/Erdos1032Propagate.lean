import Conjectures.Erdos1032Pin
import Conjectures.Erdos1032MoveMark

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m} {t : Slots (Digit k) H}
  {E : Seats k H R m} {F : World k → Vertex k R w → Hue}
  {s : World k} {g : Vertex k R w → Hue}

theorem carry (z w x y : Hue) (h : z ≠ w) (xw : x ≠ w) (xz : x ≠ z)
    (yw : y ≠ w) (xy : x ≠ y) : y = z := by decide +revert

/-- Along the selected address, each pair of consecutive nodes has the
same color as the root because its subdivision point excludes the same hue. -/
theorem Circuit.propagate [NeZero k] (ok : Circuit a w t E F) (resp : Respects F g)
    (light : ∀ x, g (lamp x) = Table.eval x s)
    (f : Family) (dest : f.1 = s.2.1.dest) :
    ∀ x, hits a w (s.1+1) f (a.read (a.word s f)) x →
      g x ≠ f.z ∧ g x ≠ f.second s.2.1 := by
  let v := a.word s f
  have all (j : Fin (k+1)) : g (post E w s.1 (pin f node j v)) = f.z := by
    induction j using Fin.induction with
    | zero => exact ok.root resp light f dest v
    | succ i ih =>
      have first := resp _ _ (fun u => (ok.path s.1 f v i u).1)
      rw [ih] at first
      exact carry _ _ _ _ f.zw (ok.subdiv resp light f i) first
        (ok.node_ne resp light f v i.succ) (resp _ _ (fun u => (ok.path s.1 f v i u).2))
  have eq := ok.constant resp light (pin f aux (Fin.last k) v) f.second (fun _ => rfl)
  intro x h
  rw [← all (Fin.last k),← eq]
  exact ⟨(resp _ _ (fun u => (ok.wire s.1 f v x h u).1)).symm,
    (resp _ _ (fun u => (ok.wire s.1 f v x h u).2)).symm⟩

end
end Erdos1032
