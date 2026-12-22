import Conjectures.Erdos1032Roles

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m} {t : Slots (Digit k) H}
  {E : Seats k H R m} {F : World k → Vertex k R w → Hue}
  {s : World k} {g : Vertex k R w → Hue}

theorem Circuit.constant [NeZero k] (ok : Circuit a w t E F) (resp : Respects F g)
    (light : ∀ x, g (lamp x) = Table.eval x s)
    (z : Gate k) (l : Mode → Hue) (val : ∀ u, live a w u z = l u.2.1) :
    g (post E w s.1 z) = l s.2.1 := by
  let y := g (post E w s.1 z)
  by_contra miss
  let block (i : Mode) (_ : Bool) := if i = s.2.1 then y else l i + 1
  have safe (u : World k) : live a w u z ≠ block u.2.1 (u.2.2 (false,0)) := by
    rw [val]
    unfold block
    split
    next eq => rw [eq]; exact Ne.symm miss
    exact (Seats.next_ne _).symm
  exact ok.forbid resp light z (false,0) block safe (by simp [block,y])

theorem Circuit.root [NeZero k] (ok : Circuit a w t E F) (resp : Respects F g)
    (light : ∀ x, g (lamp x) = Table.eval x s)
    (f : Family) (dest : f.1 = s.2.1.dest) (v : Word k) :
    g (post E w s.1 (pin f node 0 v)) = f.z := by
  have h := ok.constant resp light (pin f node 0 v)
    (fun u => if u.dest = f.1 then f.z else f.c) (fun _ => live_top _ _ _ _ _)
  rwa [ite_eq_left dest.symm] at h

theorem Circuit.node_ne [NeZero k] (ok : Circuit a w t E F) (resp : Respects F g)
    (light : ∀ x, g (lamp x) = Table.eval x s)
    (f : Family) (v : Word k) (j : Fin (k+1)) :
    g (post E w s.1 (pin f Erdos1032.node j v)) ≠ f.w := by
  exact ok.forbid resp light _ (false,0) (fun _ _ => f.w) (fun u =>
    live_ne a w u (pin f Erdos1032.node j v))

theorem Circuit.subdiv (ok : Circuit a w t E F) (resp : Respects F g)
    (light : ∀ x, g (lamp x) = Table.eval x s)
    (f : Family) (i : Fin k) :
    let v := a.word s f
    g (post E w s.1 (pin f (cut (v i)) i.castSucc v)) ≠ f.w := by
  let v := a.word s f
  let z := pin f (cut (v i)) i.castSucc v
  let l (_ : Mode) (b : Bool) := if b = v i then f.w else f.c
  have safe (u : World k) : live a w u z ≠ l u.2.1 (u.2.2 (a.tap f i)) := by
    have eq : agrees i.castSucc (v i) (a.word u f) ↔ u.2.2 (a.tap f i) = v i :=
      ⟨fun h => h i.isLt,fun h _ => h⟩
    have b := live_ne a w u z
    change live a w u z ≠ (if agrees i.castSucc (v i) (a.word u f) then f.w else f.c) at b
    simpa only [l,eq] using b
  have h := ok.forbid resp light z (a.tap f i) l safe
  simpa only [l,show s.2.2 (a.tap f i) = v i from rfl,ite_true] using h

end
end Erdos1032
