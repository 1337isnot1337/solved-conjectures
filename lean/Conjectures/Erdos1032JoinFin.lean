import Conjectures.Erdos1032JoinModel
import Conjectures.Erdos1032JoinCritical
import Conjectures.Erdos1032JoinDegree

/-! On finite initial segments, available orders add after subtracting the one common vertex. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {m n r : ℕ}

theorem Available.add (a : Available m (n+1)) (b : Available m (r+1)) (large : 4 ≤ m) :
    Available m (n+r+1) := by
  obtain ⟨G,left,l⟩ := a
  obtain ⟨H,right,s⟩ := b
  have p := l 0
  have q := s 0
  obtain ⟨y,e,_⟩ := extra_neighbor G 0 0 (by omega)
  obtain ⟨v,w,_⟩ := extra_neighbor H 0 0 (by omega)
  obtain ⟨g⟩ := finite_model (n:=n) (r:=r) 0 0
  exact ⟨g.joined G H y v,g.critical left right e w,g.degree large e w l s⟩

end
end Erdos1032.Join
