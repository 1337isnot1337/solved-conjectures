import Conjectures.CageShiftCore
import Conjectures.CageShiftMain

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

variable {o : V} {R k : ℕ}

theorem local_good (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (le : j+1+2*k ≤ r) (room : 2*j+k+2 ≤ R)
    (comm : ∀ a b, Close G R o a → Close G R o b →
      (G.adjMatrix ℝ * D) a b = (D * G.adjMatrix ℝ) a b)
    (zero : ∀ a b, Close G R o a → Close G R o b → Segment G (j+2*k) a b → D a b = 0) :
    o ∉ excluded G r D j := by
  intro h
  obtain ⟨x,hx,cx⟩ := near_bad h
  obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,ne⟩ := mem_filter.mp hp
  have seg := mem_shell.mp hp
  have cv := cx.join seg
  exact ne (local_shift hg reg hd comm le (by omega : j+(j+1)+k+1 ≤ R)
    (cx.mono (by omega)) cv seg zero)

theorem local_radial (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 3 ≤ d)
    (le : j+1+2*k ≤ r) (room : 2*j+k+2 ≤ R)
    (comm : ∀ a b, Close G R o a → Close G R o b →
      (G.adjMatrix ℝ * D) a b = (D * G.adjMatrix ℝ) a b)
    (zero : ∀ a b, Close G R o a → Close G R o b → Segment G (j+2*k) a b → D a b = 0) :
    Radial G D j o :=
  radial hg reg hd (by omega : j+1 ≤ r) (local_good hg reg (by omega) le room comm zero)
end
end MooreGap.Cage.Shift
