import Conjectures.ErdosFaudreeOrdmanFourSquareTwoRows
import Conjectures.ErdosFaudreeOrdmanFourSquareTransfer

/-! The two tests exclude an active high square. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {i j k : Face} {v : Vec} {m : ℝ}

namespace Frame
variable (f : Frame Y x)

theorem adaptive (h : Dual (masks 4) Y) (s : Stationary Y x)
    (hot : 93/100 ≤ f.A f.a + f.A f.c) : bilinear x Y x ≤ 1/7 := by
  obtain ⟨w,t,e⟩ := equilibrium (f.good h)
  have ht : f.Hot := .inl hot
  refine adaptive_bound (S:=f.inside) (Q:=f.Q w) (D:=1/7-t) h s (f.lift_nn e.nn)
    (f.lift_active (v:=w)) ((f.lift_sum w).trans e.one) (f.lift_mass h e.nn)
    (sub_nonneg.mpr (square_max (f.good h) e)) (fun _ => f.size) ?_
    (fun _ => f.leaf_cost h ht e) (fun _ => f.other_cost h hot e)
    (fun _ _ => f.other_pair h e) (fun _ _ _ => f.mixed_pair h ht e)
    (fun _ _ _ => f.mixed_large h ht e)
  intro i hi
  rw [f.inside_eq h e hi]
  linarith

include f in
theorem bound (h : Dual (masks 4) Y) (s : Stationary Y x) : bilinear x Y x ≤ 1/7 := by
  by_cases hot : f.Hot
  · obtain ⟨g,a⟩ := f.hot_frame hot
    exact g.adaptive h s a
  have nn (i) : (0:ℝ) ≤ (1:Vec) i := zero_le_one
  refine uniform_bound (S:=f.inside) (A:=f.A) h s (f.lift_nn nn) (f.lift_active (v:=1))
    ?_ ?_ (f.row_cap h) (fun _ _ => f.cold h hot) (fun _ _ => f.apart_bound h)
  · rw [f.lift_sum]
    simp
  intro i
  rw [← f.unit i]
  exact f.lift_mass h nn i

end Frame

theorem square (h : Dual (masks 4) Y) (s : Stationary Y x) (a : Square x Y) :
    bilinear x Y x ≤ 1/7 := by
  obtain ⟨f⟩ := frame a
  exact f.bound h s

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
