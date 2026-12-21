import Conjectures.EightCyclePlaneLines

/-! For either choice of side the lifted area lies in a fiber of
size h or less. Each lift contributes at most two paths. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

variable {F T : Type} [Field F] [AddCommGroup T]
  {π : F →+ T} {p q u v a b c : Site F T}

variable [Fintype F] [Fintype T] {h : ℕ}

theorem point_bound (odd : (2:F) ≠ 0) (bound : smallFibers π h) (p q : Site F T) :
    (fourPaths (hit π) p q).card ≤ 2*h := by
  refine fiber_count bound _ (leftCode p q) _ (fun _ s => left_fixed s) ?_
  intro s hs t ht w hw st sw ne diff
  have a := left_turn hs
  have b := left_turn ht
  have c := left_turn hw
  rw [← st] at b
  rw [← sw] at c
  exact left_inj ht hw (Turn.unique_other odd a b c
    (fun e => ne (left_inj hs ht e)) (fun e => diff (left_inj hs hw e)))

theorem line_bound (odd : (2:F) ≠ 0) (bound : smallFibers π h) (a b : Site F T) :
    (fourPaths (flip (hit π)) a b).card ≤ 2*h := by
  refine fiber_count bound _ (rightCode a b) _ (fun _ s => right_fixed s) ?_
  intro s hs t ht w hw st sw ne diff
  have m := right_cross hs
  have n := right_cross ht
  have l := right_cross hw
  rw [← st] at n
  rw [← sw] at l
  have i := m.pair n (fun e => ne (right_inj odd hs ht st e))
  have j := m.pair l (fun e => diff (right_inj odd hs hw sw e))
  exact right_inj odd ht hw (st.symm.trans sw) (add_left_cancel (i.trans j.symm))

theorem bounds (odd : (2:F) ≠ 0) (bound : smallFibers π h) :
    GraphBounds (hit π) (2*h) :=
  ⟨two,three,fun p q _ => point_bound odd bound p q,fun a b _ => line_bound odd bound a b⟩

end
end EightCycle.Plane
