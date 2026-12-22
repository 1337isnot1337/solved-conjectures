import Conjectures.Erdos1032TableBinary
import Mathlib.Data.Finset.Powerset

namespace Erdos1032.Table
open Finset Function
open scoped Classical
noncomputable section

variable {S : Type} {f : (S → Fin 3) → Fin 3}
variable [Fintype S]

def fiber (f : (S → Fin 3) → Fin 3) (v : S → Fin 3) := univ.filter fun i => v i = f v

theorem mem_fiber {v : S → Fin 3} {i : S} : i ∈ fiber f v ↔ v i = f v := by
  simp [fiber]

theorem fiber_wins (p : Proper f) (n : Normal f) (v : S → Fin 3) : Wins f (fiber f v) := by
  obtain ⟨b,ne⟩ := different (f v)
  refine wins_of_first p n ne ((options p n _ _ _).resolve_right ?_)
  refine p _ _ ?_
  intro i
  by_cases h : v i = f v
  · rw [two,ite_eq_left (mem_fiber.mpr h),h]
    exact ne
  rw [two,ite_eq_right (mt mem_fiber.mp h)]
  exact Ne.symm h

theorem winner (p : Proper f) (n : Normal f) :
    ∃ A, Wins f A ∧ ∀ B, Wins f B → A.card ≤ B.card := by
  let T := (univ : Finset S).powerset.filter (Wins f)
  have m (A : Finset S) : A ∈ T ↔ Wins f A := by simp [T]
  have h : T.Nonempty := ⟨_,(m _).mpr (fiber_wins p n (fun _ => 0))⟩
  obtain ⟨A,hA,b⟩ := exists_min_image T card h
  exact ⟨A,(m _).mp hA,fun B hb => b B ((m _).mpr hb)⟩

end
end Erdos1032.Table
