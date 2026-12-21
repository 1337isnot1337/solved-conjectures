import Conjectures.PostageWitness
import Conjectures.PostageOneWord
import Conjectures.PostageFirstDeletion

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable [Fintype T]

def quota (h n m : ℕ) (T : Type) [Fintype T] :=
  n * Fintype.card (Scenario h n (T × Fin m))

def RoomTwo := ∀ s : Finset (Finset (T × Fin m)),
  Joint.Pattern h s → Joint.Shrink s G.A (quota h n m T)

theorem second_deletion (hh : 0 < h) (hn : 0 < n) (hr : G.RoomTwo) (e : G.Edge) :
    n * num (fun ω => Nonempty (G.Net ω e)) ≤ Fintype.card G.Ω := by
  have hw (ω : G.Ω) (he : Nonempty (G.Net ω e)) :
      ∃ c ∈ univ, G.Possible e ω c := by
    obtain ⟨N⟩ := he
    obtain ⟨c,hc⟩ := N.scenario hh hn
    exact ⟨c,mem_univ _,hc⟩
  have hb (c : Scenario h n (T × Fin m)) :
      quota h n m T * num (fun ω => G.Possible e ω c) ≤ Fintype.card G.Ω := by
    by_cases hv : G.Valid e c
    · exact scenario_bound hv (hr _ hv.1)
    rw [num_none (fun _ h => hv h.1),mul_zero]
    exact Nat.zero_le _
  have hu := union_cost univ (G.Possible e) hw (fun c _ => hb c)
  rw [card_univ,quota,mul_comm n,mul_assoc] at hu
  have hi : Nonempty (Scenario h n (T × Fin m)) := ⟨(∅,fun _ => (∅,⟨0,hn⟩))⟩
  exact Nat.le_of_mul_le_mul_left hu Fintype.card_pos

theorem deletions (hh : 0 < h) (hn : 0 < n) (h1 : G.RoomOne) (h2 : G.RoomTwo)
    (e : G.Edge) :
    n * num (fun ω => ¬G.Clean ω e) ≤ Fintype.card G.Ω + Fintype.card G.Ω := by
  refine le_trans ?_ (Nat.add_le_add (G.first_deletion hn h1 e) (G.second_deletion hh hn h2 e))
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  refine (num_mono ?_).trans (num_or _ _)
  intro ω hω
  by_cases ha : G.Alone ω e
  · exact .inr (Classical.byContradiction fun hb => hω ⟨ha,hb⟩)
  exact .inl ha

end
end Postage.Place.Stage
