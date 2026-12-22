import Conjectures.PCFTestMask
import Conjectures.PCFTestStage

namespace PCF
open Finset
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}

theorem badTest_reads (N : V → Finset V) (A : V → Finset C) (B : Finset (Finset V))
    (draw : V → W → Option C) (R r J : ℕ) (ε : ℝ) (S : Finset V) :
    Reads (reach N B (2*r+1) S) (badTest (R:=R) N A B draw r J ε S) := by
  intro u v eq
  have same : ∀ x ∈ S, u x = v x := fun _ hx => eq _ (subset_reach _ _ _ _ hx)
  have first : ∀ x ∈ near N B S, u x = v x := by
    intro x hx
    apply eq
    rw [reach]
    exact near_mono N B (subset_reach _ _ _ _) hx
  have colors : ∀ x ∈ S, resultColor N A draw r u x = resultColor N A draw r v x :=
    fun _ hx => resultColor_reads A draw eq hx
  unfold badTest
  refine not_congr (and_congr ?_ (not_congr (overload_reads N B S _ ε u v first)))
  exact ⟨fun h => h.transfer same colors,
    fun h => h.transfer (fun x hx => (same x hx).symm) (fun x hx => (colors x hx).symm)⟩

end
end PCF
