import Conjectures.CompoundTraceCorrelations

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


/-- The signs of the two deletion inequalities depend only on which
sides of the bipartite graph the deleted vertices occupy. -/
theorem correlations (d : ℕ) (E : I → I → ℝ) (hE : Positive E) (r c : I → ℝ)
    (R C : Finset I) (hd : R.card+C.card ≤ d) :
    Across E r c R C ∧ Same E r c R C := by
  induction d generalizing E r c R C with
  | zero =>
    have he : R = ∅ := card_eq_zero.mp (by omega)
    simp [he,Across,Same]
  | succ d ih =>
    refine ⟨across_step hE ?_,same_step hE ?_⟩
    · intro i hi
      refine (ih (Function.swap E) (fun i j => hE j i) c r C (R.erase i) ?_).2
      have hp := card_pos.mpr ⟨i,hi⟩
      rw [card_erase_of_mem hi]
      omega
    intro i hi
    refine (ih E hE r c (R.erase i) C ?_).1
    have hp := card_pos.mpr ⟨i,hi⟩
    rw [card_erase_of_mem hi]
    omega

theorem across (hE : Positive E) (r c : I → ℝ) (R C : Finset I) : Across E r c R C :=
  (correlations _ E hE r c R C le_rfl).1

end
end CompoundTrace
