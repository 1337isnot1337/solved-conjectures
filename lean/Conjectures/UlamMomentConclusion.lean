import Conjectures.UlamMomentCollect
import Conjectures.UlamMomentGlue

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {n r K k : ℕ}

open UnavoidablePartite UnavoidableBranching

theorem conclusion (bound : MomentBound) (hn : 0 < n) {H : Fin k → System (Fin n)}
    (i : Fin k) (j : Fin K → Fin k) (cover : ∀ l, l = i ∨ ∃ a, j a = l)
    (S : Fin k → Finset (Fin 3 → Fin n)) (part : ∀ l, Partite (S l))
    (sub : ∀ l, ∀ e ∈ S l, edge e ∈ H l) (U : Finset (Fin n)) (r : Fin n → ℕ)
    (h : ∀ y ∈ U, Affordable (row (S i) y) (fun a => row (S (j a))) (r y) U.card) :
    ∃ F, Piece H F ∧ (1/2:ℝ)^2*(∑ y ∈ U, (r y:ℝ)) ≤ 4*(4^K*4)*F.card := by
  obtain ⟨ω,D,_,f,good,large⟩ := collect bound hn _ _ _ _ h
  obtain ⟨F,p,eq⟩ := witness_glue i j cover S part sub good
  exact ⟨F,p,by rw [eq,Nat.cast_sum]; exact large⟩

end
end Ulam.Moment
