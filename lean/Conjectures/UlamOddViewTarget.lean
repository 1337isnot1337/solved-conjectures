import Conjectures.UlamOddViewLabel
import Conjectures.UlamOddViewTier

namespace Ulam.Odd.Low
open Finset Function Real
open scoped Classical
noncomputable section

variable {d b n z : ℕ} {A R : System (Fin n)} {W : Finset (Fin n)}

/-- Select a dense projection with z disjoint-side completions per head.
A fixed label and d projected vertices recover a (d+1)-set in the original
system. -/
theorem view (a : Uniform (arity d) A) (pos : 0 < A.card)
    (cap : ∀ s : Finset (Fin n), s.card = d+1 → codegree A s ≤ b) :
    ∃ (z : ℕ) (W : Finset (Fin n)) (R : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n)),
      0 < z ∧ z ≤ b ∧ Uniform (d+1) R ∧ A.card ≤ price d*z^2*R.card ∧
      (∀ e ∈ R, e ⊆ W ∧ Disjoint (l e) W ∧ (l e).card ≤ d*z ∧
        z ≤ ((around A e).filter (fun f => f ⊆ l e)).card) ∧
      (∀ s : Finset (Fin n), ∀ i, s.card = d → (R.filter fun e => s ⊆ e ∧ i ∈ l e).card ≤ b) := by
  obtain ⟨z,W,R,lo,hi,u,c,f⟩ := view_tier a pos cap
  choose! l dis sz w using fun e (he : e ∈ R) => view_label a (u _ he) (f _ he).2
  exact ⟨z,W,R,l,lo,hi,u,c,fun e he => ⟨(f _ he).1,dis e he,sz e he,(w e he).1⟩,
    view_light cap (fun _ h => (f _ h).1) (fun _ h => (w _ h).2)⟩

end
end Ulam.Odd.Low
