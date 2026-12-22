import Conjectures.ABSSFlowCuts
import Conjectures.ABSSFlowPairs

/-! A doubly stochastic matrix with the required marginal upper bounds. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

theorem fractional {V : Type} {X I : Finset V} {w : V → V → ℝ}
    (size : X.card = I.card) (pos : 0 < X.card)
    (hw : ∀ x ∈ X, ∀ i ∈ I, 0 ≤ w x i)
    (row : ∀ x ∈ X, 9/10*(X.card:ℝ) ≤ ∑ i ∈ I, w x i)
    (col : ∀ i ∈ I, 9/10*(X.card:ℝ) ≤ ∑ x ∈ X, w x i)
    (excess : ∀ i ∈ I, ∑ j ∈ I, max ((∑ x ∈ X, w x i * w x j)-(X.card:ℝ)) 0 ≤
      (X.card:ℝ)^2/100) :
    ∃ P : V → V → ℝ,
      (∀ x i, x ∉ X ∨ i ∉ I → P x i = 0) ∧ (∀ x i, 0 ≤ P x i) ∧
      (∀ x ∈ X, ∀ i ∈ I, (X.card:ℝ)*P x i ≤ 16*w x i) ∧
      (∀ x ∈ X, ∑ i ∈ I, P x i = 1) ∧ (∀ i ∈ I, ∑ x ∈ X, P x i = 1) := by
  obtain ⟨P,cap,rows,cols⟩ := CliqueFreePacking.flow_of_cuts (d:=(X.card:ℝ)/16)
    size (by positivity) hw (Flow.cuts size row col excess)
  refine ⟨fun x i => if x ∈ X ∧ i ∈ I then P x i else 0,?_,?_,?_,?_,?_⟩
  · intro x i h
    exact ite_eq_right (fun a => h.elim (· a.1) (· a.2))
  · intro x i
    dsimp only
    split
    · next h => exact (cap x h.1 i h.2).1
    exact le_rfl
  · intro x hx i hi
    simp only [hx,hi,and_self,ite_true]
    linarith [(cap x hx i hi).2]
  · intro x hx
    exact (sum_congr rfl (fun _ hi => ite_eq_left ⟨hx,hi⟩)).trans (rows x hx)
  · intro i hi
    exact (sum_congr rfl (fun _ hx => ite_eq_left ⟨hx,hi⟩)).trans (cols i hi)

end
end ABSS
