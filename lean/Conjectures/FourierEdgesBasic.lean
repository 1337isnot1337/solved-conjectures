import Conjectures.FourierEnergyBasic

/-! An oriented edge consists of two endpoints and two labels. Both
orders of the labels are retained. Each label position is counted separately. -/

namespace FourierDim.Edges
open Finset Energy
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {S : Finset G} {s : ℝ} {u v x y : G}

def edges (S : Finset G) (s : ℝ) : Finset (G × G × G × G) :=
  (S ×ˢ S ×ˢ S ×ˢ S).filter fun q =>
    separate q ∧ q.1+q.2.1=q.2.2.1+q.2.2.2 ∧
    (r S (q.1+q.2.2.1):ℝ) ≤ s^(0.494:ℝ) ∧ (r S (q.1+q.2.2.2):ℝ) ≤ s^(0.494:ℝ) ∧
    (E S q.1:ℝ) ≤ s^(1.00425:ℝ) ∧ (E S q.2.1:ℝ) ≤ s^(1.00425:ℝ)

theorem mem_edges : (u,v,x,y) ∈ edges S s ↔
    u ∈ S ∧ v ∈ S ∧ x ∈ S ∧ y ∈ S ∧ separate (u,v,x,y) ∧ u+v=x+y ∧
    (r S (u+x):ℝ) ≤ s^(0.494:ℝ) ∧ (r S (u+y):ℝ) ≤ s^(0.494:ℝ) ∧
    (E S u:ℝ) ≤ s^(1.00425:ℝ) ∧ (E S v:ℝ) ≤ s^(1.00425:ℝ) := by
  simp only [edges,mem_filter,mem_product,and_assoc]

end
end FourierDim.Edges
