import Conjectures.ABSSOuterApply
import Conjectures.ABSSOuterHost

/-! Triangle-free packing under the symmetric degree condition, for every order. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

open SimpleGraph Real Equiv

theorem all_orders (done : Nibble) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F H : SimpleGraph V) (D d : ℕ),
    1 ≤ D → 1 ≤ d → F.maxDegree ≤ D → H.maxDegree ≤ d → F.CliqueFree 3 →
    C*D*d/log (2+(min D d : ℕ)) ≤ Fintype.card V →
    ∃ f : Perm V, ∀ ⦃x y⦄, F.Adj x y → ¬ H.Adj (f x) (f y) := by
  obtain ⟨C,pos,bound⟩ := Outer.envelope done
  refine ⟨C,pos,?_⟩
  intro V _ _ F H D d D1 d1 hF hH tri size
  rcases le_total D d with a|a
  · rw [min_eq_left a,mul_right_comm C (D:ℝ) (d:ℝ)] at size
    exact Outer.apply_smaller bound F H D1 a hF hH (Or.inl tri) size
  · rw [min_eq_right a] at size
    exact Outer.swap (Outer.apply_smaller bound H F d1 a hH hF (Or.inr tri) size)

end
end ABSS
