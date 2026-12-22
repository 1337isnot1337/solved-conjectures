import Conjectures.CageOddOrder
import Conjectures.CageOddNorm

/-! For the odd-girth walk polynomial, the residual bounds distance to the
nearest root uniformly in the radius and the boundary parameter. -/

namespace MooreGap.Cage.Odd

theorem clusters {s : ℕ} (hs : 0 < s) {b : ℝ} (hb : 0 < b) (h1 : b ≤ 1) :
    ∃ a : Fin s → ℝ, StrictAnti a ∧ (∀ i, -2 < a i ∧ a i < Roots.alpha i) ∧
      (∀ i j, i < j → Roots.alpha j < a i) ∧ (∀ i, F b s (a i) = 0) ∧
      (∀ x : ℝ, ∃ i, |x - a i| ≤ |F b s x|) := by
  choose a lo hi sep root using between (s:=s) hb h1
  have anti : StrictAnti a := fun i j hij => (hi j).trans (sep i j hij)
  exact ⟨a,anti,fun i => ⟨lo i,hi i⟩,sep,root,near hs anti.injective root⟩

end MooreGap.Cage.Odd
