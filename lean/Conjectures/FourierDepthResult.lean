import Conjectures.FourierDepthInduction
import Conjectures.FourierGainResult

namespace FourierDim
open Filter

/-- The adaptive part of Theorem 2 in coefficient form. Each internal
node queries a single parity and the tree computes the signed Fourier
sum on every input, including the zero-support case. -/
theorem adaptive :
    ∃ C : ℝ, 0 < C ∧
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (f : G → ℝ), (∀ t, t ≠ 0 → ∑ x, f x * f (x+t) = 0) →
    ∃ T : Depth.Tree G, (T.depth:ℝ) ≤ C*((Pairs.support f).card:ℝ)^(0.49975:ℝ) ∧
      Depth.Computes T (Project.eval f) := by
  obtain ⟨N,big⟩ := eventually_atTop.1 gain
  let C := (N:ℝ) + 3
  have hc : 3 ≤ C := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have pos : 0 < C := lt_of_lt_of_le (by norm_num) hc
  have all (s : ℕ) : Depth.Feasible C s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      rcases le_total N s with h|h
      · intro G _ _ _ _ f card corr
        obtain ⟨D,pay⟩ := big s h f (Pairs.support f) rfl card corr
        rw [card] at pay
        exact Depth.reduce hc ih f corr D pay
      exact Depth.short pos.le ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (by norm_num)))
  refine ⟨C,pos,?_⟩
  intro G _ _ _ _ f corr
  exact all _ f rfl corr

end FourierDim
