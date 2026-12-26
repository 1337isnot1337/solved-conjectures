import Conjectures.CillerueloQuasiSidon.StageSecPlane
import Mathlib.Tactic

/-!
# A plane with a smaller code error is a plane with a larger one

`SecPlane.mono_eps`: the stages of a plane whose codes have error at most `ε'` can be recorded with
any larger error `ε` (the stage field `ε` only enters through `hε` and the bound `hBad`). A change of
plane can therefore create the new plane with the error of the next generation and still use it
with the error of the present one.
-/

open Finset

namespace CillerueloQuasiSidon

theorem SecPlane.mono_eps {P M Z : ℕ} {d : ℕ → ℤ × ℤ} {W : ℕ} {ε ε' : ℝ} {H Nd : ℕ}
    (hS : SecPlane P M Z d W ε' H Nd) (hle : ε' ≤ ε) : SecPlane P M Z d W ε H Nd := by
  intro p hp hp3 n c K hn hnp hcn hK c₁ n₁ c₂ n₂ h1 h2 d1 d2 d3 S E K' jS RS sd hS1 hSH hSE hEK
    hjS hRS hRSE hsd hsum
  obtain ⟨h₀, H'⟩ := hS p hp hp3 n c K hn hnp hcn hK c₁ n₁ c₂ n₂ h1 h2 d1 d2 d3 S E K' jS RS sd
    hS1 hSH hSE hEK hjS hRS hRSE hsd hsum
  refine ⟨h₀, fun h hh shift τ ordOf hsh => ?_⟩
  obtain ⟨s, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18,
    e19, e20, o1, o2, f1, f2, f3, f4, f5, f6, f7⟩ := H' h hh shift τ ordOf hsh
  have hZ0 : (0 : ℝ) ≤ (s.Z : ℝ) ^ 2 := by positivity
  have hε0 : 0 ≤ ε := by
    have := s.hε
    rw [e9] at this
    linarith
  have hBad' : ∀ a b i j, ((s.Bad a b i j).card : ℝ) ≤ ε * (s.Z : ℝ) ^ 2 := by
    intro a b i j
    refine (s.hBad a b i j).trans ?_
    rw [e9]
    exact mul_le_mul_of_nonneg_right hle hZ0
  refine ⟨{ s with ε := ε, hε := hε0, hBad := hBad' },
    e1, e2, e3, e4, e5, e6, e7, e8, rfl, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, ?_, o1,
    o2, f1, f2, f3, f4, f5, f6, f7⟩
  show 1 / (s.n : ℝ) + (if s.S = 1 then (0 : ℝ) else 1 / (s.S : ℝ)) + s.η + 2 * ε = _
  rw [e3, e4, e10]
  ring


/-- A plane with room for `H₂` secondary labels and `N₂` directions is one with fewer. -/
theorem SecPlane.mono_bounds {P M Z : ℕ} {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ} {H₁ H₂ N₁ N₂ : ℕ}
    (hS : SecPlane P M Z d W ε H₂ N₂) (hH : H₁ ≤ H₂) (hN : N₁ ≤ N₂) :
    SecPlane P M Z d W ε H₁ N₁ := by
  intro p hp hp3 n c K hn hnp hcn hK c₁ n₁ c₂ n₂ h1 h2 d1 d2 d3 S E K' jS RS sd hS1 hSH hSE hEK
    hjS hRS hRSE hsd hsum
  exact hS p hp hp3 n c K hn hnp (by omega) hK c₁ n₁ c₂ n₂ (by omega) (by omega) d1 d2 d3 S E K'
    jS RS sd hS1 (by omega) hSE hEK hjS hRS hRSE hsd hsum

end CillerueloQuasiSidon
