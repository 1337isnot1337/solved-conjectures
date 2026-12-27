-- Prove2Me statement interface only. The proof is linked in SUPPORT.md.
-- https://prove2.me/theorems/29f32822-8b08-5661-a008-8e45c938c47d?view=graph (Apache-2.0).
import Mathlib
import Definitions.Def_Prove2MeRestrictedBases
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace U425

theorem core (A : Finset ℕ) (y : ℕ → ℝ) (hA : 0 < A.card) (hy : ∀ i ∈ A, |y i| ≤ 1/2)
    (J : Finset ℕ) (x e : ℕ → ℝ) (hx : ∀ j ∈ J, |x j| ≤ 1) (δ : ℝ)
    (hconv : ∀ g : ℝ → ℝ, (∑ i ∈ A, ∑ k ∈ A, g (y i + y k)) / (A.card : ℝ)^2 =
      δ * ∑ j ∈ J, g (x j) + ∑ j ∈ J, e j * g (x j))
    (hodd : ∀ g : ℝ → ℝ, (∀ z, g (-z) = - g z) → ∑ j ∈ J, g (x j) = 0)
    (hcos : ∀ t : ℝ, 3 ≤ t → t ≤ 27/2 →
      |δ * ∑ j ∈ J, Real.cos (t * x j) - 806/1000 * Real.sin t / t| ≤ 1/10000000)
    (he : ∑ j ∈ J, e j = 194/1000)
    (hlam : ∑ j ∈ J, (|e j| - e j) ≤ 4/100000) : False := by sorry

end U425
