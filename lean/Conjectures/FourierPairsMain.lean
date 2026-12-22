import Conjectures.FourierPairsBound
import Conjectures.FourierCircuitFinal

namespace FourierDim
open Filter Finset Module
open scoped Classical

/-- Lemma 4. Assuming the small identification bound (1), no translate
of the pair sums of a small set covers more than 99.9% of the support.
The hypothesis on the coefficients is the off-zero part of the square
identity for a Boolean sign. -/
theorem pairs_bound : ∀ᶠ s : ℕ in atTop,
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (f : G → ℝ) (H : Finset G) (z : G),
    (Pairs.support f).card = s →
    (∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0) →
    (∀ D : Submodule (ZMod 2) G, (s:ℝ) - ((Pairs.support f).image D.mkQ).card ≤
      (s:ℝ)^(0.50025:ℝ) * finrank (ZMod 2) D) →
    (H.card:ℝ) ≤ (s:ℝ)^(0.50725:ℝ) →
    ((Pairs.covered H z f).card:ℝ) ≤ 0.999*s := by
  filter_upwards [Pairs.quotient_bound,tendsto_natCast_atTop_atTop.eventually sparse_quotient]
    with s bound small
  intro G _ _ _ _ f H z card corr gain size
  obtain ⟨D,dim,few⟩ := small H size
  exact bound f H z D card corr (gain D) size dim few

end FourierDim
