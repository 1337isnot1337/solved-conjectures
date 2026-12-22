import Conjectures.FourierPairsBad

/-! A finite obstruction to a concentration of the Fourier support on pair sums.
The fourth trace already allows diagonal entries, so repeated summands can stay. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Module (ZMod 2) G]

omit [DecidableEq G] [Module (ZMod 2) G] in
theorem covered_card (L : Finset G) (z : G) (f : G → ℝ) :
    (covered L z f).card ≤ (directed L (weight f z)).card := by
  have sub : covered L z f ⊆
      (directed L (weight f z)).image (fun p => z+p.1+p.2) := by
    intro x hx
    obtain ⟨s,a,ha,b,hb,rfl⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr
      ⟨mem_product.mpr ⟨ha,hb⟩,(mem_filter.mp s).2⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le

theorem finite_bound (L : Finset G) (bad : Finset (Finset G)) (z : G) (f : G → ℝ)
    (clean : ∀ Q ⊆ L, Q.card = 4 → Q ∉ bad → Stable L Q)
    (corr : ∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0) :
    (covered L z f).card ^ 2 ≤ 96*(bad.card +
      ((support f).card - (covered L z f).card) * (support f).card) + 24*L.card^3 := by
  have sym (a b) : weight f z a b = weight f z b a := congrArg f (swap z a b)
  exact (Nat.pow_le_pow_left (covered_card L z f) 2).trans
    ((four_count L _ sym).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (good_card z clean corr)) _))

end
end FourierDim.Pairs
