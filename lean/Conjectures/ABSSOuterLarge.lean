import Conjectures.ABSSOuterGraph

/-! The explicit large-order estimate uses the guest degree as its parameter. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

open SimpleGraph Real Filter Equiv

theorem large_order (done : Nibble) : ∀ᶠ d : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F H : SimpleGraph V),
    F.CliqueFree 3 → 2*d^5 ≤ Fintype.card V → F.maxDegree ≤ d →
    (H.maxDegree:ℝ) ≤ ((10:ℝ)^13)⁻¹*log d/d*Fintype.card V →
    ∃ f : Perm V, ∀ ⦃x y⦄, F.Adj x y → ¬ H.Adj (f x) (f y) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Outer.oriented done),
    eventually_ge_atTop (1:ℕ)] with d applyAt hd
  intro V _ _ F H free order guest host
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have size : (d:ℝ)^(1.8:ℝ) ≤ Fintype.card V := calc
    _ ≤ (d:ℝ)^5 := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le dp (by norm_num)
    _ ≤ _ := by exact_mod_cast (show d^5 ≤ Fintype.card V by omega)
  exact applyAt F H (Or.inl free) size (Nat.cast_le.mpr guest) host

end
end ABSS
