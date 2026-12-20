import Conjectures.ABSSOuterBoard

/-! Packing in either orientation at real degree thresholds. -/

namespace ABSS.Outer
open Finset
open scoped Classical
noncomputable section

open SimpleGraph Real Filter

theorem oriented (done : Nibble) : ∀ᶠ d : ℝ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F H : SimpleGraph V),
    F.CliqueFree 3 ∨ H.CliqueFree 3 → d^(1.8:ℝ) ≤ Fintype.card V →
    (F.maxDegree:ℝ) ≤ d → (H.maxDegree:ℝ) ≤ ((10:ℝ)^13)⁻¹*log d/d*Fintype.card V →
    Packs F.Adj H.Adj := by
  filter_upwards [shaped done,eventually_ge_atTop (5:ℝ)] with d solve large
  intro V _ _ F H free order a c
  obtain ⟨n,B,lo,hi,g,p,q⟩ := size (V:=V) large
    ((rpow_le_rpow_of_exponent_le (show 1 ≤ d by linarith) (by norm_num : (1.45:ℝ) ≤ 1.8)).trans order)
  exact solve (setup g F H free) lo hi n
    (fun x => (Nat.cast_le.mpr (degree F x)).trans a) p q
    (fun i => (Nat.cast_le.mpr (degree H i)).trans c)

end
end ABSS.Outer
