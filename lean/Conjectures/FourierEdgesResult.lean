import Conjectures.FourierEdgesWalk

/-! The walk of Lemma 6, assuming the oriented edge count. The edge
equation also holds at the unused symbols of each transition law. -/

namespace FourierDim.Edges
open Finset Filter Info
noncomputable section

theorem walk : ∀ᶠ s : ℕ in atTop,
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (S : Finset G), S.card = s → Energy.Gain S ((s:ℝ)^(0.50025:ℝ)) →
    0.0001*(s:ℝ)^2 ≤ (edges S s).card →
    ∃ X ⊆ S, X.Nonempty ∧ ∃ (W : Walk ↥X (Quad G) ↥S) (other : ↥X → Quad G → ↥S),
      (∀ u e, (W.dest u e).val + (W.label u e).val = u.val + (other u e).val) ∧
      (∀ u j, push (W.edge u) (W.label u) j ≤ 40000*(s:ℝ)^(-0.506:ℝ)) ∧
      (∀ u j, push (W.edge u) (other u) j ≤ 40000*(s:ℝ)^(-0.506:ℝ)) ∧
      (∀ u v, W.step u v ≤ 8/25) ∧ (∀ u, W.p u ≤ 20000*(s:ℝ)^(-0.99575:ℝ)) := by
  have grow := (tendsto_rpow_atTop (show (0:ℝ) < 0.49975 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),grow.eventually_ge_atTop 250000] with s hs large
  intro G _ _ _ _ S card gain size
  have pos : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  obtain ⟨X,h⟩ := prune (S:=S) pos (by rw [card]) size
  exact ⟨X,h.sub,h.nonempty,h.walk,h.second,h.equation,h.bound large gain⟩

end
end FourierDim.Edges
