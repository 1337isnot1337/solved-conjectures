import Conjectures.CliqueFreePackingSharpTriangle
import Conjectures.CliqueFreePackingSharpColorings

/-! The common asymptotic order and the two coloring formulations
of the sharp triangle-free packing theorem. -/

namespace CliqueFreePacking.Sharp
open Finset Real Filter Sampling Drift
open scoped Topology
noncomputable section

theorem asymptotic_order :
    ∃ k : ℕ → ℕ, (∀ d, 0 < k d) ∧
      Tendsto (fun d => (k d:ℝ)*log d/d) atTop (𝓝 1) ∧
      ∀ᶠ d : ℕ in atTop, PackingAt 3 d (k d) :=
  integer_sequence triangle_free_packing

theorem correspondence_packings (C : ℝ) (h : 1 < C) :
    ∀ᶠ d : ℝ in atTop,
      let k := ⌈C*d/log d⌉₊
      ∀ {B : Type} [Fintype B] (G : SimpleGraph B) (M : B → Fin k → B → Fin k → Prop),
        NoClique G 3 → Degree G d → Forbidden G M →
        ∃ color : Fin k → B → Fin k, (∀ b, Function.Bijective fun i => color i b) ∧
          ∀ i b c, ¬ M b (color i b) c (color i c) := by
  filter_upwards [triangle_free_packing C h] with d pack
  intro k B _ G M tri deg hm
  exact correspondence pack tri deg hm

theorem list_packings (C : ℝ) (h : 1 < C) :
    ∀ᶠ d : ℝ in atTop,
      let k := ⌈C*d/log d⌉₊
      ∀ {B : Type} [Fintype B] {A : Type*} (G : SimpleGraph B) (L : B → Finset A),
        NoClique G 3 → Degree G d → (∀ b, (L b).card = k) →
        ∃ color : Fin k → B → A, (∀ i b, color i b ∈ L b) ∧
          (∀ b, ∀ x ∈ L b, ∃! i, color i b = x) ∧
          ∀ i b c, G.Adj b c → color i b ≠ color i c := by
  filter_upwards [triangle_free_packing C h] with d pack
  intro k B _ A G L tri deg size
  exact list_packing pack tri deg L size

end
end CliqueFreePacking.Sharp
