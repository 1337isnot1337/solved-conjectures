import Conjectures.CliqueFreePackingSharpBase
import Conjectures.CliqueFreePackingSharpInduction
import Conjectures.CliqueFreePackingSharpFinish

/-! Independent transversals of a triangle-free correspondence cover
for every fixed leading constant greater than one. -/

namespace CliqueFreePacking.Sharp
open Finset Real Filter Sampling Drift
noncomputable section

theorem triangle_free_packing (C : ℝ) (hC : 1 < C) :
    ∀ᶠ d : ℝ in atTop, Packing 3 C d := by
  obtain ⟨η,α,n,c⟩ := select_constants hC
  filter_upwards [c.eventually,Sharp.finish c.pos c.small] with d s fin
  obtain ⟨T,clock⟩ := s.stop
  intro B V _ _ G parts tri unique size degree matching
  obtain ⟨D,f,run⟩ := s.run_to_stop clock tri unique degree matching
    (s.begin_run unique degree size)
  exact fin s clock G parts unique matching degree D f run

/-- The degree and triangle restrictions apply to the graph on the
individual colors. Its graph of parts can contain triangles. -/
theorem independent_transversals (C : ℝ) (hC : 1 < C) :
    ∀ᶠ d : ℝ in atTop,
      let k := ⌈C*d/log d⌉₊
      ∀ {B V : Type} [Fintype B] [Fintype V] (G : SimpleGraph V) (parts : B → Finset V),
        NoClique G 3 → (∀ v, ∃! b, v ∈ parts b) → (∀ b, (parts b).card = k) →
        Degree G d →
        (∀ b t, b ≠ t → ∀ u ∈ parts t, ∀ v ∈ parts b, ∀ w ∈ parts b,
          G.Adj v u → G.Adj w u → v = w) →
        ∃ P : Fin k → Set V, (∀ v, ∃! i, v ∈ P i) ∧
          (∀ i b, ∃! v, v ∈ P i ∧ v ∈ parts b) ∧
          (∀ i, (P i).Pairwise fun v u => ¬ G.Adj v u) :=
  triangle_free_packing C hC

end
end CliqueFreePacking.Sharp
