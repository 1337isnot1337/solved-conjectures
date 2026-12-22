import Conjectures.CliqueFreePackingSharpDiagonal
import Conjectures.CliqueFreePackingConditional

/-! A common sequence of integer part sizes for all permitted
triangle-free covers at each sufficiently large degree bound. -/

namespace CliqueFreePacking.Sharp
open Finset Real Sampling Drift Filter
open scoped Classical Topology
noncomputable section

def PackingAt (r : ℕ) (d : ℝ) (k : ℕ) :=
  ∀ {B V : Type} [Fintype B] [Fintype V] (G : SimpleGraph V) (parts : B → Finset V),
    NoClique G r → (∀ v, ∃! b, v ∈ parts b) → (∀ b, (parts b).card = k) →
    Degree G d →
    (∀ b t, b ≠ t → ∀ u ∈ parts t, ∀ v ∈ parts b, ∀ w ∈ parts b,
      G.Adj v u → G.Adj w u → v = w) →
    ∃ P : Fin k → Set V, (∀ v, ∃! i, v ∈ P i) ∧
      (∀ i b, ∃! v, v ∈ P i ∧ v ∈ parts b) ∧
      (∀ i, (P i).Pairwise fun v u => ¬ G.Adj v u)

theorem sequence (h : ∀ C : ℝ, 1 < C → ∀ᶠ d : ℝ in atTop, Packing 3 C d) :
    ∃ k : ℝ → ℕ, (∀ d, 0 < k d) ∧
      Tendsto (fun d => (k d:ℝ)*log d/d) atTop (𝓝 1) ∧
      ∀ᶠ d : ℝ in atTop, PackingAt 3 d (k d) :=
  diagonal (PackingAt 3) h

theorem integer_sequence (h : ∀ C : ℝ, 1 < C → ∀ᶠ d : ℝ in atTop, Packing 3 C d) :
    ∃ k : ℕ → ℕ, (∀ d, 0 < k d) ∧
      Tendsto (fun d => (k d:ℝ)*log d/d) atTop (𝓝 1) ∧
      ∀ᶠ d : ℕ in atTop, PackingAt 3 d (k d) := by
  obtain ⟨k,hk,t,p⟩ := sequence h
  exact ⟨fun d => k d,fun _ => hk _,t.comp tendsto_natCast_atTop_atTop,
    tendsto_natCast_atTop_atTop.eventually p⟩
end
end CliqueFreePacking.Sharp
