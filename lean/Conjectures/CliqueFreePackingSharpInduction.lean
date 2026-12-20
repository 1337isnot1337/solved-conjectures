import Conjectures.CliqueFreePackingSharpAdvance

/-! Iterate the one-step extension until the first stopping time.
The degree and matching hypotheses refer to the original parts. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift Iteration
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V}
    {parts : B → Finset V} {C η α d r X U μ θ : ℝ} {n T t : ℕ}

theorem Level.run_to_stop (s : Level C η α n d r X U μ θ k) (c : Clock X r θ T)
    (tri : NoClique G 3) (unique : ∀ v, ∃! b, v ∈ parts b) (degree : Degree G d)
    (matching : ∀ b j, b ≠ j → ∀ u ∈ parts j, ∀ v ∈ parts b, ∀ w ∈ parts b,
      G.Adj v u → G.Adj w u → v = w)
    (init : ∃ D f, Run (k:=k) G parts D f (design d r X η α θ k) U η 0) :
    ∃ D f, Run (k:=k) G parts D f (design d r X η α θ k) U η T := by
  suffices step : ∀ t ≤ T, ∃ D f, Run (k:=k) G parts D f (design d r X η α θ k) U η t from
    step T le_rfl
  intro t ht
  induction t with
  | zero => exact init
  | succ t ih =>
    have hl := Nat.le_of_succ_le ht
    obtain ⟨D,f,h⟩ := ih hl
    exact s.advance c hl h tri unique degree matching

end
end CliqueFreePacking.Sharp
