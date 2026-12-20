import Conjectures.CliqueFreePackingSharpParameters
import Conjectures.CliqueFreePackingSharpTransition
import Conjectures.CliqueFreePackingSharpOutcome

/-! Extend a successful prefix using the single outcome satisfying all
board tests. The parts remain fixed under the update. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift Iteration
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V}
    {parts : B → Finset V} {C η α d r X U μ θ : ℝ} {n T t : ℕ}

theorem Level.advance (s : Level C η α n d r X U μ θ k) (c : Clock X r θ T) (ht : t ≤ T)
    (run : Run (k:=k) G parts D f (design d r X η α θ k) U η t) (tri : NoClique G 3)
    (unique : ∀ v, ∃! b, v ∈ parts b) (degree : Degree G d)
    (matching : ∀ b j, b ≠ j → ∀ u ∈ parts j, ∀ v ∈ parts b, ∀ w ∈ parts b,
      G.Adj v u → G.Adj w u → v = w) :
    ∃ D' f', Run (k:=k) G parts D' f' (design d r X η α θ k) U η (t+1) := by
  classical
  have hm : CoverMatching G D := by simpa only [CoverMatching,run.part] using matching
  have own : ∀ v, ∃! b, v ∈ (D b).part := by simpa only [run.part] using unique
  obtain ⟨F,y,L,u,h,v,ok⟩ := s.round c ht run hm tri own degree
  have e := h.outcome (s.mean c) u v ok
  exact ⟨_,_,e.advance_run v run s.load_positive.le (Dyadic.high_one s.dist)
    (h.M_cap u) (h.unmarked u) h.offers.idle⟩

end
end CliqueFreePacking.Sharp
