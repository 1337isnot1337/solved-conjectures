import Conjectures.PCFRoundStage

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}

theorem bid_some (e : bids N A g U ω x = some c) :
    x ∈ U ∧ select (spare N A g x) (ω x) = some c := by
  by_cases h : x ∈ U
  · exact ⟨h,by simpa [bids,h] using e⟩
  simp [bids,h] at e

theorem bid_valid (e : bids N A g U ω x = some c) :
    c ∈ A x ∧ ∀ y ∈ N x, g y ≠ some c := by
  obtain ⟨m,fresh⟩ := mem_sdiff.mp (select_mem (bid_some e).2)
  exact ⟨m,fun y hy h => fresh (mem_filter.mpr ⟨m,y,hy,h⟩)⟩

theorem proper_round (simple : Simple N) (p : Proper N A g) (U : Finset V) (ω : Tape V C) :
    Proper N A (updateRound N A g U ω) := by
  constructor
  · intro x c e
    unfold updateRound at e
    split at e
    · exact (bid_valid (keep_some.mp e).1).1
    exact p.listed x c e
  intro x y c hy hx e
  unfold updateRound at hx e
  by_cases a : x ∈ U <;> by_cases b : y ∈ U
  · rw [ite_eq_left a] at hx
    rw [ite_eq_left b] at e
    exact (keep_some.mp hx).2 y hy (keep_some.mp e).1
  · rw [ite_eq_left a] at hx
    rw [ite_eq_right b] at e
    exact (bid_valid (keep_some.mp hx).1).2 y hy e
  · rw [ite_eq_right a] at hx
    rw [ite_eq_left b] at e
    exact (bid_valid (keep_some.mp e).1).2 x (simple.symm hy) hx
  rw [ite_eq_right a] at hx
  rw [ite_eq_right b] at e
  exact p.diff x y c hy hx e

theorem proper_stage (simple : Simple N) (p : Proper N A f) (σ : V → Fin R)
    (ω : Tape V C) (i : ℕ) : Proper N A (stage N A f σ ω i) := by
  induction i with
  | zero => exact p
  | succ i ih => exact proper_round simple ih _ _

end
end PCF
