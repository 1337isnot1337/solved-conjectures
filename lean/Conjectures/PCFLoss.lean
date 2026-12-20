import Conjectures.PCFFineTail
import Conjectures.PCFDiscardTail
import Conjectures.PCFScaleDefs

/-! One event controls lost proposals at every prefix of the test
and of every block meeting it. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {T : Finset V} {Q R r J : ℕ} {ε : ℝ} {f : V → Option C} {σ : V → Fin R} {ω : Tape V C}

def lossPrefix (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (S : Finset V) (n r J : ℕ) (ε : ℝ) (ω : Tape V C) :=
  ∃ i ≤ r, ε*n < ((trouble A J ω (stage N A f σ ω i) (past f σ i S)).card:ℝ)

def lossEvent (N : V → Finset V) (A : V → Finset C) (I : Finset V) (B : V → Finset V)
    (f : V → Option C) (σ : V → Fin R) (T : Finset V) (Q r J : ℕ)
    (ε : ℝ) (ω : Tape V C) :=
  lossPrefix N A f σ T T.card r J ε ω ∨
    ∃ j ∈ Fine.selected I B T, lossPrefix N A f σ (B j) Q r J ε ω

theorem Fine.loss_good (h : ¬ lossEvent N A I B f σ T Q r J ε ω) :
    ((trouble A J ω (stage N A f σ ω r) (past f σ r T)).card:ℝ) ≤ ε*T.card :=
  le_of_not_gt fun e => h (Or.inl ⟨r,le_rfl,e⟩)

theorem Fine.loss_holes (h : ¬ lossEvent N A I B f σ T Q r J ε ω) {i : ℕ} (hi : i ≤ r) :
    ((holes (stage N A f σ ω i) (past f σ i T)).card:ℝ) ≤ ε*T.card := by
  have sub : holes (stage N A f σ ω i) (past f σ i T) ⊆
      trouble A J ω (stage N A f σ ω i) (past f σ i T) := by
    intro x hx
    obtain ⟨hh,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh,Or.inl he⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans
    (le_of_not_gt fun e => h (Or.inl ⟨i,hi,e⟩))

theorem Fine.block_holes (h : ¬ lossEvent N A I B f σ T Q r J ε ω)
    {j : V} (hj : j ∈ I) (meet : (T ∩ B j).Nonempty) {i : ℕ} (hi : i ≤ r) :
    ((holes (stage N A f σ ω i) (past f σ i (B j))).card:ℝ) ≤ ε*Q := by
  have sub : holes (stage N A f σ ω i) (past f σ i (B j)) ⊆
      trouble A J ω (stage N A f σ ω i) (past f σ i (B j)) := by
    intro x hx
    obtain ⟨hh,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh,Or.inl he⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (le_of_not_gt fun e =>
    h (Or.inr ⟨j,mem_filter.mpr ⟨hj,meet⟩,i,hi,e⟩))

end
end PCF
