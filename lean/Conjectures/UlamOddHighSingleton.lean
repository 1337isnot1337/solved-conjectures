import Conjectures.UlamOddHighBasis

/-! All singleton closures have the same size and any two are equal or disjoint. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {d : ℕ} {X : Finset ℕ}
  {cl : Finset P → Finset P} {S T I J : Finset P} {x y : P}

theorem Rules.single (h : Rules d X cl) (hd : 2 ≤ d) (x : P) :
    (cl {x}).card ∈ X ∧ rk X (cl {x}) = 1 := by
  have ne : cl {x} ≠ univ := by
    intro all
    have lim := h.min _ all
    rw [card_singleton] at lim
    omega
  refine ⟨h.closed _ (h.fixed _) ne,?_⟩
  have pos := card_pos.mpr (show (cl {x}).Nonempty from ⟨x,h.extend _ (mem_singleton_self _)⟩)
  have bottom : 0 < rk X (cl {x}) := card_pos.mpr ⟨0,mem_filter.mpr ⟨h.zero,pos⟩⟩
  obtain ⟨T,full,bound⟩ := h.generator {x}
  rw [card_singleton] at bound
  have high := h.min T full
  omega

theorem Rules.same (h : Rules d X cl) (hd : 2 ≤ d) (x y : P) :
    (cl {x}).card = (cl {y}).card := by
  have a := (h.single hd x).2
  have b := (h.single hd y).2
  rcases lt_trichotomy (cl {x}).card (cl {y}).card with lt | eq | gt
  · have no := h.rank_lt (h.fixed _) lt
    omega
  · exact eq
  have no := h.rank_lt (h.fixed _) gt
  omega

theorem Rules.equal (h : Rules d X cl) (hd : 2 ≤ d) (mem : y ∈ cl {x}) : cl {y} = cl {x} := by
  have sub := h.mono (singleton_subset_iff.mpr mem)
  rw [h.fixed] at sub
  exact eq_of_subset_of_card_le sub (h.same hd _ _).le

end
end Ulam.Odd.High
