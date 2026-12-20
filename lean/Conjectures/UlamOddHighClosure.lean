import Conjectures.UlamOddDefs

/-! Rank a closed set by the number of smaller permitted cardinalities. Adjoining one point outside a closure increases this rank. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] {d : ℕ} {X : Finset ℕ}
  {cl : Finset P → Finset P} {S T : Finset P}

structure Rules (d : ℕ) (X : Finset ℕ) (cl : Finset P → Finset P) : Prop where
  small : X.card ≤ d
  gap : d ∉ X
  zero : 0 ∈ X
  extend : ∀ S, S ⊆ cl S
  mono : ∀ ⦃S T⦄, S ⊆ T → cl S ⊆ cl T
  fixed : ∀ S, cl (cl S) = cl S
  closed : ∀ S, cl S = S → S ≠ univ → S.card ∈ X
  min : ∀ S, cl S = univ → d ≤ S.card

def rk (X : Finset ℕ) (S : Finset P) := (X.filter (· < S.card)).card

theorem Rules.rank_lt (h : Rules d X cl) (small : cl S = S) (ne : S.card < T.card) :
    rk X S < rk X T := by
  have good := h.closed S small (fun a => ne.not_ge (card_le_card (a.symm ▸ subset_univ T)))
  apply card_lt_card
  refine ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 ne⟩,?_⟩
  intro sub
  exact (lt_irrefl S.card) (mem_filter.mp (sub (mem_filter.mpr ⟨good,ne⟩))).2

theorem Rules.rank_le (h : Rules d X cl) (S : Finset P) : rk X S ≤ d :=
  (card_filter_le _ _).trans h.small

variable [DecidableEq P]

theorem Rules.generator (h : Rules d X cl) (I : Finset P) :
    ∃ S : Finset P, cl S = univ ∧ S.card + rk X (cl I) ≤ I.card + d := by
  by_cases e : cl I = univ
  · exact ⟨I,e,Nat.add_le_add_left (h.rank_le _) _⟩
  obtain ⟨x,_,hx⟩ := not_subset.mp (show ¬ univ ⊆ cl I from
    fun a => e (Subset.antisymm (subset_univ _) a))
  have cut : cl I ⊂ cl (insert x I) :=
    ⟨h.mono (subset_insert _ _),fun a => hx (a (h.extend _ (mem_insert_self _ _)))⟩
  have lt := h.rank_lt (h.fixed I) (card_lt_card cut)
  have bound := h.rank_le (cl (insert x I))
  obtain ⟨S,full,c⟩ := h.generator (insert x I)
  rw [card_insert_of_notMem (show x ∉ I from fun hI => hx (h.extend I hI))] at c
  exact ⟨S,full,by omega⟩
termination_by d - rk X (cl I)
decreasing_by omega

end
end Ulam.Odd.High
