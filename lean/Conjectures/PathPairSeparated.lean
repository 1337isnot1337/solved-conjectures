import Conjectures.PathPairBall
import Mathlib.Combinatorics.Hall.Basic

/-! Split the terminals into equal sides and match each terminal to one
outside its radius-d ball. Hall's condition follows by bounding both rows
and columns of the forbidden relation. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} {d : ℕ}

theorem separated {x y : I → V} (ix : Function.Injective x) (iy : Function.Injective y)
    (hd : 2 ≤ d) (cap : G.maxDegree ≤ d) (large : 4*d^d ≤ Fintype.card I) :
    ∃ f : I → I, Function.Injective f ∧ ∀ i, y (f i) ∉ ball G d (x i) := by
  let t := fun i => univ.filter fun j => y j ∉ ball G d (x i)
  have row (i : I) : 2*d^d ≤ (t i).card := by
    let b := univ.filter fun j => y j ∈ ball G d (x i)
    have c : b.card ≤ (ball G d (x i)).card :=
      card_le_card_of_injOn y (fun j hj => (mem_filter.mp hj).2) iy.injOn
    have count : b.card + (t i).card = Fintype.card I :=
      (card_filter_add_card_filter_not (fun j => y j ∈ ball G d (x i))).trans card_univ
    have := ball_bound hd cap d (x i)
    omega
  have hall (s : Finset I) : s.card ≤ (s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with empty|⟨i,hi⟩
    · simp [empty]
    by_cases few : s.card ≤ 2*d^d
    · exact few.trans ((row i).trans (card_le_card (subset_biUnion_of_mem t hi)))
    have all : univ ⊆ s.biUnion t := by
      intro j _
      by_contra miss
      have near : s.card ≤ (ball G d (y j)).card := by
        refine card_le_card_of_injOn x ?_ ix.injOn
        intro k hk
        apply ball_swap
        by_contra far
        exact miss (mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,far⟩⟩)
      have := ball_bound hd cap d (y j)
      omega
    exact card_le_card ((subset_univ _).trans all)
  obtain ⟨f,inj,pick⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨f,inj,fun i => (mem_filter.mp (pick i)).2⟩

end
end PathPair
