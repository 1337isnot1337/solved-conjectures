import Conjectures.UlamEmbedDiscard
import Conjectures.UlamEmbedPerRow

namespace Ulam.Embed
open Finset Function Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {R : System V} {l : Finset V → Finset V}
    {N t L z W b : ℝ} {T Y U D : Finset V} {r : ℕ}

def eligible (R : System V) (l : Finset V → Finset V) (U D : Finset V)
    (r : ℕ) (f : V → V) :=
  (candidates R U D r f).filter (clear R l D f)

def Ready (R : System V) (l : Finset V → Finset V) (U T D : Finset V) (N : ℝ)
    (r : ℕ) (f : V → V) : Prop :=
  Set.InjOn f ↑T ∧ N^940 ≤ ((eligible R l U D r f).card:ℝ)

theorem eligible_size (f : V → V)
    (big : 2*N^940 ≤ ((candidates R U D r f).card:ℝ))
    (few : ((univ.filter fun x => ¬ clear R l D f x).card:ℝ) ≤ N^940) :
    N^940 ≤ ((eligible R l U D r f).card:ℝ) := by
  let E := univ.filter fun x => ¬ clear R l D f x
  have sub : candidates R U D r f ⊆ eligible R l U D r f ∪ E := by
    intro x hx
    by_cases h : clear R l D f x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have c : ((candidates R U D r f).card:ℝ) ≤ (eligible R l U D r f).card + (E.card:ℝ) :=
    by exact_mod_cast h
  change (E.card:ℝ) ≤ N^940 at few
  linarith only [big,few,c]

theorem place_one {f : V → V} {B : Finset V}
    (many : N^940 ≤ ((eligible R l U D r f).card:ℝ)) (cost : (B.card:ℝ) < N^940) :
    ∃ v ∉ B, ∃ J ⊆ D, J.card = r ∧ (∀ x ∈ J, ({v,f x} : Finset V) ∈ R) ∧
      (↑J : Set V).PairwiseDisjoint (fun x => l {v,f x}) := by
  obtain ⟨v,hv,free⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (eligible R l U D r f).card from Nat.cast_lt.mp (cost.trans_le many))
  obtain ⟨good,cl⟩ := mem_filter.mp hv
  obtain ⟨J,sub,c⟩ := exists_subset_card_eq (mem_filter.mp good).2
  refine ⟨v,free,J,sub.trans (filter_subset _ _),c,?_,?_⟩
  · intro x hx
    exact (mem_nbr.mp (mem_filter.mp (sub hx)).2).2
  intro x hx y hy h
  exact cl (sub hx) (sub hy) h

end
end Ulam.Embed
