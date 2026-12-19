module

public import Conjectures.MajorityTournament.ReductionLift
public import Conjectures.MajorityTournament.ReductionTables

/-!
# Low-degree reductions for majority 3-colouring of tournaments

At outdegree at most two, contract a pair. For two vertices of outdegree
three, delete both and replace the arcs among their remaining successors
according to the checked certificate.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open scoped Classical
open Reduction
variable {α : Type*}

/-- Delete a pair of outdegree-three vertices. There is a tournament on
the remaining set W with at most three reversed arcs, all inside the set S
of remaining successors of the pair. Every valid coloring of this same
tournament lifts, assigning distinct colors to x and y and changing at
most one vertex of S to the third color. -/
theorem pair_reduction (V : Finset α) (G : α → α → Prop) (ht : Tournament V G)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) (xy : G x y)
    (dx : deg V G x = 3) (dy : deg V G y = 3) :
    let W := (V.erase y).erase x
    let S := wins W G x ∪ wins W G y
    ∃ H : α → α → Prop, Tournament W H ∧
      let R := (W ×ˢ W).filter fun e => G e.1 e.2 ∧ ¬ H e.1 e.2
      R.card ≤ 3 ∧ R ⊆ S ×ˢ S ∧
      ∀ c : α → Color, Valid W H c →
        ∃ d : α → Color, Valid V G d ∧ d x ≠ d y ∧
          let D := W.filter fun u => d u ≠ c u
          D.card ≤ 1 ∧ D ⊆ S ∧ ∀ u ∈ D, d u ≠ d x ∧ d u ≠ d y := by
  intro W S
  have ne : x ≠ y := fun e => ht.loopless y hy (e ▸ xy)
  have hx' : x ∈ V.erase y := mem_erase.mpr ⟨ne,hx⟩
  have ex : insert x W = V.erase y := insert_erase hx'
  have eq : insert y (insert x W) = V := by rw [ex,insert_erase hy]
  have P : PairSetup W G x y :=
    ⟨by rwa [eq],notMem_erase _ _,by rw [ex]; exact notMem_erase _ _,xy⟩
  obtain ⟨h,hh,⟨L⟩⟩ := P.layout (by rwa [eq]) (by rwa [eq])
  obtain ⟨a,ha,ho,arcs⟩ := L.pack P.rest (Subset.refl _) hh
  obtain ⟨b,board⟩ := pairCertificate h hh a ha ho
  obtain ⟨few,ends⟩ := L.reversals P arcs board.1
  refine ⟨L.replacement b,L.replacement_tournament P.rest b,few,ends,?_⟩
  rw [← eq]
  exact L.lift_any P hh arcs board

theorem reductionThree (V : Finset α) (G : α → α → Prop) (ht : Tournament V G)
    (small : ∀ (W : Finset α) (H : α → α → Prop), W.card < V.card →
      Tournament W H → Colorable W H)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) (xy : G x y)
    (dx : deg V G x = 3) (dy : deg V G y = 3) : Colorable V G := by
  obtain ⟨H,ht',_,_,lift⟩ := pair_reduction V G ht hx hy xy dx dy
  have lt := lt_of_le_of_lt (card_le_card (erase_subset x (V.erase y))) (card_erase_lt_of_mem hy)
  obtain ⟨c,hc⟩ := small _ H lt ht'
  obtain ⟨d,hd,_⟩ := lift c hc
  exact ⟨d,hd⟩

/-- The induction step outside the reduced case. -/
theorem reduction {α : Type*} (V : Finset α) (G : α → α → Prop) (ht : Tournament V G)
    (small : ∀ (W : Finset α) (H : α → α → Prop), W.card < V.card →
      Tournament W H → Colorable W H) (h : ¬Reduced V G) : Colorable V G := by
  by_contra bad
  apply h
  constructor
  · intro x hx
    by_contra hd
    exact bad (reductionLow V G ht small hx (by omega))
  intro x hx y hy dx dy
  by_contra ne
  by_cases xy : G x y
  · exact bad (reductionThree V G ht small hx hy xy dx dy)
  exact bad (reductionThree V G ht small hy hx ((ht.pair _ hy _ hx (Ne.symm ne)).mpr xy) dy dx)

end MajorityTournament
