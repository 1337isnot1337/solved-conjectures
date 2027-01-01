import SparseWitness

/-!
# A monochromatic induced subgraph of prescribed minimum degree

A colouring too large for the deletion bound leaves too many conflicts
for the graph of monochromatic edges to be degenerate.
-/

namespace SparseColour
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

private theorem drop_vertex (S : Finset V) (x : V) :
    (arcs G S S).card ≤ (arcs G (S.erase x) (S.erase x)).card +
      2*(neighbours G S x).card := by
  have sub : arcs G S S ⊆
      arcs G (S.erase x) (S.erase x) ∪ arcs G {x} S ∪ arcs G S {x} := by
    rintro ⟨a,b⟩ m
    obtain ⟨u,v,e⟩ := (mem_arcs G).mp m
    by_cases h : a = x
    · exact mem_union_left _ (mem_union_right _
        ((mem_arcs G).mpr ⟨mem_singleton.mpr h,v,e⟩))
    by_cases l : b = x
    · exact mem_union_right _ ((mem_arcs G).mpr ⟨u,mem_singleton.mpr l,e⟩)
    exact mem_union_left _ (mem_union_left _
      ((mem_arcs G).mpr ⟨mem_erase.mpr ⟨h,u⟩,mem_erase.mpr ⟨l,v⟩,e⟩))
  have p := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [arcs_swap G S {x},arcs_sum G {x},sum_singleton] at p
  omega

theorem dense_degree {A : Finset V} {r : ℕ} (h : 2*r*A.card < (arcs G A A).card) :
    ∃ S ⊆ A, S.Nonempty ∧ ∀ x ∈ S, r < (neighbours G S x).card := by
  let choices := A.powerset.filter (fun S => 2*r*S.card < (arcs G S S).card)
  obtain ⟨S,hs,least⟩ := exists_min_image choices card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨p,q⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp p
  have ne : S.Nonempty := by
    by_contra! e
    simp [e,arcs] at q
  refine ⟨S,sub,ne,?_⟩
  intro x hx
  by_contra! bad
  have less := card_erase_lt_of_mem hx
  apply less.not_ge
  apply least
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x S).trans sub),?_⟩
  have e := drop_vertex G S x
  have t : (S.erase x).card + 1 = S.card := card_erase_add_one hx
  nlinarith

variable {k : ℕ}

/-- Only the edges between equal, present colours. -/
def monoGraph (f : V → Option (Fin k)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x ≠ none ∧ f x = f y
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,h.2.2 ▸ h.2.1,h.2.2.symm⟩
  loopless := ⟨fun x e => e.1.ne rfl⟩

variable [Fintype V] {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem forced_core {A : Finset V} {t r : ℕ} (ht : 0 < t) {c : R}
    (lo : c*A.card ≤ price R G k t A) (f : V → Option (Fin k))
    (budget : ((holes f A).card : R) + r*A.card / (t : R) < c*A.card) :
    ∃ i : Fin k, ∃ S ⊆ A, S.Nonempty ∧
      (∀ x ∈ S, f x = some i) ∧ ∀ x ∈ S, r < (neighbours G S x).card := by
  have p : (0 : R) < t := Nat.cast_pos.mpr ht
  have bound := budget.trans_le lo
  unfold price at bound
  field_simp at bound
  have u : (cost G k t A : R) ≤
      2*t*(holes f A).card + ((conflicts G f A).card : R) := by
    exact_mod_cast cost_le G t A f
  have m : 2*(r : R)*A.card < (conflicts G f A).card := by linarith
  have eq : arcs (monoGraph G f) A A = conflicts G f A := by
    ext ⟨x,y⟩
    simp only [mem_arcs,conflicts,mem_filter,monoGraph,and_assoc]
  have h : 2*r*A.card < (arcs (monoGraph G f) A A).card := by
    rw [eq]
    exact_mod_cast m
  obtain ⟨S,s,⟨x,hx⟩,deg⟩ := dense_degree _ h
  obtain ⟨_,hy⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (deg x hx))
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hy).2.2.1
  let T := S.filter (fun y => f y = some i)
  refine ⟨i,T,(filter_subset _ _).trans s,⟨x,mem_filter.mpr ⟨hx,hi⟩⟩,
    fun _ m => (mem_filter.mp m).2,?_⟩
  intro y yt
  obtain ⟨ys,yi⟩ := mem_filter.mp yt
  apply (deg y ys).trans_le
  apply card_le_card
  intro z zm
  obtain ⟨zs,yz,_,e⟩ := mem_filter.mp zm
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨zs,e.symm.trans yi⟩,yz⟩

end
end SparseColour
