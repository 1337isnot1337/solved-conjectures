import Conjectures.UlamPairLabels

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

open UnavoidablePartite UnavoidableBranching

variable [Fintype V]

/-- Put the third vertex into a separate part and use it as a label.
The codegree cap controls label multiplicities at both endpoints. -/
theorem columns (tr : Triple B) (sm : ∀ e : Finset V, e.card = 2 → codegree B e ≤ s) :
    ∃ R g, Projection B R g s ∧ B.card ≤ 27*∑ e ∈ R, (g e).card := by
  obtain ⟨S,size,part,inside⟩ := extract (by decide : 0 < 3) tr
  let R := S.image headPair
  let T := S.image fun x => x 2
  let g (e : Finset V) := T.filter fun x => insert x e ∈ B
  have dis : Disjoint (supp R) T := by
    apply disjoint_left.mpr
    intro x hx ht
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact disjoint_left.mp (head_pair part y hy).2 hx ht
  refine ⟨R,g,project ?_ ?_ sm,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (head_pair part x hx).1
  · intro e _ v hv
    obtain ⟨h,i⟩ := mem_filter.mp hv
    exact ⟨fun a => disjoint_left.mp dis a h,i⟩
  let P (e : Finset V) := (g e).image fun v => insert v e
  have sub : S.image edge ⊆ R.biUnion P := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have l : x 2 ∈ g (headPair x) :=
      mem_filter.mpr ⟨mem_image_of_mem _ hx,(triple_edge x) ▸ inside x hx⟩
    exact mem_biUnion.mpr ⟨headPair x,mem_image_of_mem _ hx,
      mem_image.mpr ⟨x 2,l,(triple_edge x).symm⟩⟩
  have cost := (card_le_card sub).trans card_biUnion_le
  rw [card_image_of_injOn (edge_inj part)] at cost
  exact size.trans (Nat.mul_le_mul_left 27
    (cost.trans (sum_le_sum (fun _ _ => card_image_le))))

end Pairs

end
end Ulam
