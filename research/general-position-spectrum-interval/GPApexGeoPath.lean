import GPApexGeoExample

/-!
# The nine-vertex example lies beyond the Hamilton path theorem

Deleting 1, 3 and 5 leaves five components. In a spanning order each
component's last vertex would be followed by a deleted vertex, apart
from the single last vertex in the order.
-/

namespace GPInterval.Rank.Pair.Top.CycleLeaf
open Finset

private abbrev cut : Finset (Fin 9) := {1,3,5}
private abbrev singles : Finset (Fin 9) := {0,2,4,6}

/-- The four singletons and the last of 7 and 8 require five distinct
successor positions, with only four available. -/
theorem nontraceable : ¬ HasPath graph univ := by
  rintro ⟨r,ord⟩
  obtain ⟨p,hp,last⟩ := exists_max_image clique r (by decide)
  have endpt (x) (hx : x ∈ insert p singles) (y) (xy : graph x y)
      (next : r x + 1 = r y) : y ∈ cut := by
    rcases mem_insert.mp hx with rfl | xs
    · have adj : ∀ i ∈ clique, ∀ j, graph i j → j ∈ cut ∨ j ∈ clique := by decide
      exact (adj _ hp y xy).resolve_right fun hy => (last y hy).not_gt (by omega)
    have adj : ∀ i ∈ singles, ∀ j, graph i j → j ∈ cut := by decide
    exact adj _ xs _ xy
  have bound : (insert p singles).card ≤ (insert 9 (cut.image r)).card := by
    apply card_le_card_of_injOn (fun i => r i + 1)
    · intro i hi
      have lt := ord.lt i (mem_univ _)
      rw [card_fin] at lt
      rcases (show r i + 1 ≤ 9 by omega).eq_or_lt with eq | lt
      · exact mem_insert.mpr (.inl eq)
      obtain ⟨j,hj,pos⟩ := ord.onto (r i + 1) (by rwa [card_fin])
      exact mem_insert_of_mem (mem_image.mpr
        ⟨j,endpt i hi j (ord.next i (mem_univ _) j hj pos.symm) pos.symm,pos⟩)
    intro i _ j _ eq
    exact ord.inj i (mem_univ _) j (mem_univ _) (Nat.add_right_cancel eq)
  have out : ∀ x ∈ clique, x ∉ singles := by decide
  rw [card_insert_of_notMem (out p hp), show singles.card = 4 by decide] at bound
  have count := bound.trans (card_insert_le 9 (cut.image r))
  have small : (cut.image r).card ≤ 3 := card_image_le.trans_eq (by decide : cut.card = 3)
  omega

/-- The order 2,1,6,5,4,3,7,8 spans the graph after deleting the leaf. -/
theorem connected_path : HasPath graph (univ \ {0}) := by
  let r : Fin 9 → ℕ
    | 0 => 8
    | 1 => 1
    | 2 => 0
    | 3 => 5
    | 4 => 4
    | 5 => 3
    | 6 => 2
    | 7 => 6
    | _ => 7
  have onto : ∀ i : Fin 8, ∃ x ∈ (univ : Finset (Fin 9)) \ {0}, r x = i.val := by decide
  refine ⟨r,by decide,?_,by decide,by decide⟩
  intro j hj
  exact onto ⟨j,hj.trans_eq (by decide)⟩

private abbrev D (u v : Fin 9) : Prop := graph u v ∧ (u ∈ cut ∨ u = 7 ∧ v = 8)

/-- Orient away from 1, 3 and 5, then orient 7 towards 8.
The resulting orientation is transitive on all nine vertices. -/
theorem full_capacity : cap graph univ = 9 := by
  let : DecidableRel graph := fun _ _ => by unfold graph; infer_instance
  let : DecidableRel D := fun _ _ => by unfold D; infer_instance
  have o : Orients graph D := by unfold Orients; decide
  have tr : TransitiveOn D univ := by unfold TransitiveOn; decide
  have low := trans_bound o (Subset.refl univ) tr
  obtain ⟨S,_,sub,_,_,eq⟩ := cap_attained _ _ o univ
  have high := card_le_card sub
  rw [card_fin] at low high
  omega

end GPInterval.Rank.Pair.Top.CycleLeaf
