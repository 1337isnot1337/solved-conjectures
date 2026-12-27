import StarEqualGroupIsoLabels
import StarEqualSideIsoTen

/-!
# The four group families up to relabelling

The common triple takes the first three labels. Order the points
of the two sides by the matching and the outsiders by the two
assigned pairs. This determines one of the first four examples.
-/

namespace Stars.Eleven.Examples
open Finset

theorem group_iso {A : Type*} [DecidableEq A] {V L R : Finset A} {H M : Finset (Finset A)}
    (g : Group H V L R) (ten : V.card = 10) (m : Matched V L R M) :
    ∃ (i : Fin 6) (f : Fin 10 ↪ A), i.val < 4 ∧ univ.map f = V ∧
      (family i).map (mapEmbedding f).toEmbedding = groupFamily V L R M := by
  let C := L ∩ R
  let P := L \ C
  let Q := R \ C
  have cl : C ⊆ L := inter_subset_left
  have cr : C ⊆ R := inter_subset_right
  have p : P.card = 2 := by unfold P; rw [card_sdiff_of_subset cl, g.fiveL, g.three]
  have q : Q.card = 2 := by unfold Q; rw [card_sdiff_of_subset cr, g.fiveR, g.three]
  have pq : P ∪ Q = rim L R := (union_sdiff_distrib L R C).symm
  obtain ⟨a, b, c, _, _, _, abc⟩ := card_eq_three.mp g.three
  obtain ⟨d, e, f, h, u, v, w, cross, same, de, fh, uvw, attached⟩ :=
    GroupIso.labels m g.four (by rw [g.outsideSize, ten]) p q pq
  have left : ({a,b,c,d,e} : Finset A) = L := by
    have eq : C ∪ P = L := union_sdiff_of_subset cl
    simpa only [show C = {a,b,c} from abc, de, insert_union, singleton_union] using eq
  have right : ({a,b,c,f,h} : Finset A) = R := by
    have eq : C ∪ Q = R := union_sdiff_of_subset cr
    simpa only [show C = {a,b,c} from abc, fh, insert_union, singleton_union] using eq
  have cover : ({a,b,c,d,e,f,h,u,v,w} : Finset A) = V := by
    have eq : C ∪ (P ∪ Q) ∪ (V \ (L ∪ R)) = V := by
      rw [pq, rim, union_sdiff_of_subset (cl.trans subset_union_left),
        union_sdiff_of_subset (union_subset g.left g.right)]
    simpa only [show C = {a,b,c} from abc, de, fh, uvw, insert_union, singleton_union] using eq
  obtain ⟨l, all, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ :=
    ten_embedding a b c d e f h u v w ten cover
  refine ⟨GroupIso.index cross same, l, GroupIso.first cross same, all, ?_⟩
  rw [GroupIso.model, GroupIso.map_group, all, GroupIso.map_attachment]
  simp only [map_insert, map_singleton, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9,
    left, right, attached]

end Stars.Eleven.Examples
