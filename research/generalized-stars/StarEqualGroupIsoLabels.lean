import StarEqualGroupIsoModel
import StarEqualGroupIsoPairs

/-!
# Labelling the rim and the outsiders

The two rim pairs in the last two members form a second partition
of the four points of the rim. The two outsider pairs are drawn
from just three points, so they always have a common point.
-/

namespace Stars.Eleven.Examples.GroupIso
open Finset

variable {A : Type*} [DecidableEq A] {P Q X Y Z V L R : Finset A} {M : Finset (Finset A)}

private theorem outsider_pairs (three : Z.card = 3)
    (xz : X ⊆ Z) (twoX : X.card = 2) (yz : Y ⊆ Z) (twoY : Y.card = 2) :
    ∃ (u v w : A) (same : Bool), Z = {u,v,w} ∧ X = {u,v} ∧ Y = if same then {u,v} else {u,w} := by
  obtain ⟨w, hw⟩ := card_eq_one.mp (show (Z \ X).card = 1 by
    rw [card_sdiff_of_subset xz, three, twoX])
  by_cases same : Y = X
  · obtain ⟨u, v, _, h⟩ := card_eq_two.mp twoX
    exact ⟨u, v, w, true, by rw [← union_sdiff_of_subset xz, hw, h, insert_union,
      singleton_union], h, same.trans h⟩
  have le := card_le_card (union_subset xz yz)
  have total := card_union_add_card_inter X Y
  have low : (X ∩ Y).card < 2 := by
    by_contra! bad
    have inc := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right
      (show Y.card ≤ (X ∩ Y).card by omega))
    exact same (eq_of_subset_of_card_le inc (by omega))
  have all := eq_of_subset_of_card_le (union_subset xz yz) (by omega)
  have diff : Y \ X = {w} := by rw [← hw, ← all, union_sdiff_left]
  obtain ⟨u, hu⟩ := card_eq_one.mp (show (X ∩ Y).card = 1 by omega)
  have := card_sdiff_add_card_inter X Y
  obtain ⟨v, hv⟩ := card_eq_one.mp (show (X \ Y).card = 1 by omega)
  have x : X = {u,v} := by
    conv_lhs => rw [← sdiff_union_inter X Y, hu, hv, union_comm, singleton_union]
  refine ⟨u, v, w, false, ?_, x, ?_⟩
  · rw [← union_sdiff_of_subset xz, hw, x, insert_union, singleton_union]
  change Y = {u,w}
  conv_lhs => rw [← sdiff_union_inter Y X, diff, inter_comm, hu, union_comm, singleton_union]

private theorem member_split (m : Matched V L R M) {T : Finset A} (h : T ∈ M) :
    T = (T ∩ rim L R) ∪ (T \ rim L R) ∧
    T \ rim L R ⊆ V \ (L ∪ R) ∧ (T \ rim L R).card = 2 := by
  obtain ⟨size, sub, dis, two⟩ := m.member T h
  refine ⟨by rw [union_comm, sdiff_union_inter], ?_, ?_⟩
  · intro x hx
    obtain ⟨hit, away⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨sub hit, fun hx =>
      away (mem_sdiff.mpr ⟨hx, disjoint_left.mp dis hit⟩)⟩
  have := card_sdiff_add_card_inter T (rim L R)
  omega

/-- Choose which of the two members to name first so the two choices
reduce to crossing the sides and repeating the outsider pair. -/
theorem labels (m : Matched V L R M) (four : (rim L R).card = 4)
    (three : (V \ (L ∪ R)).card = 3) (p : P.card = 2) (q : Q.card = 2)
    (pq : P ∪ Q = rim L R) :
    ∃ (d e f g u v w : A) (cross same : Bool), P = {d,e} ∧ Q = {f,g} ∧
      V \ (L ∪ R) = {u,v,w} ∧ M = attachment d e f g u v w cross same := by
  obtain ⟨T, U, _, nodes⟩ := card_eq_two.mp m.size
  have ht : T ∈ M := by rw [nodes]; exact mem_insert_self ..
  have hu : U ∈ M := by rw [nodes]; exact mem_insert_of_mem (mem_singleton_self _)
  have both : P ∪ Q = (T ∩ rim L R) ∪ (U ∩ rim L R) := by
    rw [pq, ← union_inter_distrib_right]
    symm
    apply inter_eq_right.mpr
    intro x hx
    obtain ⟨F, h⟩ := card_pos.mp (show 0 < linkDegree M {x} by rw [m.degree x hx]; decide)
    obtain ⟨mem, hit⟩ := mem_filter.mp h
    rw [nodes, mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact mem_union_left _ (singleton_subset_iff.mp hit)
    exact mem_union_right _ (singleton_subset_iff.mp hit)
  obtain ⟨d, e, f, g, hp, hq, cases⟩ := pair_partitions p q
    (m.member T ht).2.2.2 (m.member U hu).2.2.2 (by rw [pq, four]) both
  have make (F G : Finset A) (cross : Bool) (members : M = {F,G})
      (first : F ∩ rim L R = if cross then {d,f} else {d,e})
      (last : G ∩ rim L R = if cross then {e,g} else {f,g}) :
      ∃ (u v w : A) (cross same : Bool), P = {d,e} ∧ Q = {f,g} ∧
        V \ (L ∪ R) = {u,v,w} ∧ M = attachment d e f g u v w cross same := by
    obtain ⟨hF, subF, x⟩ := member_split m (T := F) (by rw [members]; exact mem_insert_self ..)
    obtain ⟨hG, subG, y⟩ := member_split m (T := G)
      (by rw [members]; exact mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨u, v, w, same, cover, fr, gr⟩ := outsider_pairs three subF x subG y
    refine ⟨u, v, w, cross, same, hp, hq, cover, ?_⟩
    rw [first, fr] at hF
    rw [last, gr] at hG
    rw [members, hF, hG]
    rfl
  refine ⟨d, e, f, g, ?_⟩
  rcases cases with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact make T U false nodes (a.trans hp) (b.trans hq)
  · exact make U T false (by rw [nodes, pair_comm]) (b.trans hp) (a.trans hq)
  exact make T U true nodes a b

end Stars.Eleven.Examples.GroupIso
