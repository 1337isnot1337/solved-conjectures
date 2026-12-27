import StarSevenOverlap
import StarSevenTight

/-!
# Four four-cliques through one point isolate five points

The union of any two has size at least five. A fourth forces the
union of any three to have size at most five. Each point of this
five-set then lies in at least three of the four cliques.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {H E : Finset (Finset A)}
    {F G K T V : Finset A} {x : A}

private theorem seven_inside (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (u : x ∈ F) (v : x ∈ G) (w : x ∈ K) (z : x ∈ T)
    (f : F ∈ cliques H 2 4) (g : G ∈ cliques H 2 4) (k : K ∈ cliques H 2 4)
    (t : T ∈ cliques H 2 4) (fg : F ≠ G) (fk : F ≠ K) (gk : G ≠ K)
    (ft : F ≠ T) (gt : G ≠ T) (kt : K ≠ T) :
    (F ∪ G).card = 5 ∧ K ⊆ F ∪ G := by
  have core := seven_core degree u v w f g k fg fk gk
  have bound := seven_tight degree u v w z f g k t fg fk gk ft gt kt core
  have a := cliques_uniform _ _ _ _ f
  have b := cliques_uniform _ _ _ _ g
  have := pair_small a b fg
  have count := card_union_add_card_inter F G
  have inc : F ∪ G ⊆ F ∪ G ∪ K := subset_union_left
  have le := card_le_card inc
  exact ⟨by omega, union_eq_left.mp (eq_of_subset_of_card_le inc (by omega)).symm⟩

/-- A point in at least four four-cliques isolates a five-set. -/
theorem seven_block (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V)
    (heavy : 4 ≤ linkDegree E {x}) :
    ∃ X ⊆ V, X.card = 5 ∧ ∀ T ∈ cliques H 2 4, ¬ Disjoint T X → T ⊆ X := by
  obtain ⟨S, inc, size⟩ := exists_subset_card_eq heavy
  have data (Y) (hy : Y ∈ S) : Y ∈ cliques H 2 4 ∧ x ∈ Y ∧ Y ⊆ V := by
    obtain ⟨h, xy⟩ := mem_filter.mp (inc hy)
    exact ⟨sub h, singleton_subset_iff.mp xy, onV Y h⟩
  obtain ⟨F, G, K, T, fg, fk, ft, gk, gt, kt, eq⟩ := card_eq_four.mp size
  obtain ⟨f, u, fv⟩ := data F (by rw [eq]; simp)
  obtain ⟨g, v, gv⟩ := data G (by rw [eq]; simp)
  obtain ⟨k, w, _⟩ := data K (by rw [eq]; simp)
  obtain ⟨t, z, _⟩ := data T (by rw [eq]; simp)
  let X := F ∪ G
  obtain ⟨five, kk⟩ := seven_inside degree u v w z f g k t fg fk gk ft gt kt
  have tt := (seven_inside degree u v z w f g t k fg ft gt fk gk kt.symm).2
  have inside (Y) (hy : Y ∈ S) : Y ⊆ X := by
    rw [eq] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
    · exact kk
    exact tt
  refine ⟨X, union_subset fv gv, five, ?_⟩
  intro W hw meet
  obtain ⟨y, yw, yx⟩ := not_disjoint_iff.mp meet
  have small : S.filter (fun Y => y ∉ Y) ⊆ {X.erase y} := by
    intro Y hy
    obtain ⟨h, ny⟩ := mem_filter.mp hy
    have inc : Y ⊆ X.erase y :=
      fun a ha => mem_erase.mpr ⟨fun e => ny (e ▸ ha), inside _ h ha⟩
    apply mem_singleton.mpr
    exact eq_of_subset_of_card_le inc (by
      rw [card_erase_of_mem yx, cliques_uniform _ _ _ _ (data _ h).1]
      unfold X
      rw [five])
  have count := card_le_card small
  rw [card_singleton] at count
  have parts := card_filter_add_card_filter_not (s := S) (fun Y => y ∈ Y)
  obtain ⟨R, rs, sr⟩ := exists_subset_card_eq
    (show 3 ≤ (S.filter (fun Y => y ∈ Y)).card by omega)
  obtain ⟨P, Q, B, pq, pb, qb, rfl⟩ := card_eq_three.mp sr
  have good (Y) (hy : Y ∈ ({P,Q,B} : Finset (Finset A))) :
      Y ∈ cliques H 2 4 ∧ y ∈ Y ∧ Y ⊆ X := by
    obtain ⟨h, yy⟩ := mem_filter.mp (rs hy)
    exact ⟨(data _ h).1, yy, inside Y h⟩
  obtain ⟨p, yp, px⟩ := good P (by simp)
  obtain ⟨q, yq, qx⟩ := good Q (by simp)
  obtain ⟨b, yb, bx⟩ := good B (by simp)
  by_contra out
  have pw : P ≠ W := fun e => out (e ▸ px)
  have qw : Q ≠ W := fun e => out (e ▸ qx)
  have wb : W ≠ B := fun e => out (e ▸ bx)
  exact out ((seven_inside degree yp yq yw yb p q hw b pq pw qw pb qb wb).2.trans
    (union_subset px qx))

end Stars
