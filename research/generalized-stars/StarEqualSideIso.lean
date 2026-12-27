import StarEqualGroupIsoPairs
import StarEqualSideIsoTen
import StarEqualPaired

/-!
# The two models with marked centres

Label the marked pairs first within the centres. In the middle,
the repeated pairs receive labels 67 and 89. The exceptional pair
for the first centre is then either 89 or, after ordering each
repeated pair, 68.
-/

namespace Stars.Eleven.Examples
open Finset

variable {A : Type*} [DecidableEq A]

private theorem map_image_eq {X Y Z : Type*} [DecidableEq Y]
    (f : X ↪ Z) (g : Y ↪ A) (s : Finset X) (l : X → Y) (r : Z → A)
    (eq : ∀ x, g (l x) = r (f x)) : (s.image l).map g = (s.map f).image r := by
  classical
  rw [map_eq_image, map_eq_image, image_image, image_image]
  exact image_congr (fun x _ => eq x)

private theorem map_side (f : Fin 10 ↪ A) (C W M P Q : Finset (Fin 10)) :
    (sideFamily C W M P Q).map (mapEmbedding f).toEmbedding =
      sideFamily (C.map f) (W.map f) (M.map f) (P.map f) (Q.map f) := by
  unfold sideFamily
  rw [map_union, map_union, map_singleton, powersetCard_map]
  have first := map_image_eq f (mapEmbedding f).toEmbedding W
    (fun w => insert w C) (fun w => insert w (C.map f)) (fun w => map_insert f w C)
  have second := map_image_eq (mapEmbedding f).toEmbedding (mapEmbedding f).toEmbedding
    (powersetCard 2 C) (· ∪ P) (· ∪ P.map f) (fun T => map_union (f := f) T P)
  rw [first, second]
  exact congrArg (fun S => _ ∪ ({S} : Finset (Finset A))) (map_union (f := f) M Q)

private theorem swapped :
    family 4 =
      sideFamily {0,1,2} {6,7,8,9} {0,1} {6,7} {8,9} ∪
      sideFamily {3,4,5} {6,7,8,9} {3,4} {8,9} {6,7} := by decide +kernel

private theorem mixed :
    family 5 =
      sideFamily {0,1,2} {6,7,8,9} {0,1} {6,7} {6,8} ∪
      sideFamily {3,4,5} {6,7,8,9} {3,4} {8,9} {7,9} := by decide +kernel

private theorem centre_labels {C M : Finset A} (three : C.card = 3)
    (sub : M ⊆ C) (two : M.card = 2) : ∃ a b c, C = {a,b,c} ∧ M = {a,b} := by
  obtain ⟨a, b, _, pair⟩ := card_eq_two.mp two
  obtain ⟨c, rest⟩ := card_eq_one.mp (show (C \ M).card = 1 by
    rw [card_sdiff_of_subset sub, three, two])
  refine ⟨a,b,c,?_,pair⟩
  have all := union_sdiff_of_subset sub
  rw [rest, pair, insert_union, singleton_union] at all
  exact all.symm

/-- A pair of marked centres with the two middle partitions is exactly
a relabelling of one of the last two displayed examples. -/
theorem paired_iso {V L R W M N P Q P' Q' : Finset A}
    (p : Paired V L R W M N P Q P' Q') :
    ∃ (i : Fin 6) (f : Fin 10 ↪ A), 4 ≤ i.val ∧ univ.map f = V ∧
      (family i).map (mapEmbedding f).toEmbedding =
        sideFamily L W M P Q ∪ sideFamily R W N P' Q' := by
  obtain ⟨a,b,c,l,m⟩ := centre_labels p.left.three p.left.mc p.left.two
  obtain ⟨d,e,f,r,n⟩ := centre_labels p.right.three p.right.mc p.right.two
  obtain ⟨g,h,i,j,main,other,patterns⟩ := pair_partitions p.left.pp p.right.pp
    p.left.qq p.right.qq ((congrArg card p.repeated).trans p.four)
    (p.repeated.trans p.exceptional.symm)
  have middle : W = {g,h,i,j} := by
    rw [← p.repeated, main, other, insert_union, singleton_union]
  have size : V.card = 10 := by
    rw [← p.cover, card_union_of_disjoint (disjoint_union_left.mpr ⟨p.left.apart, p.right.apart⟩),
      card_union_of_disjoint p.apart, p.left.three, p.right.three, p.four]
  have cover := p.cover
  simp only [l, r, middle, insert_union, singleton_union] at cover
  obtain ⟨u, all, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ :=
    ten_embedding a b c d e f g h i j size cover
  rcases patterns with ⟨eq, _⟩ | ⟨q, q'⟩ | ⟨q, q'⟩
  · exact (p.left.ne eq.symm).elim
  · refine ⟨4, u, by decide, all, ?_⟩
    rw [swapped, map_union, map_side, map_side]
    simp only [map_insert, map_singleton, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9,
      l, r, middle, m, n, main, other, q, q']
  refine ⟨5, u, by decide, all, ?_⟩
  rw [mixed, map_union, map_side, map_side]
  simp only [map_insert, map_singleton, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9,
    l, r, middle, m, n, main, other, q, q']

end Stars.Eleven.Examples
