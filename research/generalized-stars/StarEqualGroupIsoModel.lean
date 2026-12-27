import StarEqualGroupDefs
import StarEqualExampleData

/-!
# Mapping the four group examples

A pair of Boolean choices specifies how the two last members are
attached. Both the attachment and the entire group family commute
with injections of the vertex set.
-/

namespace Stars.Eleven.Examples.GroupIso
open Finset

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

def attachment (d e f g u v w : A) (cross same : Bool) : Finset (Finset A) :=
  {(if cross then {d,f} else {d,e}) ∪ {u,v},
   (if cross then {e,g} else {f,g}) ∪ (if same then {u,v} else {u,w})}

def index (cross same : Bool) : Fin 6 :=
  if cross then (if same then 2 else 3) else (if same then 0 else 1)

theorem first (cross same : Bool) : (index cross same).val < 4 := by
  cases cross <;> cases same <;> decide

theorem model (cross same : Bool) :
    family (index cross same) = groupFamily univ {0,1,2,3,4} {0,1,2,5,6}
      (attachment 3 4 5 6 7 8 9 cross same) := by
  cases cross <;> cases same <;> decide +kernel

theorem map_attachment (p : A ↪ B) (d e f g u v w : A) (cross same : Bool) :
    (attachment d e f g u v w cross same).map (mapEmbedding p).toEmbedding =
      attachment (p d) (p e) (p f) (p g) (p u) (p v) (p w) cross same := by
  unfold attachment
  rw [map_insert, map_singleton]
  change insert (map p _) {map p _} = _
  simp only [map_union, apply_ite (map p), map_insert, map_singleton]

theorem map_group (p : A ↪ B) (V L R : Finset A) (M : Finset (Finset A)) :
    (groupFamily V L R M).map (mapEmbedding p).toEmbedding =
    groupFamily (V.map p) (L.map p) (R.map p) (M.map (mapEmbedding p).toEmbedding) := by
  have single (W Z : Finset A) :
      (W.image (fun x => insert x Z)).map (mapEmbedding p).toEmbedding =
        (W.map p).image (fun x => insert x (Z.map p)) := by
    rw [map_eq_image, map_eq_image p W, image_image, image_image]
    exact image_congr fun x _ => map_insert p x Z
  simp only [groupFamily, rim, map_union, ← powersetCard_map, single, map_sdiff, map_inter]

end Stars.Eleven.Examples.GroupIso
