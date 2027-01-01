import WildTightLocal

/-! # The possible intersection sizes of three exceptional hexagons -/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c : C} {x : V}

abbrev hole (F : Factorization V C) (a b : C) := leftover F {a,b}

structure Good (F : Factorization V C) (a b : C) : Prop where
  ne : a ≠ b
  full : tight F {a,b}

theorem Good.flip (ab : Good F a b) : Good F b a :=
  ⟨ab.ne.symm,by rw [pair_comm]; exact ab.full⟩

theorem reverse_hole (F : Factorization V C) (a b : C) : hole F a b = hole F b a := by
  unfold hole
  rw [pair_comm]

theorem Good.six (ab : Good F a b) (nv : Fintype.card V = 34) : (hole F a b).card = 6 :=
  leftover_size nv (card_pair ab.ne) ab.full

theorem Good.single (ab : Good F a b) (nv : Fintype.card V = 34) :
    Single (F.mate a) (F.mate b) := Tight.single nv ab.ne ab.full

theorem Good.pair (ab : Good F a b) (nv : Fintype.card V = 34) :
    Pair (F.mate a) (F.mate b) := Tight.pair nv ab.ne ab.full

theorem Good.hit (ab : Good F a b) :
    x ∈ hole F a b ↔ F.mate a (F.mate b x) ≠ F.mate b (F.mate a x) :=
  misses ab.ne

theorem Good.square (ab : Good F a b) :
    x ∉ hole F a b ↔ F.mate a (F.mate b x) = F.mate b (F.mate a x) :=
  (not_congr ab.hit).trans not_not

theorem Good.step (ab : Good F a b) :
    F.mate a x ∈ hole F a b ↔ x ∈ hole F a b := by
  have h := leftover_stable (F := F) (card_pair ab.ne) a (by simp)
  exact ⟨fun u => by simpa [F.invol] using h _ u,h x⟩

theorem Good.step' (ab : Good F a b) :
    F.mate b x ∈ hole F a b ↔ x ∈ hole F a b := by
  rw [reverse_hole F a b]
  exact ab.flip.step

/-- At an ac-exception outside the ab-hexagon, moving by a toggles
membership of the bc-hexagon. -/
theorem toggle (nv : Fintype.card V = 34) (ab : Good F a b) (ac : Good F a c)
    (bc : Good F b c) (y : x ∈ hole F a c) (no : x ∉ hole F a b) :
    F.mate a x ∈ hole F b c ↔ x ∉ hole F b c := by
  constructor
  · intro h k
    exact (bc.hit.mp h) (opposite (ab.flip.pair nv) (bc.single nv) (ac.pair nv)
      (ab.square.mp no).symm (bc.hit.mp k))
  · intro k
    exact bc.hit.mpr (adjacent (ab.pair nv) (ac.single nv) (bc.pair nv)
      (ab.square.mp no) (ac.hit.mp y) (bc.square.mp k))

def pivot (F : Factorization V C) (a b c : C) :=
  (hole F a c ∩ hole F b c) \ hole F a b

private theorem twice (nv : Fintype.card V = 34) (ab : Good F a b) (ac : Good F a c)
    (bc : Good F b c) :
    (hole F a c \ hole F a b).card = 2 * (pivot F a b c).card := by
  let P := pivot F a b c
  let U := hole F a c \ hole F a b
  have sub : P ⊆ U := sdiff_subset_sdiff inter_subset_left Subset.rfl
  have eq : P.image (F.mate a) = U \ P := by
    ext x
    have iff : x ∈ P.image (F.mate a) ↔ F.mate a x ∈ P := by
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        rwa [F.invol]
      · exact fun h => mem_image.mpr ⟨_,h,F.invol _ _⟩
    rw [iff]
    simp only [P,pivot,U,mem_sdiff,mem_inter,ac.step,ab.step]
    have h := @toggle _ _ _ _ _ _ F a b c x nv ab ac bc
    grind
  have card := card_sdiff_add_card_eq_card sub
  rw [← eq,card_image_of_injective _ (F.mate_inj a)] at card
  exact card.symm.trans (two_mul _).symm

set_option maxHeartbeats 500000 in
theorem intersections (nv : Fintype.card V = 34) (ab : Good F a b)
    (ac : Good F a c) (bc : Good F b c) :
    let k := (pivot F a b c).card
    k ≤ 2 ∧ (hole F a b ∩ hole F a c).card + 2*k = 6 ∧
    (hole F a b ∩ hole F b c).card + 2*k = 6 ∧
    (hole F a c ∩ hole F b c).card + 2*k = 6 ∧
    (hole F a b ∩ hole F a c ∩ hole F b c).card + 3*k = 6 := by
  let X := hole F a b
  let Y := hole F a c
  let Z := hole F b c
  have r1 : (Y \ X).card = 2*((Y ∩ Z) \ X).card := twice nv ab ac bc
  have r2 : (X \ Y).card = 2*((X ∩ Z) \ Y).card := by
    simpa only [pivot,reverse_hole F c b] using twice nv ac ab bc.flip
  have r3 : (Y \ Z).card = 2*((X ∩ Y) \ Z).card := by
    have h := twice nv bc.flip ac.flip ab.flip
    unfold pivot at h
    rw [reverse_hole F c b,reverse_hole F b a,reverse_hole F c a,
      inter_comm (hole F a c) (hole F a b)] at h
    exact h
  have v1 := card_sdiff_add_card_inter Y X
  have v2 := card_sdiff_add_card_inter X Y
  have v3 := card_sdiff_add_card_inter Y Z
  have w1 := card_sdiff_add_card_inter (Y ∩ Z) X
  have w2 := card_sdiff_add_card_inter (X ∩ Z) Y
  have w3 := card_sdiff_add_card_inter (X ∩ Y) Z
  rw [inter_comm Y X] at v1
  rw [inter_comm (Y ∩ Z) X,← inter_assoc] at w1
  rw [inter_assoc,inter_comm Z Y,← inter_assoc] at w2
  have sx : X.card = 6 := ab.six nv
  have sy : Y.card = 6 := ac.six nv
  change ((Y ∩ Z) \ X).card ≤ 2 ∧ _
  dsimp only [pivot]
  change _ ∧ (X ∩ Y).card + 2 * ((Y ∩ Z) \ X).card = 6 ∧
    (X ∩ Z).card + 2 * ((Y ∩ Z) \ X).card = 6 ∧
    (Y ∩ Z).card + 2 * ((Y ∩ Z) \ X).card = 6 ∧
    (X ∩ Y ∩ Z).card + 3 * ((Y ∩ Z) \ X).card = 6
  omega

end WildFour.Factorization.Rooted.Design.Tight
