import WildNearTurn
import WildNearReserve

/-!
# The fourth arrival at a hexagon costs a diagonal

For b tight with a, start outside the ab-hexagon and move by b.
Every c tight with a and b that was exceptional at the start now
enters the ab-hexagon. Opposite endpoints of an a-edge among these
arrivals consume one reserved diagonal at each arrival.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {L : Finset C}

def absent (F : Factorization V C) (L : Finset C) (b : C) :=
  L.filter fun c => ¬ tight F {b,c}

def missAt (F : Factorization V C) (a b : C) (L : Finset C) (x : V) :=
  load F a (absent F L b) x

def arrivals (F : Factorization V C) (a b : C) (L : Finset C) (w : V) :=
  L.filter fun c => w ∈ reserve F a c L ∧ F.mate c w ∈ hole F a b

theorem arrival_bound (nv : Fintype.card V = 34)
    (ab : Good F a b) (v : Close F a L) (bl : b ∉ L) (out : x ∉ hole F a b) :
    load F a L x ≤ 6 + missAt F a b L x ∧
    2*(load F a L x - 3) ≤ 2 * missAt F a b L x +
      (arrivals F a b L (F.mate b x)).card := by
  let R := L.filter fun c => x ∈ hole F a c
  let P := R.filter fun c => tight F {b,c}
  let w := F.mate b x
  let Y := P.image (fun c => F.mate c w)
  have size : Y.card = P.card := card_image_of_injective _ (F.colour_mate_inj w)
  have total : load F a L x = Y.card + missAt F a b L x := by
    rw [size,missAt,load,load,absent,filter_filter]
    change R.card = P.card + _
    rw [← card_filter_add_card_filter_not (s := R) (fun c => tight F {b,c})]
    congr 2
    ext c
    simp only [R,mem_filter]
    tauto
  have h (c) (hc : c ∈ P) :
      c ∈ L ∧ w ∉ hole F a c ∧ F.mate c w ∈ hole F a b := by
    obtain ⟨r,t⟩ := mem_filter.mp hc
    obtain ⟨l,u⟩ := mem_filter.mp r
    exact ⟨l,turn nv ab (v c l) ⟨fun eq => bl (eq ▸ l),t⟩ u out⟩
  have sub : Y ⊆ hole F a b := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact (h c hc).2.2
  have more : Y.image (F.mate a) ⊆ hole F a b := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact ab.step.mpr (sub hz)
  have bound : (Y ∩ Y.image (F.mate a)).card ≤ (arrivals F a b L w).card := by
    refine le_trans ?_ (card_image_le (s := arrivals F a b L w) (f := fun c => F.mate c w))
    apply card_le_card
    intro z hz
    obtain ⟨m,n⟩ := mem_inter.mp hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp m
    obtain ⟨y,hy,eq⟩ := mem_image.mp n
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    obtain ⟨cl,no,hit⟩ := h c hc
    have e : otherColour F a c w = d := by rw [otherColour,← eq,F.invol,F.mate_colour]
    refine mem_image.mpr ⟨c,mem_filter.mpr ⟨cl,?_,hit⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,no⟩,e.symm ▸ (h d hd).1⟩
  have cap := card_le_card (union_subset sub more)
  have le := card_le_card sub
  have u := card_union_add_card_inter Y (Y.image (F.mate a))
  rw [card_image_of_injective _ (F.mate_inj a)] at u
  have := ab.six nv
  change _ ∧ _ ≤ _ + (arrivals F a b L w).card
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
