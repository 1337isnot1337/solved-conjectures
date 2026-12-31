import WildRepairDistance

/-!
# Counting moves by reversible records

A source x sends one message for each element of out x. At a given
destination y an incoming label determines both the source and message.
-/

noncomputable section
namespace WildExchange.Double.Density
open Finset

variable {X Y I J : Type*}

def band (S : Finset X) (T : X → Finset Y) : Finset (X × Y) := by
  classical
  exact S.biUnion fun x => (T x).image (fun y => (x,y))

theorem member {S : Finset X} {T : X → Finset Y} {x : X} {y : Y} :
    (x,y) ∈ band S T ↔ x ∈ S ∧ y ∈ T x := by
  classical
  simp [band]

theorem size (S : Finset X) (T : X → Finset Y) :
    (band S T).card = ∑ x ∈ S, (T x).card := by
  classical
  have dis : (S : Set X).PairwiseDisjoint fun x => (T x).image (fun y => (x,y)) := by
    intro x _ z _ n
    refine disjoint_left.mpr ?_
    intro a h k
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    obtain ⟨c,_,e⟩ := mem_image.mp k
    exact n (congrArg Prod.fst e).symm
  rw [band,card_biUnion dis]
  exact sum_congr rfl fun _ _ => card_image_of_injective _ fun _ _ h => congrArg Prod.snd h

theorem flow (S : Finset X) (T : Finset Y) (out : X → Finset I) (room : Y → Finset J)
    (read : Y → J → X × I)
    (send : ∀ x ∈ S, ∀ i ∈ out x, ∃ y ∈ T, ∃ j ∈ room y, read y j = (x,i)) :
    (∑ x ∈ S, (out x).card) ≤ ∑ y ∈ T, (room y).card := by
  classical
  have sub : band S out ⊆ (band T room).image fun a => read a.1 a.2 := by
    rintro ⟨x,i⟩ h
    obtain ⟨hx,hi⟩ := member.mp h
    obtain ⟨y,hy,j,hj,e⟩ := send x hx i hi
    exact mem_image.mpr ⟨(y,j),member.mpr ⟨hy,hj⟩,e⟩
  rw [← size,← size]
  exact (card_le_card sub).trans card_image_le

theorem band_sum (S : Finset X) (T : X → Finset Y) (f : X → ℕ) :
    ∑ t ∈ band S T, f t.1 = ∑ x ∈ S, (T x).card * f x := by
  classical
  have valid : ∀ t ∈ band S T, Prod.fst t ∈ S := by
    rintro ⟨x,y⟩ h
    exact (member.mp h).1
  rw [← sum_fiberwise_of_maps_to valid]
  refine sum_congr rfl ?_
  intro x hx
  have eq : (band S T).filter (fun t => t.1 = x) = (T x).image fun y => (x,y) := by
    ext ⟨z,y⟩
    simp only [mem_filter,member,mem_image,Prod.mk.injEq]
    aesop
  rw [eq,sum_image (by exact fun _ _ _ _ h => congrArg Prod.snd h)]
  simp

end WildExchange.Double.Density
