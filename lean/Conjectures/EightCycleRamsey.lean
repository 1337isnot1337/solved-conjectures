import Conjectures.EightCycleFrequent

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

variable {A : Finset X} {B : Finset Y}

theorem rectangular [Fintype C] [Nonempty C] (hc : Fintype.card C ≤ R)
    (ha : side R n ≤ A.card) (hb : side R n ≤ B.card)
    (P : C → X → Y → Prop) (hp : ∀ x ∈ A, ∀ y ∈ B, ∃ c, P c x y) :
    ∃ c, ∃ S ⊆ A, ∃ T ⊆ B, S.card = n ∧ T.card = n ∧ ∀ x ∈ S, ∀ y ∈ T, P c x y := by
  obtain ⟨H,hs,h₁,h₂⟩ := width hc ha hb
  let f : X → ↥H → C := fun x y =>
    if hx : x ∈ A then (hp _ hx y (hs y.property)).choose else Classical.arbitrary _
  obtain ⟨S,hsa,hn,g,hg⟩ := repeat_value f h₂
  let g' : Y → C := fun y => if hy : y ∈ H then g ⟨y,hy⟩ else Classical.arbitrary _
  obtain ⟨T,hth,hm,c,hc'⟩ := repeat_value g' h₁
  refine ⟨c,S,hsa,T,hth.trans hs,hn,hm,?_⟩
  intro x hx y hy
  have he : f x ⟨y,hth hy⟩ = c := by
    rw [hg x hx]
    simpa only [g',dite_eq_left (hth hy)] using hc' y hy
  rw [← he]
  simp only [f,dite_eq_left (hsa hx)]
  exact (hp _ (hsa hx) _ (hs (hth hy))).choose_spec

theorem obstruction {g : X × X → C} (hg : rectangle_free n g) (c : C)
    {B : Finset X} {H : Finset K} (hH : H.card ≤ R) (hn : 0 < n)
    (ha : side R n ≤ A.card) (hb : side R n ≤ B.card)
    (f f' : K → X → X) (hf : ∀ k ∈ H, Injective (f k)) (hf' : ∀ k ∈ H, Injective (f' k))
    (hc : ∀ x ∈ A, ∀ y ∈ B, ∃ k ∈ H, g (f k x,f' k y) = c) : False := by
  have hs : 0 < side R n := by unfold side; positivity
  obtain ⟨a,he⟩ := card_pos.mp (hs.trans_le ha)
  obtain ⟨b,hb'⟩ := card_pos.mp (hs.trans_le hb)
  obtain ⟨k,hk,_⟩ := hc a he b hb'
  let : Nonempty ↥H := ⟨⟨k,hk⟩⟩
  have hH' : Fintype.card ↥H ≤ R := by rwa [Fintype.card_coe]
  obtain ⟨i,S,hsa,T,htb,h₁,h₂,he⟩ := rectangular hH' ha hb
    (fun i x y => g (f i.val x,f' i.val y) = c)
    (fun x hx y hy => by obtain ⟨j,hj,e⟩ := hc x hx y hy;exact ⟨⟨j,hj⟩,e⟩)
  apply hg (S.image (f i)) (T.image (f' i)) (by rw [card_image_of_injective _ (hf i i.property),h₁])
    (by rw [card_image_of_injective _ (hf' i i.property),h₂]) c
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨x',hx',ex⟩ := mem_image.mp hx
  obtain ⟨y',hy',ey⟩ := mem_image.mp hy
  change f _ x' = x at ex
  change f' _ y' = y at ey
  rw [← ex,← ey]
  exact he _ hx' _ hy'

end
end EightCycle.Shifts
