import Conjectures.EightCycleCrossing

namespace EightCycle.Shifts.System
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (S : System C F M D R) {i j h : C} {x y z : M × M} {a b' : M}
variable {S} {g : (M × M) × (M × M) → K} {c : K}
  {A B : Finset (M × M)} {E : Finset ((M × M) × (M × M))}

theorem one_thick (hg : rectangle_free n g) (hn : 0 < n)
    (ha : side (2*R) n ≤ A.card) (hb : side (2*R) n ≤ B.card)
    (hp : ∀ x ∈ A, S.proj i x = a) (hq : ∀ y ∈ B, S.proj i y = b')
    (h : ∀ x ∈ A, ∀ y ∈ B, S.Bridge i g c x y) : a = b' := by
  by_contra hne
  obtain ⟨H,hH,he,_⟩ := S.escape _ (sub_ne_zero.mpr hne)
  let J := (univ : Finset Bool) ×ˢ H
  have hj : J.card ≤ 2*R := by
    unfold J
    rw [card_product,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ hH
  let f := fun (u : Bool × C) (x : M × M) => if u.1 then x-S.jump i u.2 (a-b') else x
  let f' := fun (u : Bool × C) (y : M × M) => if u.1 then y else y+S.jump i u.2 (a-b')
  apply obstruction hg c hj hn ha hb f f'
  · rintro ⟨u,j⟩ _ x y hxy
    cases u <;> simpa [f] using hxy
  · rintro ⟨u,j⟩ _ x y hxy
    cases u <;> simpa [f'] using hxy
  · intro x hx y hy
    obtain ⟨j,hm,hl|hr⟩ := (h _ hx _ hy).list (by rw [hp x hx,hq y hy]) (sub_ne_zero.mpr hne) he
    · exact ⟨(true,j),mem_product.mpr ⟨mem_univ _,hm⟩,hl⟩
    · exact ⟨(false,j),mem_product.mpr ⟨mem_univ _,hm⟩,hr⟩

structure Block (S : System C F M D R) (i : C) (g : (M × M) × (M × M) → K) (c : K)
    (E : Finset ((M × M) × (M × M))) : Prop where
  near : ∀ e ∈ E, e.1-e.2 ∈ S.line i
  cross : ∀ e ∈ E, ∀ e' ∈ E, S.Bridge i g c e.1 e'.2

theorem Block.smaller (h : S.Block i g c E) {T} (hs : T ⊆ E) : S.Block i g c T :=
  ⟨fun _ he => h.near _ (hs he), fun _ he _ he' => h.cross _ (hs he) _ (hs he')⟩

theorem Block.spots [Fintype C] [Fintype F] (h : S.Block i g c E)
    (hc : (Fintype.card C)^2 ≤ Fintype.card F) :
    (E.image fun e => S.proj i e.1).card ≤ D := by
  refine clique (S:=S) hc ?_
  intro x hx y hy
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  rw [across (h.near _ hu)]
  exact (h.cross _ he _ hu).diff

end
end EightCycle.Shifts.System
