import Conjectures.PostageBalance

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

abbrev Cols (h : ℕ) (T : Type) := Fin h → T → ℤ

def minor (W : Cols h T) (u : Fin h ↪ T) : Fin h → Fin h → ℤ :=
  fun i j => W i (u j)

def Equal (s : Finset (Finset T)) (W : Cols h T) :=
  ∃ c : Fin h → ℤ, ∀ i, ∀ a ∈ s, ∑ v ∈ a, W i v = c i

def form (pick : Finset T → T) (f : Fin h × Option T → ℤ) (s : Finset (Finset T)) :
    Cols h T := fun i => adjust s pick (f (i,none)) (fun v => f (i,some v))

omit [Fintype T] in
theorem adjust_keep (s : Finset (Finset T)) (pick : Finset T → T)
    (c : ℤ) (f : T → ℤ) (he : ∀ a ∈ s, ∑ v ∈ a, f v = c) :
    adjust s pick c f = f := by
  funext v
  have h (a : Finset T) (ha : a ∈ s) :
      (if pick a = v then c - ∑ w ∈ a, f w else 0) = 0 := by simp [he a ha]
  rw [adjust,sum_eq_zero h,add_zero]

omit [Fintype T] in
theorem form_poly (pick : Finset T → T) (s : Finset (Finset T)) (i : Fin h) (v : T) :
    Poly (fun f => form pick f s i v) := by
  unfold form adjust
  apply (Poly.var (i,some v)).add
  apply Poly.sum
  intro a
  dsimp only
  by_cases h : pick a = v
  · simp only [h,ite_true]
    exact (Poly.var (i,none)).sub (Poly.sum a (fun w f => f (i,some w))
      (fun w => Poly.var _))
  simp only [h,ite_false]
  exact Poly.const _

omit [Fintype T] in
theorem form_test (hp : Pattern h s) (hm : 3 ≤ s.card) (pick : Finset T → T)
    (u : Fin h ↪ T) :
    ∃ f, Function.Injective (ran (minor (form pick f s) u)) := by
  let L := univ.image u
  have hl : L.card = h := by
    dsimp only [L]
    rw [card_image_of_injective _ u.injective,card_univ,Fintype.card_fin]
  choose c g he hh using fun i => extend_const hp hm hl (fun v => if u i = v then 1 else 0)
  let f : Fin h × Option T → ℤ := fun x => x.2.elim (c x.1) (g x.1)
  have eq (i : Fin h) : form pick f s i = g i := adjust_keep s pick _ _ (he i)
  have hv (x : Fin h → ℝ) : ran (minor (form pick f s) u) x = x := by
    funext i
    have h (j : Fin h) : g i (u j) = if u i = u j then 1 else 0 :=
      hh i (u j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    simp [ran,minor,eq,h,u.injective.eq_iff]
  exact ⟨f,fun x y h => by rw [hv,hv] at h;exact h⟩

theorem columns (hp : Pattern h s) (hm : 3 ≤ s.card) :
    ∃ W : Cols h T, Equal s W ∧ ∀ a, Regular (minor W a) := by
  obtain ⟨pick,hp',_⟩ := selection hp ∅
  obtain ⟨f,hf⟩ := specialize
    (F:=fun (u : Fin h ↪ T) f => minor (form pick f s) u) rfl
    (fun u i j => form_poly pick s i (u j)) (form_test hp hm pick)
  exact ⟨form pick f s,⟨fun i => f (i,none),fun i a ha => adjust_eq hp hp' _ _ ha⟩,hf⟩

end
end Postage.Joint
