import Conjectures.PostagePattern

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

omit [DecidableEq T] in
theorem sort_count {l r : X → Fin n} (hn : 2 ≤ n)
    (f : X → X) (hf : Function.Involutive f) (hl : ∀ x, l (f x) = r x)
    (hr : ∀ x, r (f x) = l x)
    (u : X → Fin n → X) (hu : ∀ x y i j, l x = r x → l y = r y →
      u x i = u y j → x = y ∧ i = j) :
    4 * (univ.filter (fun x => l x ≤ r x)).card ≤ 3*Fintype.card X := by
  classical
  let D := univ.filter (fun x => l x = r x)
  let H := univ.filter (fun x => l x < r x)
  let G := univ.filter (fun x => l x ≤ r x)
  have hd : D.card*n ≤ Fintype.card X := by
    let g := fun z : ↥D × Fin n => u z.1.val z.2
    have hi : Function.Injective g := by
      intro a b h
      obtain ⟨ha,hb⟩ := hu _ _ a.2 b.2 (mem_filter.mp a.1.property).2
        (mem_filter.mp b.1.property).2 h
      exact Prod.ext (Subtype.ext ha) hb
    simpa using Fintype.card_le_of_injective g hi
  have hs : H.card + D.card = G.card := by
    have h : H ∪ D = G := by
      ext i
      simp [H,D,G,le_iff_lt_or_eq]
    have he : Disjoint H D := by
      rw [disjoint_left]
      exact fun x hx hd => (mem_filter.mp hx).2.ne (mem_filter.mp hd).2
    rw [← h,card_union_of_disjoint he]
  have hu : G.card + H.card ≤ Fintype.card X := by
    have he : Disjoint G (H.image f) := by
      rw [disjoint_left]
      intro x hx hh
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
      have h' := (mem_filter.mp hx).2
      rw [hl,hr] at h'
      exact (mem_filter.mp hy).2.not_ge h'
    have h := card_le_univ (G ∪ H.image f)
    rwa [card_union_of_disjoint he,card_image_of_injective _ hf.injective] at h
  change 4*G.card ≤ _
  have hh := (Nat.mul_le_mul_left D.card hn).trans hd
  omega

end
end Postage.Joint
