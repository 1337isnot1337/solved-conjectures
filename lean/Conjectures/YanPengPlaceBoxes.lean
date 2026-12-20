import Conjectures.YanPengPlaceSlots

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

theorem Allowed.colors (h : Allowed r n G W e c x y A)
    (ω : Draw (slots a b) m) (hi : i ∈ slots a b) (hj : j ∈ slots a b)
    (eq : c (place A x y ω i) = c (place A x y ω j)) : i = j := by
  rw [place_slot ω hi,place_slot ω hj] at eq
  exact congrArg Subtype.val (ω.1.injective (h.unique _ _ eq))

theorem Allowed.inj (h : Allowed r n G W e c x y A) (ne : a ≠ b)
    (hx : x ∈ e) (hy : y ∈ e) (xy : x ≠ y)
    (ω : Draw (slots a b) m) : Function.Injective (place A x y ω) := by
  have out {k} (hk : k ∈ slots a b) : place A x y ω k ∉ e := by
    rw [place_slot ω hk]; exact h.avoid _
  intro i j eq
  rcases cases_slot i a b with ki|ki|hi <;> rcases cases_slot j a b with kj|kj|hj
  all_goals try subst i
  all_goals try subst j
  · rfl
  · rw [place_a,place_b ne] at eq; exact (xy eq).elim
  · rw [place_a] at eq; exact (out hj (eq ▸ hx)).elim
  · rw [place_b ne,place_a] at eq; exact (xy eq.symm).elim
  · rfl
  · rw [place_b ne] at eq; exact (out hj (eq ▸ hy)).elim
  · rw [place_a] at eq; exact (out hi (eq.symm ▸ hx)).elim
  · rw [place_b ne] at eq; exact (out hi (eq.symm ▸ hy)).elim
  · exact h.colors ω hi hj (congrArg c eq)

theorem Allowed.cross (h : Allowed r n G W e c x y A) (ne : a ≠ b)
    (ω : Draw (slots a b) m) (hab : a ∈ T → b ∉ T) (ax : a ∈ T → c x = c y) :
    Set.InjOn c ↑(T.image (place A x y ω)) := by
  have out {k} (hk : k ∈ slots a b) : c (place A x y ω k) ≠ c y := by
    rw [place_slot ω hk]; exact h.color _
  intro u hu v hv eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  rcases cases_slot i a b with ki|ki|si <;> rcases cases_slot j a b with kj|kj|sj
  all_goals try subst i
  all_goals try subst j
  · rfl
  · exact (hab hi hj).elim
  · rw [place_a,ax hi] at eq; exact (out sj eq.symm).elim
  · exact (hab hj hi).elim
  · rfl
  · rw [place_b ne] at eq; exact (out sj eq.symm).elim
  · rw [place_a,ax hj] at eq; exact (out si eq).elim
  · rw [place_b ne] at eq; exact (out si eq).elim
  · rw [h.colors ω si sj eq]

theorem Allowed.inside_all (h : Allowed r n G W e c x y A) (ne : a ≠ b)
    (ω : Draw (slots a b) m) (hy : y ∈ W) (ax : a ∈ T → x ∈ W) :
    T.image (place A x y ω) ⊆ W := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  rcases cases_slot i a b with rfl|rfl|si
  · rw [place_a]; exact ax hi
  · rw [place_b ne]; exact hy
  · rw [place_slot ω si]; exact h.inside _

end Place

end
end YanPengSparsePerfection.Turan
