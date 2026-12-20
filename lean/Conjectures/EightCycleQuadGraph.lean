import Conjectures.EightCycleQuadClosed
import Mathlib.Data.Fintype.Sum

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} {T R S : A → B → Prop} {H : SimpleGraph (A ⊕ B)}
  {a x y z : A} {b c d : B} {h k n : ℕ}

def rel (T : A → B → Prop) : A ⊕ B → A ⊕ B → Prop
  | .inl u, .inr v => T u v
  | .inr v, .inl u => T u v
  | _, _ => False

def graph (T : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj := rel T
  symm := ⟨by rintro (a|b) (c|d) e <;> exact e⟩
  loopless := ⟨by rintro (a|b) e <;> exact e⟩

def extract (H : SimpleGraph (A ⊕ B)) : A → B → Prop := fun x b => H.Adj (.inl x) (.inr b)

theorem extract_sub (h : H ≤ graph T) : ∀ ⦃x b⦄, extract H x b → T x b :=
  fun _ _ e => h e

theorem no_left (h : H ≤ graph T) (e : H.Adj (.inl a) (.inl x)) : False := h e

theorem no_right (h : H ≤ graph T) (e : H.Adj (.inr b) (.inr c)) : False := h e

theorem bipartite [Fintype A] [Fintype B] (T : A → B → Prop) : Bipartite (graph T) := by
  let U := (univ : Finset A).image (Sum.inl (β:=B))
  let V := (univ : Finset B).image (Sum.inr (α:=A))
  refine ⟨U,V,?_,?_⟩
  · apply disjoint_left.mpr
    rintro (a|b) hu hv
    · simp [V] at hv
    · simp [U] at hu
  rintro (a|b) (x|y) e
  · exact False.elim e
  · exact .inl ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  · exact .inr ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  · exact False.elim e

end
end EightCycle.Quad
