import Conjectures.UlamOddCount

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

abbrev Rule (r : ℕ) := Finset (Fin r) → Option (Fin r)

def rules (r : ℕ) := Fintype.card (Finset (Fin r) → Option (Fin r))

theorem rules_pos (r : ℕ) : 0 < rules r :=
  Fintype.card_pos

namespace Rule
variable {f : Rule r} {S T : Finset (Fin r)}

def Closed (f : Rule r) (S : Finset (Fin r)) : Prop :=
  ∀ T ⊆ S, ∀ x, f T = some x → x ∈ S

def cl (f : Rule r) (S : Finset (Fin r)) :=
  univ.filter fun x => ∀ T : Finset (Fin r), S ⊆ T → Closed f T → x ∈ T

theorem extend (f : Rule r) (S) : S ⊆ cl f S :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,fun _ h _ => h hx⟩

theorem least (h : S ⊆ T) (c : Closed f T) : cl f S ⊆ T :=
  fun _ hx => (mem_filter.mp hx).2 T h c

theorem mono (f : Rule r) ⦃S T⦄ (h : S ⊆ T) : cl f S ⊆ cl f T :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,fun _ u c => (mem_filter.mp hx).2 _ (h.trans u) c⟩

theorem closed (f : Rule r) (S) : Closed f (cl f S) := by
  intro T sub x hx
  exact mem_filter.mpr ⟨mem_univ _,fun _ u c => c T (sub.trans (least u c)) x hx⟩

theorem fixed (f : Rule r) (S) : cl f (cl f S) = cl f S :=
  Subset.antisymm (least (Subset.refl _) (closed _ _)) (extend _ _)

theorem step (gen : cl f S = univ) (ne : S ≠ univ) :
    ∃ T ⊆ S, ∃ x ∉ S, f T = some x := by
  by_contra! h
  have c : Closed f S := fun T t x hx => by_contra fun miss => h T t x miss hx
  exact ne (Subset.antisymm (subset_univ _) (gen ▸ least (Subset.refl _) c))

end Rule

end
end Ulam.Odd
