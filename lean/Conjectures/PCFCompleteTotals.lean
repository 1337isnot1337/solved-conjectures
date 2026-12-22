import Conjectures.PCFCompleteExtension

/-! Full list colorings, auxiliary lists and neighborhood families. -/

namespace PCF

open Finset

variable {V C : Type}

def Coloring (N : V → Finset V) (A : V → Finset C) (c : V → C) : Prop :=
  (∀ x, c x ∈ A x) ∧ ∀ x y, y ∈ N x → c x ≠ c y

variable {N : V → Finset V} {A : V → Finset C} {f : V → Option C}

theorem Proper.total (p : Proper N A f) (full : ∀ x, f x ≠ none) :
    ∃ c : V → C, Coloring N A c ∧ f = fun x => some (c x) := by
  have e (x : V) : ∃ a, f x = some a := by
    cases h : f x with
    | some a => exact ⟨a,rfl⟩
    | none => exact (full x h).elim
  choose c hc using e
  refine ⟨c, ⟨fun x => p.listed _ _ (hc x),?_⟩,funext hc⟩
  intro x y adj eq
  exact p.diff _ _ _ adj (hc x) ((hc y).trans (congrArg some eq.symm))

theorem Proper.enlarge {A' : V → Finset C} (p : Proper N A' f) (le : ∀ x, A' x ⊆ A x) :
    Proper N A f := ⟨fun x c h => le x (p.listed x c h),p.diff⟩

theorem reduce_lists (Q : ℕ) (size : ∀ x, Q ≤ (A x).card) :
    ∃ A' : V → Finset C, (∀ x, A' x ⊆ A x) ∧ ∀ x, (A' x).card = Q := by
  choose A' sub card using fun x => exists_subset_card_eq (size x)
  exact ⟨A',sub,card⟩

variable [DecidableEq V] [DecidableEq C]

/-- Vertices witnessing singleton colors in a set for a full coloring. -/
def witnesses (c : V → C) (S : Finset V) := singles (fun x => some (c x)) S

theorem mem_witnesses {c : V → C} {S : Finset V} {x : V} :
    x ∈ witnesses c S ↔ x ∈ S ∧ ∀ y ∈ S, c y = c x → y = x := by
  simp [witnesses,single_mem]

theorem witness_colors (c : V → C) (S : Finset V) :
    ((witnesses c S).image c).card = (witnesses c S).card := by
  exact card_image_of_injOn (fun x hx y hy e =>
    (mem_witnesses.mp hy).2 x (mem_witnesses.mp hx).1 e)

def PCFColor (N : V → Finset V) (A : V → Finset C) (h : ℕ) (c : V → C) : Prop :=
  Coloring N A c ∧ ∀ v, min h (N v).card ≤ (witnesses c (N v)).card

end PCF
