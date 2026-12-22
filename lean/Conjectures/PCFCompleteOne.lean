import Conjectures.PCFDefs

/-! A single list-coloring step. Forbidden colors are represented by
`some c`, so holes can simply be omitted from the palette. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C]

def palette (f : V → Option C) (S : Finset V) : Finset (Option C) := (S.image f).erase none

def addColor (f : V → Option C) (x : V) (c : C) : V → Option C :=
  Function.update f x (some c)

def Keeps (f g : V → Option C) : Prop := ∀ v, f v ≠ none → g v = f v

variable {N : V → Finset V} {A : V → Finset C} {f g : V → Option C}
  {x y : V} {c : C} {S : Finset V}

omit [DecidableEq C] in
@[simp] lemma add_self : addColor f x c x = some c := Function.update_self _ _ _

omit [DecidableEq C] in
lemma add_other (h : y ≠ x) : addColor f x c y = f y := Function.update_of_ne h _ _

omit [DecidableEq V] in
lemma palette_mem (hy : y ∈ S) (h : f y ≠ none) : f y ∈ palette f S :=
  mem_erase.mpr ⟨h,mem_image_of_mem _ hy⟩

omit [DecidableEq V] in
lemma palette_card (f : V → Option C) (S : Finset V) : (palette f S).card ≤ S.card :=
  (card_le_card (erase_subset _ _)).trans card_image_le

lemma available {L : Finset C} {D : Finset (Option C)} (h : D.card < L.card) :
    ∃ c ∈ L, some c ∉ D := by
  by_contra! hn
  have le := card_le_card_of_injOn some hn (fun _ _ _ _ e => Option.some.inj e)
  exact (not_lt_of_ge le) h

omit [DecidableEq C] in
lemma add_keeps (hx : f x = none) : Keeps f (addColor f x c) :=
  fun _ hy => add_other (fun eq => hy (eq ▸ hx))

lemma Proper.add (p : Proper N A f) (simple : Simple N)
    (hc : c ∈ A x) (free : some c ∉ palette f (N x)) : Proper N A (addColor f x c) := by
  have avoid (v : V) (hv : v ∈ N x) : addColor f x c v ≠ some c := by
    rw [add_other (show v ≠ x by intro e; subst v; exact simple.loopless _ hv)]
    intro eq
    exact free (mem_erase.mpr ⟨by simp,mem_image.mpr ⟨v,hv,eq⟩⟩)
  constructor
  · intro v a h
    by_cases e : v = x
    · subst v
      rw [add_self] at h
      exact Option.some.inj h ▸ hc
    rw [add_other e] at h
    exact p.listed _ _ h
  · intro v u a adj eq ne
    by_cases e : v = x
    · subst v
      rw [add_self] at eq
      exact avoid u adj (ne.trans eq.symm)
    by_cases e' : u = x
    · subst u
      rw [add_self] at ne
      exact avoid v (simple.symm adj) (eq.trans ne.symm)
    rw [add_other e] at eq
    rw [add_other e'] at ne
    exact p.diff _ _ _ adj eq ne

end PCF
