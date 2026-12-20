import Conjectures.PCFHighColor

/-! Protect singleton colors in each neighborhood. A set of initial
colors may be excluded from consideration until there are enough witnesses. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {f : V → Option C} {P : Finset (Option C)} {h : ℕ}

def eligible (f : V → Option C) (S : Finset V) (P : Finset (Option C)) :=
  S.filter fun i => f i ≠ none ∧ f i ∉ P

def Protected (h : ℕ) (S : Finset V) (P : Finset (Option C)) (f : V → Option C) :=
  h ≤ (singles f S).card ∨ eligible f S P ⊆ singles f S

theorem Protected.protect (ok : Protected h S P f) : Protects f S h (Protected h S P) := by
  by_cases enough : h ≤ (singles f S).card
  · obtain ⟨D,hd,hd'⟩ := protect_singletons enough
    exact ⟨D,hd,fun i a hi ha => Or.inl (hd' i a hi ha)⟩
  have sub := ok.resolve_left enough
  refine ⟨(eligible f S P).image f,card_image_le.trans
    ((card_le_card sub).trans (by omega)),?_⟩
  intro x c hole free
  right
  intro i hi
  obtain ⟨is,col,out⟩ := mem_filter.mp hi
  by_cases e : i = x
  · subst i
    rw [add_self] at out
    apply fresh_single is
    intro used
    obtain ⟨j,hj,eq⟩ := mem_image.mp (mem_erase.mp used).2
    have em : j ∈ eligible f S P := mem_filter.mpr ⟨hj,by rw [eq]; simp [out]⟩
    exact free is (mem_image.mpr ⟨j,em,eq⟩)
  rw [add_other e] at col out
  have em : i ∈ eligible f S P := mem_filter.mpr ⟨is,col,out⟩
  exact single_survives hole (sub em)
    (fun hx eq => free hx (mem_image.mpr ⟨i,em,eq.symm⟩))

def initial (X : Finset V) (c : V → C) (i : V) : Option C :=
  if i ∈ X then some (c i) else none

variable {X : Finset V} {c : V → C} {N : V → Finset V} {A : V → Finset C}

omit [DecidableEq C] in
theorem initial_proper (ok : Coloring (aux N X h) A c) : Proper N A (initial X c) := by
  constructor
  · intro i a hi
    by_cases hx : i ∈ X
    · simp [initial,hx] at hi
      exact hi ▸ ok.1 i
    simp [initial,hx] at hi
  · intro i j a adj hi hj
    by_cases ix : i ∈ X
    · by_cases jx : j ∈ X
      · simp [initial,ix] at hi
        simp [initial,jx] at hj
        exact ok.2 _ _ (aux_original ix jx adj) (hi.trans hj.symm)
      simp [initial,jx] at hj
    simp [initial,ix] at hi

theorem initial_singles (X S : Finset V) (c : V → C) :
    singles (initial X c) S = witnesses c (S ∩ X) := by
  ext i
  rw [single_mem,mem_witnesses,mem_inter]
  by_cases ix : i ∈ X
  · simp only [initial,ix,ite_true,reduceCtorEq,ne_eq,not_false_eq_true,true_and,and_true]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro u j hj e
      exact u j (mem_inter.mp hj).1 (by simp [(mem_inter.mp hj).2,e])
    · intro u j hj e
      by_cases jx : j ∈ X
      · exact u j (mem_inter.mpr ⟨hj,jx⟩) (by simpa [jx] using e)
      simp [jx] at e
  simp [initial,ix]

end PCF
