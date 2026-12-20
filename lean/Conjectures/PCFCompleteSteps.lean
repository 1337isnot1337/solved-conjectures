import Conjectures.PCFCompleteOne

/-! Finite greedy completion with a local budget for additional restrictions. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f : V → Option C}
  {R : (V → Option C) → Prop}

/-- At each hole the invariant supplies additional forbidden colors. -/
def CanFill (N : V → Finset V) (A : V → Finset C)
    (R : (V → Option C) → Prop) : Prop :=
  ∀ f, R f → ∀ x, f x = none → ∃ D : Finset (Option C),
    (N x).card + D.card < (A x).card ∧ ∀ c, some c ∉ D → R (addColor f x c)

theorem fill (sn : Simple N) (step : CanFill N A R)
    (s : Finset V) (pf : Proper N A f) (hf : R f) :
    ∃ g, Proper N A g ∧ R g ∧ Keeps f g ∧ ∀ x ∈ s, g x ≠ none := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,pf,hf,fun _ _ => rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨g,pg,hg,keep,full⟩ := ih
    by_cases hx : g x = none
    · obtain ⟨D,hD,next⟩ := step g hg x hx
      have cap : (palette g (N x) ∪ D).card < (A x).card :=
        lt_of_le_of_lt ((card_union_le _ _).trans
          (Nat.add_le_add_right (palette_card _ _) _)) hD
      obtain ⟨c,hc,free⟩ := available cap
      rw [mem_union,not_or] at free
      have stable : Keeps g (addColor g x c) := add_keeps hx
      refine ⟨_,pg.add sn hc free.1,next c free.2,?_,?_⟩
      · intro v hv
        rw [stable v (by rw [keep _ hv]; exact hv),keep _ hv]
      · intro v hv
        rcases mem_insert.mp hv with e|e
        · subst v
          simp
        rw [stable _ (full _ e)]
        exact full _ e
    · exact ⟨g,pg,hg,keep,fun v hv => (mem_insert.mp hv).elim (fun e => e ▸ hx) (full v)⟩

end PCF
