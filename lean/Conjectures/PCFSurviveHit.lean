import Conjectures.PCFRoundValid

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}

def claims (g : V → Option C) (S : Finset V) := (singles g S).image g

def strikes (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (S U : Finset V) (ω : Tape V C) :=
  U.filter fun x => select (spare N A g x) (ω x) ∈ claims g S

omit [Fintype V] [Fintype C] in
theorem claims_card (g : V → Option C) (S : Finset V) :
    (claims g S).card = (singles g S).card :=
  card_image_of_injOn (singles_inj g S)

omit [Fintype V] [Fintype C] in
theorem claims_ne {S : Finset V} {d : Option C} (h : d ∈ claims g S) : d ≠ none := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hx).2.1

omit [Fintype V] [Fintype C] in
theorem mem_singles {S : Finset V} :
    x ∈ singles g S ↔ x ∈ S ∧ g x ≠ none ∧ ∀ y ∈ S, g y = g x → y = x := mem_filter

theorem strike_loss (h : ∀ x ∈ U, g x = none) (S : Finset V) (ω : Tape V C) :
    (singles g S).card ≤ (singles (updateRound N A g U ω) S).card +
      (strikes N A g S (S ∩ U) ω).card := by
  let Z := strikes N A g S (S ∩ U) ω
  let g' := updateRound N A g U ω
  have sub : claims g S ⊆ claims g' S ∪ Z.image g' := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨m,e,u⟩ := mem_singles.mp hx
    have n : x ∉ U := fun a => e (h _ a)
    have k : g' x = g x := by simp [g',updateRound,n]
    by_cases a : g x ∈ Z.image g'
    · exact mem_union_right _ a
    refine mem_union_left _ (mem_image.mpr ⟨x,mem_singles.mpr ⟨m,by rw [k]; exact e,?_⟩,k⟩)
    intro y my eq
    have t := eq.trans k
    by_cases b : y ∈ U
    · have w := t
      obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp e
      rw [hc] at t
      change updateRound N A g U ω y = _ at t
      rw [updateRound,ite_eq_left b] at t
      have s := (bid_some (keep_some.mp t).1).2
      have j : y ∈ Z := mem_filter.mpr ⟨mem_inter.mpr ⟨my,b⟩,
        mem_image.mpr ⟨x,hx,hc.trans s.symm⟩⟩
      exact False.elim (a (mem_image.mpr ⟨y,j,w⟩))
    exact u y my (by simpa [g',updateRound,b] using t)
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [claims_card,claims_card] at a
  exact a.trans (Nat.add_le_add_left card_image_le _)

end
end PCF
