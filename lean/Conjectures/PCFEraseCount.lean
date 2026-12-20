import Conjectures.PCFErase
import Conjectures.PCFDiscardDefs
import Conjectures.PCFLeft

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem past_left_union (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    holes f S ⊆ past f σ i S ∪ left f σ i S := by
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  rcases lt_or_ge (σ x).val i with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨m,e,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨m,e,h⟩)

theorem stage_holes (f : V → Option C) (σ : V → Fin R) (ω : Tape V C) (i J : ℕ) (S : Finset V) :
    (holes (stage N A f σ ω i) S).card ≤
    (trouble A J ω (stage N A f σ ω i) (past f σ i S)).card + (left f σ i S).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  have h : f x = none := by
    by_contra ne
    have n : x ∉ past f σ i univ := by simp [past,ne]
    exact ne ((stage_eq n).symm.trans e)
  rcases mem_union.mp (past_left_union f σ i S (mem_filter.mpr ⟨m,h⟩)) with p|l
  · exact mem_union_left _ (mem_filter.mpr ⟨p,Or.inl e⟩)
  exact mem_union_right _ l

variable {W : Type}

def outOfMask (P : V → W → Finset C) (u : V → W) (g : V → Option C) :=
  univ.filter fun x => ∃ c, g x = some c ∧ c ∉ P x (u x)

theorem mask_losses {P : V → W → Finset C} {u : V → W} {J : ℕ}
    (first : ∀ x c, f x = some c → c ∈ P x (u x))
    (early' : ∀ x c, ¬ lateAt A J ω x c → c ∈ P x (u x)) (S : Finset V) :
    S ∩ outOfMask P u (stage N A f σ ω i) ⊆
      trouble A J ω (stage N A f σ ω i) (past f σ i S) := by
  intro x hx
  obtain ⟨m,b⟩ := mem_inter.mp hx
  obtain ⟨c,e,n⟩ := (mem_filter.mp b).2
  have p : x ∈ past f σ i univ := by
    by_contra n'
    exact n (first _ _ ((stage_eq n').symm.trans e))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,(mem_filter.mp p).2⟩,
    Or.inr ⟨c,e,Classical.byContradiction fun a => n (early' x c a)⟩⟩

end
end PCF
