import Conjectures.PCFEraseBad
import Conjectures.PCFEraseCover
import Conjectures.PCFVariation

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type} [DecidableEq V] [DecidableEq C]
  {B : Finset (Finset V)} {P : V → W → Finset C} {ω : V → W}
  {F : Finset (Witness V)} {f g : V → Option C} {S : Finset V}
  {N : V → Finset V} {A : V → Finset C}

def dropAt (X : Finset V) (f : V → Option C) (x : V) := if x ∈ X then none else f x

omit [DecidableEq C] in
theorem dropAt_some {X : Finset V} {x : V} {c : C} :
    dropAt X f x = some c ↔ x ∉ X ∧ f x = some c := by
  by_cases h : x ∈ X <;> simp [dropAt,h]

omit [DecidableEq C] in
theorem Proper.dropAt (p : Proper N A f) (X : Finset V) : Proper N A (dropAt X f) :=
  ⟨fun x c e => p.listed x c (dropAt_some.mp e).2,
   fun x y c h e e' => p.diff x y c h (dropAt_some.mp e).2 (dropAt_some.mp e').2⟩

theorem erase_small (cover : ∀ t ∈ full B, hit P t ω → ∃ x ∈ feet t, x ∈ F.biUnion feet)
    (valid : ∀ x c, g x = some c → c ∈ P x (ω x) ∧ x ∉ F.biUnion feet)
    (hS : S ∈ B) : (nonsingles g S).card ≤ 2 := by
  by_contra! bad
  obtain ⟨t,h,hd,⟨c,e,f'⟩,⟨d,e',f''⟩⟩ := double_of_many bad
  obtain ⟨ca,a⟩ := valid _ _ e
  obtain ⟨cb,b⟩ := valid _ _ f'
  obtain ⟨cc,c'⟩ := valid _ _ e'
  obtain ⟨cd,d'⟩ := valid _ _ f''
  obtain ⟨x,hx,m⟩ := cover t (mem_full.mpr ⟨⟨S,hS,h⟩,hd⟩)
    ⟨⟨c,ca,cb⟩,⟨d,cc,cd⟩⟩
  rcases mem_feet.mp hx with rfl|rfl|rfl|rfl
  · exact a m
  · exact b m
  · exact c' m
  · exact d' m

theorem drop_loss (f : V → Option C) (S X : Finset V) :
    (singles f S).card ≤ (singles (dropAt X f) S).card + 2*(S ∩ X).card ∧
    (holes (dropAt X f) S).card ≤ (holes f S).card + (S ∩ X).card := by
  constructor
  · apply singles_loss
    intro x hx n
    simp [dropAt,show x ∉ X from fun h => n (mem_inter.mpr ⟨hx,h⟩)]
  refine le_trans (card_le_card ?_) (card_union_le (holes f S) (S ∩ X))
  intro x hx
  obtain ⟨m,h⟩ := mem_filter.mp hx
  by_cases e : x ∈ X
  · exact mem_union_right _ (mem_inter.mpr ⟨m,e⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨m,by simpa [dropAt,e] using h⟩)

end
end PCF
