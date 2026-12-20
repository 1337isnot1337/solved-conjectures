import Conjectures.PCFEraseCount

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type} [DecidableEq V] [DecidableEq C] [Fintype V]
    {f : V → Option C} {P : V → W → Finset C} {u : V → W}
    {B T : Finset (Finset V)} {S : Finset V} {ε : ℝ}
    {N : V → Finset V} {A : V → Finset C}

structure Sufficient (P : V → W → Finset C) (u : V → W) (f : V → Option C)
    (S : Finset V) (ε : ℝ) : Prop where
  singles : 25*ε*S.card ≤ ((PCF.singles f S).card:ℝ)
  holes : ((PCF.holes f S).card:ℝ) ≤ 3*ε*S.card
  unused : ((S ∩ outOfMask P u f).card:ℝ) ≤ ε*S.card

theorem adequate_drop (h : Sufficient P u f S ε) (Y : Finset V)
    (y : ((S ∩ Y).card:ℝ) ≤ 4*ε*S.card) :
    let g := dropAt (outOfMask P u f ∪ Y) f
    ((holes g S).card:ℝ)+ε*S.card ≤ (singles g S).card := by
  let X := outOfMask P u f ∪ Y
  have b : ((S ∩ X).card:ℝ) ≤ 5*ε*S.card := by
    unfold X
    rw [inter_union_distrib_left]
    have c : (((S ∩ outOfMask P u f) ∪ (S ∩ Y)).card:ℝ) ≤
        (S ∩ outOfMask P u f).card + ((S ∩ Y).card:ℝ) := by exact_mod_cast card_union_le _ _
    linarith only [c,y,h.unused]
  obtain ⟨a,d⟩ := drop_loss f S X
  have l : ((singles f S).card:ℝ) ≤ (singles (dropAt X f) S).card + 2*((S ∩ X).card:ℝ) :=
    by exact_mod_cast a
  have m : ((holes (dropAt X f) S).card:ℝ) ≤ (holes f S).card + ((S ∩ X).card:ℝ) :=
    by exact_mod_cast d
  change ((holes (dropAt X f) S).card:ℝ)+ε*S.card ≤ (singles (dropAt X f) S).card
  linarith only [b,l,m,h.holes,h.singles]

theorem good_of_adequate (p : Proper N A f)
    (ok : ∀ S ∈ T, Sufficient P u f S ε ∧ ¬ overload B P S ε u) :
    ∃ g, Good N A T B ε g := by
  obtain ⟨F,hF,cover⟩ := mask_cover B P u
  refine ⟨_,p.dropAt (outOfMask P u f ∪ F.biUnion feet),?_,
    fun S hS => adequate_drop (ok S hS).1 _ (cover_size hF (ok S hS).2)⟩
  intro S hS
  apply erase_small cover _ hS
  intro x c e
  obtain ⟨hx,hc⟩ := dropAt_some.mp e
  refine ⟨?_,fun h => hx (mem_union_right _ h)⟩
  by_contra n
  exact hx (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,c,hc,n⟩))

end
end PCF
