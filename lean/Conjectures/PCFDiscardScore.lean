import Conjectures.PCFDiscardMean

/-! After fixing the other tapes, the slot loss count dominates all
failed or late proposals. Including the fixed tapes' old bids on the slot
in the outside palette only enlarges the count. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

namespace Discard

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}

variable {N : V → Finset V} {f g : V → Option C} {σ : V → Fin R}
  {U : Finset V} {i r : ℕ}

def outsideColors (N : V → Finset V) (A : V → Finset C)
    (g : V → Option C) (U : Finset V) (u : Tape V C) (x : V) :=
  (N x ∩ U).image (bids N A g U u)

private theorem survives (sn : Simple N) (u v : Tape V C) (sub : S ⊆ U)
    (hx : x ∈ S) {c : C} (e : select (spare N A g x) (v x) = some c)
    (safe : ¬ Lost A (spare N A g) (outsideColors N A g U u) J S v x) :
    updateRound N A g U (mix S u v) x = some c := by
  rw [updateRound,ite_eq_left (sub hx),keep_some]
  refine ⟨by simpa [bids,sub hx,mix,hx] using e,?_⟩
  intro y hy eq
  obtain ⟨yu,sel⟩ := bid_some eq
  apply safe
  by_cases ys : y ∈ S
  · have ne : y ≠ x := fun he => sn.loopless x (he ▸ hy)
    rw [mix,ite_eq_left ys] at sel
    exact .inr (.inr ⟨y,mem_erase.mpr ⟨ne,ys⟩,sel.trans e.symm⟩)
  rw [mix,ite_eq_right ys] at sel
  exact .inr (.inl (mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,yu⟩,by
    rw [bids,ite_eq_left yu,sel,e]⟩))

theorem dominates (sn : Simple N) (u v : Tape V C) (sub : S ⊆ U)
    (h : Slot ε n Q R J A (spare N A g) (outsideColors N A g U u) S) :
    trouble A J (mix S u v) (updateRound N A g U (mix S u v)) S ⊆
      losses A (spare N A g) (outsideColors N A g U u) J S v := by
  intro i hi
  obtain ⟨hs,e⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hs,?_⟩
  by_contra safe
  have live := select_nonempty (h.nonempty hs) (v i)
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp live
  have ok := survives sn u v sub hs hc safe
  rw [ok] at e
  rcases e with empty|⟨d,eq,late⟩
  · contradiction
  obtain rfl := Option.some.inj eq
  rw [lateAt,mix,ite_eq_left hs] at late
  exact safe (.inl ⟨_,hc,late⟩)

end Discard

end
end PCF
