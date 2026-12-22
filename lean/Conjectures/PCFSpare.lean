import Conjectures.PCFLeft
import Conjectures.PCFRoundStage
import Conjectures.PCFFlex

/-! Earlier scheduled neighbors can remove at most one additional
color each, uniformly in every later proposal history. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {R Q : ℕ} {f : V → Option C} {σ : V → Fin R} {N : V → Finset V}
  {A : V → Finset C} {x : V} {δ : ℝ}

theorem used_stage (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (ω : Tape V C) (i : ℕ) (x : V) :
    (used (A x) (stage N A f σ ω i) (N x)).card ≤
      (used (A x) f (N x)).card + (past f σ i (N x)).card := by
  let g := stage N A f σ ω i
  have sub : used (A x) g (N x) ⊆ used (A x) f (N x) ∪ used (A x) g (past f σ i (N x)) := by
    intro c hc
    obtain ⟨ha,y,hy,he⟩ := mem_filter.mp hc
    by_cases hs : y ∈ past f σ i univ
    · have hy' : y ∈ past f σ i (N x) := mem_filter.mpr ⟨hy,(mem_filter.mp hs).2⟩
      exact mem_union_right _ (mem_filter.mpr ⟨ha,y,hy',he⟩)
    · have eq : g y = f y := stage_eq hs
      exact mem_union_left _ (mem_filter.mpr ⟨ha,y,hy,eq.symm.trans he⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact (used_card_le _ _ _).trans (card_le_card (filter_subset _ _))

theorem spare_stage (size : (A x).card = Q) (f : V → Option C)
    (σ : V → Fin R) (ω : Tape V C) (i : ℕ) :
    (Q:ℝ) - (proposers f (N x)).card + slack (A x) f (N x) - (past f σ i (N x)).card ≤
      (spare N A (stage N A f σ ω i) x).card := by
  let g := stage N A f σ ω i
  have sub : used (A x) g (N x) ⊆ A x := filter_subset _ _
  have he : ((used (A x) g (N x)).card:ℝ) ≤
      (used (A x) f (N x)).card + ((past f σ i (N x)).card:ℝ) :=
    by exact_mod_cast used_stage N A f σ ω i x
  change _ ≤ (((A x \ used (A x) g (N x)).card:ℝ))
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),size]
  unfold slack
  linarith only [he]

theorem spare_schedule [NeZero R] (size : (A x).card = Q)
    (h : Scheduled f σ (N x) Q δ) (ω : Tape V C) (i : ℕ) (hi : i ≤ R) :
    let t := 1 - (i:ℝ)/R
    t*(Q - ((proposers f (N x)).card:ℝ)) + (1-t)*(Q - ((N x).card:ℝ)) +
      slack (A x) f (N x) - δ*Q ≤ (spare N A (stage N A f σ ω i) x).card := by
  have he : ((holes f (N x)).card:ℝ) + (proposers f (N x)).card = (N x).card :=
    by exact_mod_cast holes_proposers f (N x)
  dsimp only
  linarith only [spare_stage (N:=N) size f σ ω i,(abs_le.mp (h.past i hi)).2,
    congrArg (fun z => (i:ℝ)/R*z) he]

end
end PCF
