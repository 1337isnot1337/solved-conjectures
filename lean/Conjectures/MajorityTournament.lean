module

public import Conjectures.MajorityTournament.Padding
public import Conjectures.MajorityTournament.Reduction
public import Conjectures.MajorityTournament.Repair
public import Conjectures.MajorityTournament.Expected
public import Conjectures.MajorityTournament.HeadRow
public import Conjectures.MajorityTournament.Weighted

/-!
# Majority three-colouring of finite tournaments

This answers Question 2 in Section 5 of Kreutzer, Oum, Seymour, van der Zypen
and Wood, *Majority Colourings of Digraphs* (arXiv:1608.03040v1).
For every vertex at most half of its out-neighbours receive its colour.
There is no requirement on the sizes of the colour classes.
-/

@[expose] public section

namespace MajorityTournament
open Finset Charge
open scoped Classical

/-- Cyclic shifts of consecutive triples give a starting score below 19. -/
theorem start (m : ℕ) (hm : 160 ≤ m) (G : ℕ → ℕ → Prop) (ho : Ordered (3*m) G)
    (hr : Reduced (range (3*m)) G) :
    ∃ c : ℕ → Color, score (range (3*m)) G c ≤ 18 :=
  start_of_early ho hm hr (head_total ho hm fun _ => head_row ho hm weights_ok)

/-- The low-score start also exists on the original reduced tournament. -/
theorem reduced_start {α : Type*} (V : Finset α) (G : α → α → Prop)
    (h : Tournament V G) (hr : Reduced V G) :
    ∃ c : α → Color, score V G c ≤ 18 :=
  start_of_ordered h hr start

/-- The theorem on any finite vertex set, with the relation restricted to it. -/
theorem majority_three_colorable {α : Type*} (V : Finset α) (G : α → α → Prop)
    (h : Tournament V G) : Colorable V G := by
  induction n : V.card using Nat.strong_induction_on generalizing V G with
  | h n ih =>
    by_cases hr : Reduced V G
    · obtain ⟨c,hc⟩ := reduced_start V G h hr
      exact repair V G c h hc
    · refine reduction V G h ?_ hr
      intro W H lt th
      exact ih W.card (by omega) W H th rfl

/-- Every finite tournament has a majority three-colouring. -/
theorem majority_three_coloring {α : Type*} [Fintype α] (G : α → α → Prop)
    (loopless : ∀ x, ¬ G x x)
    (pair : ∀ x y, x ≠ y → (G x y ↔ ¬ G y x)) :
    ∃ c : α → Fin 3, ∀ x,
      2 * (univ.filter fun y => G x y ∧ c y = c x).card ≤ (univ.filter (G x)).card := by
  obtain ⟨c,hc⟩ := majority_three_colorable univ G
    ⟨fun x _ => loopless x, fun x _ y _ => pair x y⟩
  refine ⟨c,fun x => ?_⟩
  simpa only [ValidAt, hits, deg, wins, filter_filter] using hc x (mem_univ x)

end MajorityTournament
