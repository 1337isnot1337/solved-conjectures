module

public import Conjectures.MajorityTournament.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Filter

/-!
# Relabelling finite tournaments
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open scoped Classical

variable {α β : Type*} {V : Finset α} {W : Finset β} {G : α → α → Prop} {H : β → β → Prop}
  {f : α → β}

/-- Matching the colors and the entire set of wins preserves the score of a row. -/
theorem image_row [DecidableEq β] (inj : Set.InjOn f ↑V) {x : α} (hx : x ∈ V)
    (e : (wins V G x).image f = wins W H (f x)) {c : α → Color} {d : β → Color}
    (colors : ∀ y ∈ V, d (f y) = c y) : rowScore W H d (f x) = rowScore V G c x := by
  have hw : Set.InjOn f ↑(wins V G x) := inj.mono (filter_subset _ _)
  have hd : deg W H (f x) = deg V G x := by
    rw [deg, ← e, card_image_of_injOn hw]
    rfl
  have hh (j : Color) : hits W H d (f x) j = hits V G c x j := by
    unfold hits
    rw [← e, filter_image, card_image_of_injOn (hw.mono (filter_subset _ _))]
    congr 1
    apply filter_congr
    intro y hy
    rw [colors y (mem_filter.mp hy).1]
  have hs : slack W H d (f x) = slack V G c x := by simp only [slack,hd,hh,colors x hx]
  have hf : flagged W H d (f x) ↔ flagged V G c x := by simp only [flagged,hs,hh,hd,colors x hx]
  simp only [rowScore,hs,hf]

def pull (f : α → β) (H : β → β → Prop) (x y : α) : Prop := H (f x) (f y)

theorem pull_tournament (h : Set.BijOn f ↑V ↑W) (ht : Tournament W H) :
    Tournament V (pull f H) := by
  refine ⟨fun x hx => ht.loopless _ (h.mapsTo hx), ?_⟩
  intro x hx y hy ne
  exact ht.pair _ (h.mapsTo hx) _ (h.mapsTo hy) (ne ∘ h.injOn hx hy)

theorem pull_wins_image (h : Set.BijOn f ↑V ↑W) (H : β → β → Prop) (x : α) :
    (wins V (pull f H) x).image f = wins W H (f x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h.mapsTo hz, he⟩
  · intro hy
    obtain ⟨hy, e⟩ := mem_filter.mp hy
    obtain ⟨z,hz,rfl⟩ := h.surjOn hy
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, e⟩, rfl⟩

theorem pull_deg (h : Set.BijOn f ↑V ↑W) (H : β → β → Prop) (x : α) :
    deg V (pull f H) x = deg W H (f x) := by
  unfold deg
  rw [← pull_wins_image h]
  exact (card_image_of_injOn (show Set.InjOn f ↑(wins V (pull f H) x) from
    h.injOn.mono (filter_subset _ _))).symm

theorem pull_reduced (h : Set.BijOn f ↑V ↑W) (hr : Reduced W H) : Reduced V (pull f H) := by
  constructor
  · intro x hx
    rw [pull_deg h]
    exact hr.1 _ (h.mapsTo hx)
  · intro x hx y hy ex ey
    rw [pull_deg h] at ex ey
    exact h.injOn hx hy (hr.2 _ (h.mapsTo hx) _ (h.mapsTo hy) ex ey)

theorem push_score [Nonempty α] (h : Set.BijOn f ↑V ↑W) (H : β → β → Prop)
    (c : α → Color) : ∃ d : β → Color, score W H d = score V (pull f H) c := by
  let d := c ∘ Function.invFunOn f ↑V
  have colors : ∀ y ∈ V, d (f y) = c y := fun _ hy =>
    congrArg c (h.injOn.leftInvOn_invFunOn hy)
  refine ⟨d,Eq.symm ?_⟩
  unfold score
  refine sum_bij (fun x _ => f x) (fun _ hx => h.mapsTo hx)
    (fun _ hx _ hy => h.injOn hx hy) ?_ ?_
  · intro y hy
    obtain ⟨x,hx,e⟩ := h.surjOn hy
    exact ⟨x,hx,e⟩
  exact fun x hx => (image_row h.injOn hx (pull_wins_image h H x) colors).symm

end MajorityTournament
