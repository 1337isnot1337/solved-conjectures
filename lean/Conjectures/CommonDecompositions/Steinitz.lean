import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two ordering facts used for sparse pairs

A balanced ordering of numbers with sum zero, and the positions obtained by listing items
group by group.
-/

namespace CommonDecompositions

open Finset

variable {α : Type*} [DecidableEq α]

/-- Numbers in `[-B, B]` with total `-c` can be listed so that `c` plus every prefix sum stays
in `[-B, B]`. -/
lemma exists_balanced_order (x : α → ℤ) (B : ℤ) (s : Finset α) (hx : ∀ i ∈ s, |x i| ≤ B)
    (c : ℤ) (hc : |c| ≤ B) (hs : c + ∑ i ∈ s, x i = 0) :
    ∃ l : List α, l.Nodup ∧ l.toFinset = s ∧ ∀ j, |c + ((l.take j).map x).sum| ≤ B := by
  induction s using Finset.strongInduction generalizing c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], List.nodup_nil, rfl, by simpa using hc⟩
    obtain ⟨a, ha, hac⟩ : ∃ a ∈ s, |c + x a| ≤ B := by
      rcases lt_trichotomy c 0 with h | h | h
      · obtain ⟨a, ha, h0⟩ : ∃ a ∈ s, 0 ≤ x a := by
          by_contra hcon
          push Not at hcon
          have := sum_nonpos fun i hi => (hcon i hi).le
          omega
        have h1 := abs_le.1 (hx a ha)
        have h2 := abs_le.1 hc
        exact ⟨a, ha, abs_le.2 ⟨by omega, by omega⟩⟩
      · obtain ⟨a, ha⟩ := hne
        exact ⟨a, ha, by rw [h, zero_add]; exact hx a ha⟩
      · obtain ⟨a, ha, h0⟩ : ∃ a ∈ s, x a ≤ 0 := by
          by_contra hcon
          push Not at hcon
          have := sum_nonneg fun i hi => (hcon i hi).le
          omega
        have h1 := abs_le.1 (hx a ha)
        have h2 := abs_le.1 hc
        exact ⟨a, ha, abs_le.2 ⟨by omega, by omega⟩⟩
    have hsum := add_sum_erase s x ha
    obtain ⟨l, hl, hls, hpre⟩ := ih (s.erase a) (erase_ssubset ha)
      (fun i hi => hx i (mem_of_mem_erase hi)) (c + x a) hac (by omega)
    refine ⟨a :: l, List.nodup_cons.2 ⟨fun h => ?_, hl⟩, ?_, fun j => ?_⟩
    · rw [← List.mem_toFinset, hls] at h
      exact notMem_erase _ _ h
    · rw [List.toFinset_cons, hls, insert_erase ha]
    · cases j with
      | zero => simpa using hc
      | succ j => simpa [add_assoc] using hpre j

/-- List a finite set group by group, the groups in the order `l`. Positions are a bijection
onto an initial segment, and every group occupies an interval. -/
lemma exists_positions {κ : Type*} [DecidableEq κ] (s : Finset α) (g : α → κ) (l : List κ)
    (hl : l.Nodup) (hg : ∀ a ∈ s, g a ∈ l) :
    ∃ pos : α → ℕ, Set.InjOn pos s ∧ s.image pos = range s.card ∧ ∀ a ∈ s,
      ((l.take (l.idxOf (g a))).map fun k => (s.filter (g · = k)).card).sum ≤ pos a ∧
      pos a < ((l.take (l.idxOf (g a) + 1)).map fun k => (s.filter (g · = k)).card).sum := by
  set w : κ → ℕ := fun k => (s.filter (g · = k)).card with hw
  set start : ℕ → ℕ := fun j => ((l.take j).map w).sum with hstart
  have hsucc : ∀ j (hj : j < l.length), start (j + 1) = start j + w l[j] := by
    intro j hj
    simp only [hstart]
    rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append]
    simp
  have hmono : ∀ i j, i ≤ j → start i ≤ start j := by
    intro i j hij
    simp only [hstart]
    refine List.Sublist.sum_le_sum ?_ (fun _ _ => Nat.zero_le _)
    exact (List.take_sublist_take_left hij).map w
  let idx : α → ℕ := fun a =>
    if h : a ∈ s.filter (g · = g a) then ((s.filter (g · = g a)).equivFin ⟨a, h⟩ : ℕ) else 0
  have hidx : ∀ a ∈ s, idx a < w (g a) := by
    intro a ha
    have h : a ∈ s.filter (g · = g a) := mem_filter.2 ⟨ha, rfl⟩
    simp only [idx, dite_eq_left h]
    exact Fin.is_lt _
  set pos : α → ℕ := fun a => start (l.idxOf (g a)) + idx a with hpos
  have hbounds : ∀ a ∈ s, start (l.idxOf (g a)) ≤ pos a ∧ pos a < start (l.idxOf (g a) + 1) := by
    intro a ha
    have hj := List.idxOf_lt_length_of_mem (hg a ha)
    refine ⟨Nat.le_add_right _ _, ?_⟩
    rw [hsucc _ hj, List.getElem_idxOf]
    exact Nat.add_lt_add_left (hidx a ha) _
  have hinj : Set.InjOn pos s := by
    intro a ha b hb hab
    rw [mem_coe] at ha hb
    have hgab : g a = g b := by
      by_contra hne
      have h1 := hbounds a ha
      have h2 := hbounds b hb
      have hne' : l.idxOf (g a) ≠ l.idxOf (g b) := fun h =>
        hne ((List.idxOf_inj (hg a ha)).1 h)
      rcases lt_or_gt_of_ne hne' with h | h
      · have := hmono _ _ (Nat.succ_le_of_lt h)
        rw [Nat.succ_eq_add_one] at this
        omega
      · have := hmono _ _ (Nat.succ_le_of_lt h)
        rw [Nat.succ_eq_add_one] at this
        omega
    have h1 : idx a = idx b := by
      simp only [hpos] at hab
      rw [hgab] at hab
      omega
    have ha' : a ∈ s.filter (g · = g b) := mem_filter.2 ⟨ha, hgab⟩
    have hb' : b ∈ s.filter (g · = g b) := mem_filter.2 ⟨hb, rfl⟩
    have key : ∀ (k : κ) (hk : g a = k) (h : a ∈ s.filter (g · = g a)),
        ((s.filter (g · = g a)).equivFin ⟨a, h⟩ : ℕ) =
          ((s.filter (g · = k)).equivFin ⟨a, hk ▸ h⟩ : ℕ) := by
      rintro k rfl h
      rfl
    have haa : a ∈ s.filter (g · = g a) := mem_filter.2 ⟨ha, rfl⟩
    simp only [idx, dite_eq_left haa, dite_eq_left hb'] at h1
    rw [key (g b) hgab haa] at h1
    exact congrArg Subtype.val ((s.filter (g · = g b)).equivFin.injective (Fin.ext h1))
  have htot : start l.length = s.card := by
    simp only [hstart, List.take_length]
    rw [← List.sum_toFinset w hl]
    exact (card_eq_sum_card_fiberwise fun a ha => List.mem_toFinset.2 (hg a ha)).symm
  refine ⟨pos, hinj, ?_, hbounds⟩
  refine eq_of_subset_of_card_le (fun p hp => ?_) (by rw [card_range, card_image_of_injOn hinj])
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
  have h1 := (hbounds a ha).2
  have h2 := hmono _ _ (Nat.succ_le_of_lt (List.idxOf_lt_length_of_mem (hg a ha)))
  rw [Nat.succ_eq_add_one, htot] at h2
  exact mem_range.2 (h1.trans_le h2)

end CommonDecompositions
