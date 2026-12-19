module

public import Conjectures.MajorityTournament.Blocks
public import Conjectures.MajorityTournament.Order

/-!
# A vertex's counts in the consecutive triples
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open scoped Classical

def slots (G : ℕ → ℕ → Prop) (x i : ℕ) : Finset Color :=
  univ.filter (fun r => G x (3*i+r.val))

def offset (x : ℕ) : Color := ⟨x%3, Nat.mod_lt _ (by decide)⟩

theorem slot_eq (x : ℕ) : 3*(x/3) + (offset x).val = x := by
  exact Nat.div_add_mod x 3

theorem slot_lt {m : ℕ} (i : Fin m) (r : Color) : 3*i.val+r.val < 3*m := by
  have := r.isLt
  omega

theorem card_slots (G : ℕ → ℕ → Prop) (x i : ℕ) : (slots G x i).card ≤ 3 :=
  (card_le_univ _).trans (by simp [Color])

theorem off_not_mem {G : ℕ → ℕ → Prop} {m x : ℕ}
    (h : Tournament (range (3*m)) G) (hx : x < 3*m) : offset x ∉ slots G x (x/3) := by
  simp [slots, slot_eq, h.loopless _ (mem_range.mpr hx)]

theorem own_le {G : ℕ → ℕ → Prop} {m x : ℕ}
    (h : Tournament (range (3*m)) G) (hx : x < 3*m) : (slots G x (x/3)).card ≤ 2 := by
  have le : slots G x (x/3) ⊆ univ := subset_univ _
  have lt := card_lt_card ((ssubset_iff_of_subset le).mpr
    ⟨offset x, mem_univ _, off_not_mem h hx⟩)
  simp only [card_univ, Color, Fintype.card_fin] at lt
  omega

def other (G : ℕ → ℕ → Prop) (x i k : ℕ) : ℕ :=
  if i ≠ x/3 ∧ (slots G x i).card = k then 1 else 0

def freq (m : ℕ) (G : ℕ → ℕ → Prop) (x k : ℕ) : ℕ :=
  ∑ i : Fin m, other G x i.val k

theorem slot_size_sum (m : ℕ) (G : ℕ → ℕ → Prop) (x : ℕ) :
    deg (range (3*m)) G x = ∑ i : Fin m, (slots G x i.val).card := by
  unfold deg wins
  have h := sum_triples m (fun y => if G x y then (1:ℕ) else 0)
  simpa only [sum_boole, Nat.cast_id, slots] using h

theorem freq_sum {m x : ℕ} (G : ℕ → ℕ → Prop) (hx : x < 3*m) :
    1 + freq m G x 0 + freq m G x 1 + freq m G x 2 + freq m G x 3 = m := by
  let q : Fin m := ⟨x/3, by omega⟩
  have one : (1:ℕ) = ∑ i : Fin m, if i = q then 1 else 0 := by simp
  have total : m = ∑ _ : Fin m, (1:ℕ) := by simp
  unfold freq
  conv_lhs => lhs; lhs; lhs; lhs; rw [one]
  conv_rhs => rw [total]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have ht := card_slots G x i
  simp only [other, Fin.ext_iff, q]
  split_ifs <;> omega

theorem degree_freq {m x : ℕ} (G : ℕ → ℕ → Prop) (hx : x < 3*m) :
    deg (range (3*m)) G x =
      freq m G x 1 + 2 * freq m G x 2 + 3 * freq m G x 3 + (slots G x (x/3)).card := by
  let q : Fin m := ⟨x/3, by omega⟩
  have he : (slots G x (x/3)).card =
      ∑ i : Fin m, if i = q then (slots G x i).card else 0 := by
    rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [slot_size_sum, he]
  unfold freq
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have ht := card_slots G x i
  simp only [other, Fin.ext_iff, q]
  split_ifs <;> omega

namespace Rotation
abbrev Shifts (m : ℕ) := Fin m → Color

def coloring {m : ℕ} (s : Shifts m) (x : ℕ) : Color :=
  if hx : x < 3*m then paint (offset x) (s ⟨x/3, by omega⟩) else 0

theorem coloring_slot {m : ℕ} (s : Shifts m) (i : Fin m) (r : Color) :
    coloring s (3*i.val+r.val) = paint r (s i) := by
  unfold coloring
  rw [dite_eq_left (slot_lt i r)]
  have hr := r.isLt
  congr 1
  · apply Fin.ext
    simp only [offset]
    omega
  · congr 1
    apply Fin.ext
    simp only
    omega

theorem hits_blocks {m : ℕ} (G : ℕ → ℕ → Prop) (s : Shifts m) (x : ℕ) (j : Color) :
    hits (range (3*m)) G (coloring s) x j =
      ∑ i : Fin m, bit (slots G x i) (s i) j := by
  have h := sum_triples m (fun y => if G x y ∧ coloring s y = j then (1:ℕ) else 0)
  simp only [coloring_slot] at h
  unfold hits wins
  rw [filter_filter]
  simpa only [bit, slots, mem_filter, mem_univ, true_and, sum_boole, Nat.cast_id] using h

end Rotation
end MajorityTournament
