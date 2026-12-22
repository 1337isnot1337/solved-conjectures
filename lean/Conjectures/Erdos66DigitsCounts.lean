module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsCounts.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsJoin

/-! Cyclic totals, free positions, and the two input states of a digit. -/

@[expose] public section

open Finset
namespace Erdos66.Digit

theorem mod_eq_two {q t u : ℕ} (hu : u < 2*q) (ht : t < q) :
    u % q = t ↔ u = t + q ∨ u = t := by
  by_cases h : u < q
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ u), Nat.mod_eq_of_lt (show u - q < q by omega)]
    omega

namespace Block

theorem extensionality {A B : Block} (hq : A.q = B.q)
    (hl : A.left = B.left) (hr : A.right = B.right) : A = B := by
  cases A
  cases B
  simp_all

def cyclic (A : Block) (t : ℕ) (h : Bool) := ∑ e, #(A.pairs t h e)

theorem cyclic_eq_card (A : Block) {t : ℕ} (ht : t < A.q) (h : Bool) :
    A.cyclic t h =
    #((A.left ×ˢ A.right).filter (fun p ↦ (p.1 + p.2 + h.toNat) % A.q = t)) := by
  have hp := A.pos
  have H : (A.left ×ˢ A.right).filter (fun p ↦ (p.1 + p.2 + h.toNat) % A.q = t) =
      A.pairs t h true ∪ A.pairs t h false := by
    ext p
    rw [mem_filter, mem_union, mem_pairs, mem_pairs, mem_product]
    by_cases hs : p.1 ∈ A.left ∧ p.2 ∈ A.right
    · have hx := A.left_lt _ hs.1
      have hy := A.right_lt _ hs.2
      have hh := bit_bound h
      rw [mod_eq_two (by omega) ht]
      simp [hs]
    · tauto
  have hd : Disjoint (A.pairs t h true) (A.pairs t h false) := by
    rw [disjoint_left]
    intro p h₁ h₂
    simp [mem_pairs] at h₁ h₂
    omega
  rw [H, card_union_of_disjoint hd, cyclic, Fintype.sum_bool]

/-- No loss of a carry state at zero. For a positive input bit and zero
target, the list at q - 1 is moved into the outgoing-one class. -/
theorem pairs_adjusted (A : Block) (t : ℕ) (h e : Bool) :
    A.pairs t h e =
      if h.toNat > t then
        if e then A.pairs (adjusted A.q t h) false false else ∅
      else A.pairs (adjusted A.q t h) false e := by
  have hq := A.pos
  have hh := bit_bound h
  by_cases hu : h.toNat > t
  · cases e <;> ext p <;> simp [hu, adjusted, mem_pairs] <;> omega
  · ext p
    simp only [ite_eq_right hu, adjusted, mem_pairs, Bool.toNat_false]
    apply and_congr_right
    intro _
    omega

theorem cyclic_adjusted (A : Block) (t : ℕ) (h : Bool) :
    A.cyclic t h = A.cyclic (adjusted A.q t h) false := by
  have hq := A.pos
  have hh := bit_bound h
  unfold cyclic
  rw [Fintype.sum_bool, Fintype.sum_bool, pairs_adjusted A t h true, pairs_adjusted A t h false]
  by_cases hu : h.toNat > t
  · have H : A.pairs (A.q - 1) false true = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨⟨hx, hy⟩, hs⟩ := mem_pairs.mp hp
      have hx' := A.left_lt _ hx
      have hy' := A.right_lt _ hy
      simp at hs
      omega
    simp [hu, adjusted, H]
  · simp only [ite_eq_right hu]

theorem cyclic_join (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) :
    (A.join B).cyclic (t + A.q*s) h =
      ∑ z : Bool, #(A.pairs t h z) * B.cyclic s z := by
  unfold cyclic
  simp_rw [card_join A B ht, mul_sum]
  rw [sum_comm]

/-- Exactly one opposite digit per supported free-side partner. -/
theorem cyclic_right_free (A : Block) (hR : A.right = range A.q) {t : ℕ}
    (ht : t < A.q) (h : Bool) : A.cyclic t h = #A.left := by
  rw [cyclic_eq_card A ht, hR]
  refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hp' he
    change x = x' at he
    subst x'
    simp only [mem_filter, mem_product, mem_range] at hp hp'
    have hx := A.left_lt _ hp.1.1
    have hh := bit_bound h
    have h₁ := (mod_eq_two (by omega) ht).mp hp.2
    have h₂ := (mod_eq_two (by omega) ht).mp hp'.2
    exact Prod.ext rfl (by omega)
  · intro x hx
    have hx' := A.left_lt _ hx
    obtain ⟨y, hy, e, he⟩ := free_exists hx' ht h
    refine ⟨(x,y), mem_filter.mpr ⟨mk_mem_product hx (mem_range.mpr hy), ?_⟩, rfl⟩
    exact he ▸ pack_mod ht e.toNat

def swap (A : Block) : Block where
  q := A.q
  pos := A.pos
  left := A.right
  right := A.left
  left_lt := A.right_lt
  right_lt := A.left_lt

theorem card_swap (A : Block) (t : ℕ) (h e : Bool) :
    #(A.swap.pairs t h e) = #(A.pairs t h e) := by
  refine card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨hx, hy⟩, hs⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨⟨hy, hx⟩, by rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2]; exact hs⟩
  · intro p hp
    obtain ⟨⟨hx, hy⟩, hs⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨⟨hy, hx⟩, by rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2]; exact hs⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

theorem cyclic_swap (A : Block) (t : ℕ) (h : Bool) :
    A.swap.cyclic t h = A.cyclic t h :=
  sum_congr rfl fun e _ ↦ A.card_swap t h e

theorem cyclic_left_free (A : Block) (hL : A.left = range A.q) {t : ℕ}
    (ht : t < A.q) (h : Bool) : A.cyclic t h = #A.right := by
  rw [← cyclic_swap]
  exact A.swap.cyclic_right_free hL ht h

end Block
end Erdos66.Digit
