import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! # The link with both a four-clique and a triangle as components

Five vertices remain. On a nonedge in this remainder, at most three
vertices can belong to the union of the two neighbourhoods. -/

namespace WildThree
open Finset

variable {V : Type*} [DecidableEq V]

/-- The deficit of the two endpoints and their number of common
neighbours sum to at least three on each ordered nonedge. -/
private theorem five_bound (R : Finset V) (N : V → Finset V) (size : R.card = 5)
    (sub : ∀ c ∈ R, N c ⊆ R) (off : ∀ c ∈ R, c ∉ N c)
    (sym : ∀ c ∈ R, ∀ d ∈ R, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ R, (N c).card ≤ 3) :
    15 + 17 * (∑ c ∈ R, (3 - (N c).card)) ≤
      2 * (∑ c ∈ R, (3 - (N c).card) * (8 + (3 - (N c).card))) +
      (∑ c ∈ R, ∑ d ∈ R, if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0) := by
  let δ (c : V) := 3 - (N c).card
  let f (c d : V) := if c ≠ d ∧ d ∉ N c then δ c else 0
  let g (c d : V) := if c ≠ d ∧ d ∉ N c then 3 else 0
  let w (c d : V) := if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0
  have share (c) (hc : c ∈ R) (d) (hd : d ∈ R) : g c d ≤ f c d + f d c + w c d := by
    simp only [g, f, w, ne_comm (a := d) (b := c), ← sym c hc d hd]
    split
    · next h =>
        obtain ⟨ne, miss⟩ := h
        have avoids : N c ∪ N d ⊆ R \ {c,d} := by
          intro x hx
          refine mem_sdiff.mpr ⟨union_subset (sub c hc) (sub d hd) hx, ?_⟩
          simp only [mem_insert, mem_singleton]
          rintro (rfl | rfl)
          · exact (mem_union.mp hx).elim (off _ hc) (fun h => miss ((sym _ hc _ hd).mpr h))
          · exact (mem_union.mp hx).elim miss (off _ hd)
        have pair : ({c,d} : Finset V) ⊆ R := by simp [insert_subset_iff, hc, hd]
        have bound := card_le_card avoids
        rw [card_sdiff_of_subset pair, size, card_pair ne] at bound
        have := card_union_add_card_inter (N c) (N d)
        unfold δ
        omega
    · exact Nat.zero_le _
  have row (c : V) (hc : c ∈ R) :
      (R.filter fun d => c ≠ d ∧ d ∉ N c).card = 1 + δ c := by
    have eq : (R.filter fun d => c ≠ d ∧ d ∉ N c) = R \ insert c (N c) := by
      ext d
      simp [ne_comm (a := c) (b := d)]
    rw [eq, card_sdiff_of_subset (insert_subset_iff.mpr ⟨hc, sub c hc⟩),
      size, card_insert_of_notMem (off c hc)]
    have := deg c hc
    unfold δ
    omega
  have cost (c) (hc : c ∈ R) : (∑ d ∈ R, f c d) + 7 * δ c = δ c * (8 + δ c) := by
    unfold f
    rw [← sum_filter, sum_const_nat (m := δ c) (fun _ _ => rfl), row c hc,
      ← Nat.add_mul, show 1 + δ c + 7 = 8 + δ c by omega, Nat.mul_comm]
  have count (c) (hc : c ∈ R) : (∑ d ∈ R, g c d) = 3 + 3 * δ c := by
    unfold g
    rw [← sum_filter, sum_const_nat (m := 3) (fun _ _ => rfl), row c hc,
      Nat.add_mul, Nat.one_mul, Nat.mul_comm (δ c)]
  have total := sum_le_sum (s := R) fun c hc => sum_le_sum (s := R) (share c hc)
  have flip : (∑ c ∈ R, ∑ d ∈ R, f d c) = ∑ c ∈ R, ∑ d ∈ R, f c d := sum_comm
  have weights := sum_congr (s₁ := R) rfl cost
  rw [sum_add_distrib, show (∑ c ∈ R, 7 * δ c) = 7 * ∑ c ∈ R, δ c from sum_nsmul R 7 δ]
    at weights
  rw [sum_congr rfl count, sum_add_distrib, sum_const_nat (m := 3) (fun _ _ => rfl),
    size, show (∑ c ∈ R, 3 * δ c) = 3 * ∑ c ∈ R, δ c from sum_nsmul R 3 δ] at total
  simp only [sum_add_distrib, flip] at total
  change 15 + 17 * (∑ c ∈ R, δ c) ≤
    2 * (∑ c ∈ R, δ c * (8 + δ c)) + (∑ c ∈ R, ∑ d ∈ R, w c d)
  omega

/-- Remove the two complete components. The triangle uses three units of
deficit, leaving at most three on the five remaining vertices. -/
theorem rainbow_blocks (S : Finset V) (N : V → Finset V)
    (size : S.card = 12) (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (small : (∑ c ∈ S, (3 - (N c).card)) ≤ 6)
    (four : ∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ ∀ a ∈ K, insert a (N a) = K)
    (three : ∃ K : Finset V, K ⊆ S ∧ K.card = 3 ∧ ∀ a ∈ K, insert a (N a) = K) :
    20 * (∑ c ∈ S, (3 - (N c).card)) ≤
      2 * (∑ c ∈ S, (3 - (N c).card) * (8 + (3 - (N c).card))) +
      (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0) := by
  obtain ⟨A, sa, ca, fa⟩ := four
  obtain ⟨B, sb, cb, fb⟩ := three
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun x ha hb => ?_
    have eq := (fa x ha).symm.trans (fb x hb)
    rw [eq, cb] at ca
    contradiction
  let R := S \ (A ∪ B)
  have sr : R ⊆ S := sdiff_subset
  have nr : R.card = 5 := by
    dsimp only [R]
    rw [card_sdiff_of_subset (union_subset sa sb), size, card_union_of_disjoint dis, ca, cb]
  have closed (x) (hx : x ∈ R) : N x ⊆ R := by
    intro y hy
    have ys := sub x (sr hx) hy
    have xy := (sym x (sr hx) y ys).mp hy
    refine mem_sdiff.mpr ⟨ys, fun h => (mem_sdiff.mp hx).2 ?_⟩
    have mem : x ∈ insert y (N y) := mem_insert_of_mem xy
    rcases mem_union.mp h with ha | hb
    · rw [fa y ha] at mem
      exact mem_union_left _ mem
    · rw [fb y hb] at mem
      exact mem_union_right _ mem
  have bound := five_bound R N nr closed (fun c hc => off c (sr hc))
    (fun c hc d hd => sym c (sr hc) d (sr hd)) (fun c hc => deg c (sr hc))
  have partition (f : ℕ → ℕ) :
      (∑ c ∈ S, f (3 - (N c).card)) =
        (∑ c ∈ R, f (3 - (N c).card)) + (4 * f 0 + 3 * f 1) := by
    have zero (x) (hx : x ∈ A) : f (3 - (N x).card) = f 0 := by
      have h := congrArg Finset.card (fa x hx)
      rw [card_insert_of_notMem (off x (sa hx)), ca] at h
      rw [show 3 - (N x).card = 0 by omega]
    have one (x) (hx : x ∈ B) : f (3 - (N x).card) = f 1 := by
      have h := congrArg Finset.card (fb x hx)
      rw [card_insert_of_notMem (off x (sb hx)), cb] at h
      rw [show 3 - (N x).card = 1 by omega]
    rw [← sum_sdiff (union_subset sa sb), sum_union dis, sum_const_nat zero,
      sum_const_nat one, ca, cb]
  let w (c d : V) := if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0
  have mono : (∑ c ∈ R, ∑ d ∈ R, w c d) ≤ ∑ c ∈ S, ∑ d ∈ S, w c d := by
    refine le_trans ?_ (sum_le_sum_of_subset sr)
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset sr
  have mass := partition (fun x => x)
  have weights := partition (fun x => x * (8 + x))
  unfold w at mono
  omega

end WildThree
