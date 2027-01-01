import HookPathGaps

/-! # The disjoint-path bound inside the two cuts -/

namespace HookAudit.Gaps
open Finset

variable {G : Finset ℕ} {p M e f r s h : ℕ} {H : ℕ × ℕ → ℕ}

structure PathGrid (r s M : ℕ) (H : ℕ × ℕ → ℕ) : Prop where
  bounds : ∀ x ∈ box r s, 1 ≤ H x ∧ H x ≤ M
  inc : ∀ x ∈ box r s, ∀ y ∈ box r s, x.1 ≤ y.1 → x.2 ≤ y.2 → x ≠ y → H x < H y

theorem rim_distinct (grid : PathGrid r s M H) (hr : h < r) (hs : h < s) :
    Set.InjOn H ↑(rim r s h) := by
  intro x hx y hy eq
  by_contra ne
  have bx := rim_sub hr hs hx
  have by' := rim_sub hr hs hy
  have a := (on_rim hr hs).mp hx
  have b := (on_rim hr hs).mp hy
  have comp : x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∨ y.1 ≤ x.1 ∧ y.2 ≤ x.2 := by omega
  rcases comp with c|c
  · exact (grid.inc _ bx _ by' c.1 c.2 ne).ne eq
  exact (grid.inc _ by' _ bx c.1 c.2 (Ne.symm ne)).ne eq.symm

def marked (G : Finset ℕ) (H : ℕ × ℕ → ℕ) (U : Finset (ℕ × ℕ)) :=
  U.filter fun x => H x ∈ G

theorem rim_hits (sem : Closed G) (mem : p ∈ G) (grid : PathGrid r s M H)
    (hr : h < r) (hs : h < s)
    (A : M + 2*(e+f) + 3 ≤ 2*(r+s))
    (B : 2*(M+e+f+2) ≤ p+2*(r+s)) :
    e+f+1 ≤ (marked G H (rim r s h)).card + 2*h := by
  let U := (rim r s h).filter fun x => H x ∉ G
  have sub : U.image H ⊆ Icc 1 M \ G := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨k,z⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_Icc.mpr (grid.bounds _ (rim_sub hr hs k)),z⟩
  have inj : Set.InjOn H ↑U := (rim_distinct grid hr hs).mono (filter_subset _ _)
  have t := card_le_card sub
  rw [card_image_of_injOn inj] at t
  have c : (marked G H (rim r s h)).card + U.card = (rim r s h).card :=
    card_filter_add_card_filter_not (s := rim r s h) (fun x => H x ∈ G)
  have l := rim_length hr hs
  have cap := gap_cap sem mem M
  omega

theorem path_hits (sem : Closed G) (mem : p ∈ G) (grid : PathGrid r s M H)
    (hr : f < r) (hs : e < s)
    (A : M + 2*(e+f) + 3 ≤ 2*(r+s))
    (B : 2*(M+e+f+2) ≤ p+2*(r+s)) :
    (e+1)*(f+1) ≤ (marked G H (box r s)).card := by
  let n := min e f + 1
  let parts := fun h => marked G H (rim r s h)
  have dis : (↑(range n) : Set ℕ).PairwiseDisjoint parts := by
    intro i hi j hj ne
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    unfold n at a b
    have rim' : Disjoint (rim r s i) (rim r s j) := by
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact rim_disjoint lt (by omega) (by omega)
      exact (rim_disjoint lt (by omega) (by omega)).symm
    exact rim'.mono (filter_subset _ _) (filter_subset _ _)
  have sub : (range n).biUnion parts ⊆ marked G H (box r s) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    have a := mem_range.mp hi
    unfold n at a
    obtain ⟨h,u⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨rim_sub (by omega) (by omega) h,u⟩
  have budget := card_le_card sub
  rw [card_biUnion dis] at budget
  have count : ∑ _i ∈ range n, (e+f+1) ≤ ∑ i ∈ range n, ((parts i).card + i*2) := by
    apply sum_le_sum
    intro i hi
    have a := mem_range.mp hi
    unfold n at a
    rw [mul_comm i]
    exact rim_hits sem mem grid (by omega) (by omega) A B
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← sum_mul,sum_range_id_mul_two] at count
  have key : n*(e+f+1) = (e+1)*(f+1) + n*(n-1) := by
    unfold n
    rw [Nat.add_sub_cancel]
    rcases le_total e f with h|h
    · rw [min_eq_left h]; ring
    rw [min_eq_right h]; ring
  rw [key] at count
  exact (Nat.le_of_add_le_add_right count).trans budget

end HookAudit.Gaps
