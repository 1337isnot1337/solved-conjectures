import WildNearPressure
import WildNearCentral

/-!
# Almost complete cuts in a tight neighbourhood

At 23 or 24 neighbours the square budget rules out the four
possible dense cuts. For 11 against 11 with at most two missing
edges, the budget for fourth arrivals forces a common point.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {B L : Finset C}

/-- Sizes and maximum losses used in the neighbourhood argument. -/
def Dense (i j d : ℕ) : Prop :=
  (i = 11 ∧ j = 11 ∧ d ≤ 2) ∨
  (i = 11 ∧ j = 12 ∧ d ≤ 3) ∨ (i = 10 ∧ j = 13 ∧ d ≤ 1) ∨
  (i = 12 ∧ j = 12 ∧ d ≤ 1) ∨ (i = 11 ∧ j = 13 ∧ d = 0)

private theorem cut (i j r s : ℕ) (bi : 10 ≤ i) (lj : 11 ≤ j)
    (br : r ≤ i) (ls : s ≤ j) (u : (i-r)*(s-6) ≤ 3) (v : (j-s)*(r-6) ≤ 3) :
    (r = i ∧ s = j) ∨ (r ≤ 6 ∧ s ≤ 6) := by
  by_cases eq : r = i
  · left
    have := (Nat.mul_le_mul_left (j-s) (show 4 ≤ r-6 by omega)).trans v
    omega
  have a₁ := (Nat.mul_le_mul_right (s-6) (show 1 ≤ i-r by omega)).trans u
  have a₂ := (Nat.mul_le_mul_right (r-6) (show 2 ≤ j-s by omega)).trans v
  have a₃ := (Nat.mul_le_mul_right (s-6) (show 3 ≤ i-r by omega)).trans u
  have a₄ := (Nat.mul_le_mul_right (r-6) (show 4 ≤ j-s by omega)).trans v
  have a₅ := (Nat.mul_le_mul_right (s-6) (show 4 ≤ i-r by omega)).trans u
  omega

private theorem scalar_cost (r s : ℕ) (br : r ≤ 6) (ls : s ≤ 6) :
    20*(r*s) ≤ 12*((11-r)*(s-3)+(11-s)*(r-3)) + 30*(r+s) := by
  have small : ∀ i j : Fin 7, 20*(i.val*j.val) ≤
      12*((11-i.val)*(j.val-3)+(11-j.val)*(i.val-3)) + 30*(i.val+j.val) := by decide +kernel
  exact small ⟨r,by omega⟩ ⟨s,by omega⟩

private theorem pressure (nv : Fintype.card V = 34) (u : Close F a B)
    (v : Close F a L) (bi : B.card = 11) (lj : L.card = 11)
    (cap : ∀ y, load F a B y ≤ 6 ∧ load F a L y ≤ 6) :
    20 * overlap F a B L ≤ 12 * (extra F a B L + extra F a L B) + 3960 := by
  have h := sum_le_sum (s := univ) fun y _ => scalar_cost _ _ (cap y).1 (cap y).2
  simp only [sum_add_distrib,← mul_sum,load_total nv u,load_total nv v,bi,lj] at h
  unfold overlap extra
  rw [bi,lj]
  exact h

theorem dense_neighbours (nv : Fintype.card V = 34)
    (u : Close F a B) (v : Close F a L) (sep : Disjoint B L)
    (shape : Dense B.card L.card (loss F B L)) :
    B.card = 11 ∧ L.card = 11 ∧ Central F a (B ∪ L) := by
  have cf := close_union u v
  have sz := card_union_of_disjoint sep
  have cost := square_cost nv u v sep
  have count := loss_eq F B L
  unfold Dense at shape
  by_cases mid : Central F a (B ∪ L)
  · have p := central_bound nv cf sep mid
    change overlap F a B L ≤ _ at p
    refine ⟨?_,?_,mid⟩ <;>
      rcases shape with ⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩ <;>
      rw [i,j] at p sz count <;> omega
  have cap (y) : load F a B y ≤ 6 ∧ load F a L y ≤ 6 := by
    have h := high nv v u sep.symm y
    rw [loss_symm] at h
    have test := cut _ _ _ _ (by omega : 10 ≤ B.card) (by omega : 11 ≤ L.card)
      (load_le F a B y) (load_le F a L y) ((high nv u v sep y).trans (by omega))
      (h.trans (by omega))
    apply test.resolve_left
    rintro ⟨r,s⟩
    exact mid ⟨y,card_filter_eq_iff.mp (show load F a (B ∪ L) y = (B ∪ L).card by
      rw [load_union F a sep,r,s,sz])⟩
  have q := overlap_bound nv cf sep (by omega) (by omega) (fun y => by
    rw [load_union F a sep]
    have := cap y
    omega)
  have eleven : B.card = 11 ∧ L.card = 11 ∧ loss F B L ≤ 2 := by
    rcases shape with h|⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩
    · exact h
    all_goals
      rw [sz,i,j] at q
      rw [i,j] at count
      norm_num [ceiling] at q
      omega
  obtain ⟨i,j,l⟩ := eleven
  have A := extra_bound nv u v sep (fun y => (cap y).1)
  have D := extra_bound nv v u sep.symm (fun y => (cap y).2)
  rw [loss_symm] at D
  have rev := square_cost nv v u sep.symm
  rw [across_symm,overlap_symm] at rev
  have P := pressure nv u v i j cap
  rw [i,j] at count
  rw [sz,i,j] at q
  norm_num [ceiling] at q
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
