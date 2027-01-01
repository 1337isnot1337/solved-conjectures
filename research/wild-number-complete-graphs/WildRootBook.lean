import WildFourDefs

/-!
# A special case of the book bound

Edwards and, independently, Khadžiivanov and Nikiforov proved that
a graph on n vertices with more than n²/4 edges has an edge in at
least n/6 triangles. Here is a direct count for n=33 with at most
four common neighbours per edge. Sum over ordered pairs throughout.
-/

namespace WildFour.RootBook
open Finset
variable {C : Type*} [Fintype C] [DecidableEq C] (N : C → Finset C)

def deg (x : C) : ℤ := (N x).card
def delta (x y : C) : ℤ := deg N x + deg N y - 33

omit [DecidableEq C] in
private theorem rotate (f : C → C → C → ℤ) :
    (∑ x, ∑ y, ∑ z, f y z x) = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem three (sz : Fintype.card C = 33) (x y z : C)
    (xy : (N x ∩ N y).card ≤ 4) (yz : (N y ∩ N z).card ≤ 4)
    (zx : (N z ∩ N x).card ≤ 4) :
    delta N x y + delta N y z + delta N z x + 9 ≤ 0 := by
  have u := card_union_add_card_inter (N x) (N y)
  have t := card_union_add_card_inter (N x ∪ N y) (N z)
  have b := card_le_univ (N x ∪ N y ∪ N z)
  have a := card_union_le (N x ∩ N z) (N y ∩ N z)
  rw [union_inter_distrib_right] at t
  rw [inter_comm] at zx
  unfold delta deg
  omega

def triangle (x y z : C) : ℤ :=
  if y ∈ N x ∧ z ∈ N y ∧ x ∈ N z then delta N x y + 3 else 0

variable (sym : ∀ x y, y ∈ N x ↔ x ∈ N y) (sz : Fintype.card C = 33)
    (book : ∀ x y, y ∈ N x → (N x ∩ N y).card ≤ 4)

include sz book in
private theorem triangles : ∑ x, ∑ y, ∑ z, triangle N x y z ≤ 0 := by
  have le (x y z : C) :
      triangle N x y z + triangle N y z x + triangle N z x y ≤ 0 := by
    by_cases T : y ∈ N x ∧ z ∈ N y ∧ x ∈ N z
    · obtain ⟨a,b,c⟩ := T
      simp only [triangle,a,b,c,and_self,ite_true]
      have := three N sz x y z (book _ _ a) (book _ _ b) (book _ _ c)
      omega
    · have e : ¬(z ∈ N y ∧ x ∈ N z ∧ y ∈ N x) := fun ⟨a,b,c⟩ => T ⟨c,a,b⟩
      have f : ¬(x ∈ N z ∧ y ∈ N x ∧ z ∈ N y) := fun ⟨a,b,c⟩ => T ⟨b,c,a⟩
      simp [triangle,T,e,f]
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    sum_le_sum (s := univ) fun z _ => le x y z
  simp only [sum_add_distrib,sum_const_zero] at h
  have a := rotate (triangle N)
  have b := rotate (fun x y z => triangle N y z x)
  omega

include sym sz book in
private theorem per_edge (x y : C) :
    4 * (if y ∈ N x then delta N x y else 0) ≤ ∑ z, triangle N x y z := by
  by_cases a : y ∈ N x
  · have eq : (∑ z, triangle N x y z) = ((N x ∩ N y).card : ℤ)*(delta N x y + 3) := by
      have each (z) : triangle N x y z =
          if z ∈ N x ∩ N y then delta N x y + 3 else 0 := by
        simp [triangle,a,sym z x,and_comm]
      simp_rw [each]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rw [eq,ite_eq_left a]
    have h := card_union_add_card_inter (N x) (N y)
    have b := card_le_univ (N x ∪ N y)
    have c := book x y a
    generalize hc : ((N x ∩ N y).card : ℤ) = k
    have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    unfold delta deg
    rcases e with rfl|rfl|rfl|rfl|rfl <;> omega
  · simp [a,triangle]

include sym sz book in
private theorem pairs :
    (∑ x, ∑ y, if y ∈ N x then delta N x y else 0) ≤ 0 := by
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    per_edge N sym sz book x y
  simp only [← mul_sum] at h
  have := triangles N sz book
  omega

include sym sz book in
theorem bound : (∑ x, (N x).card) ≤ 544 := by
  have h := pairs N sym sz book
  have eq : (∑ x, ∑ y, if y ∈ N x then deg N y else 0) =
      ∑ x, ∑ y, if y ∈ N x then deg N x else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (sym x y) rfl rfl
  have split (x y : C) : (if y ∈ N x then delta N x y else 0) =
      (if y ∈ N x then deg N x else 0) + (if y ∈ N x then deg N y else 0)
        - (if y ∈ N x then 33 else 0) := by
    by_cases a : y ∈ N x <;> simp [a,delta]
  simp only [split,sum_sub_distrib,sum_add_distrib,eq] at h
  rw [← sum_add_distrib,← sum_sub_distrib] at h
  have row (x) : 33 * deg N x - 544 ≤
      (∑ y, if y ∈ N x then deg N x else 0) + (∑ y, if y ∈ N x then deg N x else 0)
      - (∑ y, if y ∈ N x then (33:ℤ) else 0) := by
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,deg]
    let d := ((N x).card : ℤ)
    have t : 0 ≤ (d-16)*(d-17) := by
      by_cases u : d ≤ 16
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    dsimp only [d] at t
    linarith
  have w := le_trans (sum_le_sum (s := univ) fun x _ => row x) h
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,sz,nsmul_eq_mul] at w
  simp only [deg,← Nat.cast_sum] at w
  omega

end WildFour.RootBook
