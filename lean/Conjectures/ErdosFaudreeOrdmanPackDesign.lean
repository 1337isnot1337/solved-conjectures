import Conjectures.ErdosFaudreeOrdmanPackTable
import Conjectures.ErdosFaudreeOrdmanMasks

namespace ErdosFaudreeOrdmanRectangle.Packing
open Finset Lift
noncomputable section
variable {q : ℕ}

/-- Each unordered triple is represented in all six orders. The third
position of a flag is outside the mask, the first two are inside. -/
def flag (i : Finset (Fin q)) (x y z : Fin q) : ℝ :=
  if x ∈ i ∧ y ∈ i ∧ x ≠ y ∧ z ∉ i then 1 else 0

def triple (i : Finset (Fin q)) (x y z : Fin q) : ℝ :=
  flag i x y z + flag i y z x + flag i z x y

def count3 (f : Fin q → Fin q → Fin q → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, f x y z

theorem count_rot (f : Fin q → Fin q → Fin q → ℝ) :
    count3 (fun x y z => f y z x) = count3 f := by
  unfold count3
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem count_add (f g : Fin q → Fin q → Fin q → ℝ) :
    count3 (fun x y z => f x y z + g x y z) = count3 f + count3 g := by
  simp only [count3, sum_add_distrib]

theorem same_outside (i j : Finset (Fin q)) :
    count3 (fun x y z => flag i x y z * flag j x y z) =
    ((i ∩ j).card : ℝ) * ↑((i ∩ j).card - 1) * ↑(q + (i ∩ j).card - (i.card + j.card)) := by
  let s := i ∩ j
  let t := univ \ (i ∪ j)
  have eq : ∀ x y z, flag i x y z * flag j x y z =
      if x ∈ s then (if y ∈ s.erase x then (if z ∈ t then (1:ℝ) else 0) else 0) else 0 := by
    intro x y z
    simp only [flag, s, t, mem_sdiff, mem_univ, mem_union, mem_inter, mem_erase]
    split_ifs <;> simp_all
  have ht : t.card = q + (i ∩ j).card - (i.card + j.card) := by
    rw [show t = univ \ (i ∪ j) from rfl, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
    have := card_inter_add_card_union i j
    omega
  simp only [count3, eq, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have ev : ∀ x ∈ s, (∑ _y ∈ s.erase x, ∑ _z ∈ t, (1:ℝ)) =
      ↑(s.card - 1) * (t.card:ℝ) := by
    intro x hx
    rw [sum_const, sum_const, card_erase_of_mem hx]
    simp
  rw [sum_congr rfl ev, sum_const, nsmul_eq_mul, ht, mul_assoc]

theorem different_outside (i j : Finset (Fin q)) :
    count3 (fun x y z => flag i x y z * flag j y z x) =
    ((i ∩ j).card : ℝ) * ↑(i.card - (i ∩ j).card) * ↑(j.card - (i ∩ j).card) := by
  have eq : ∀ x y z, flag i x y z * flag j y z x =
      if x ∈ i \ j then (if y ∈ i ∩ j then (if z ∈ j \ i then (1:ℝ) else 0) else 0) else 0 := by
    intro x y z
    simp only [flag, mem_sdiff, mem_inter]
    split_ifs <;> simp_all
  have hi : (i \ j).card = i.card - (i ∩ j).card := by
    have := card_sdiff_add_card_inter i j
    omega
  have hj : (j \ i).card = j.card - (i ∩ j).card := by
    rw [inter_comm]
    have := card_sdiff_add_card_inter j i
    omega
  simp only [count3, eq, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter,
    sum_const, nsmul_eq_mul, hi, hj]
  ring

def commonTriples (q a b d : ℕ) :=
  3 * d * (d - 1) * (q + d - (a + b)) + 6 * d * (a - d) * (b - d)

theorem triple_count (i j : Finset (Fin q)) :
    count3 (fun x y z => triple i x y z * triple j x y z) =
      ↑(commonTriples q i.card j.card (i ∩ j).card) := by
  have cyc (a : Finset (Fin q)) (x y z) : triple a y z x = triple a x y z := by
    unfold triple
    ring
  have rot := count_rot (fun x y z => flag i x y z * triple j x y z)
  have rot' := count_rot (fun x y z => flag i y z x * triple j x y z)
  simp only [cyc j] at rot rot'
  have first : count3 (fun x y z => triple i x y z * triple j x y z) =
      3 * count3 (fun x y z => flag i x y z * triple j x y z) := by
    conv_lhs =>
      arg 1
      ext x y z
      lhs
      unfold triple
    simp only [add_mul, count_add, rot', rot]
    ring
  have last : count3 (fun x y z => flag i x y z * flag j z x y) =
      count3 (fun x y z => flag j x y z * flag i y z x) := by
    rw [← count_rot (fun x y z => flag i x y z * flag j z x y)]
    simp only [mul_comm]
  rw [first]
  simp only [triple, mul_add, count_add, last, same_outside, different_outside]
  rw [inter_comm j i, commonTriples]
  push_cast
  ring

end
end ErdosFaudreeOrdmanRectangle.Packing
