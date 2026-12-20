import Conjectures.CliqueFreePackingPriceTests

/-!
# Triangles with an expensive support price

Count ordered triangles. At a bad vertex the support price pays
for its own price and the prices of its neighbors, using the
drop inequality. We allow repeated payment when two or three
corners are bad.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I B : Type} {H : SimpleGraph I} {w x y : I → ℝ} {part : I → B}
    {A Λ : ℝ} {i j k : I}

def Good (w x y : I → ℝ) (i : I) := y i < x i*w i

def Tri (H : SimpleGraph I) (i j k : I) := H.Adj i j ∧ H.Adj i k ∧ H.Adj j k

def term (H : SimpleGraph I) (w : I → ℝ) (i j k : I) :=
  if Tri H i j k then w i*w j*w k else 0

def kept (H : SimpleGraph I) (w x y : I → ℝ) (i j k : I) :=
  if Good w x y i ∧ Good w x y j ∧ Good w x y k then x i*term H w i j k else 0

def bill (H : SimpleGraph I) (w x y : I → ℝ) (i j k : I) :=
  if Good w x y i then 0 else (x i+x j)*term H w i j k

theorem term_nonneg (hw : ∀ i, 0 < w i) (H : SimpleGraph I) (i j k : I) :
    0 ≤ term H w i j k := by
  have := hw i
  have := hw j
  have := hw k
  unfold term
  split <;> positivity

theorem term_swap (H : SimpleGraph I) (w : I → ℝ) (i j k : I) :
    term H w i j k = term H w j i k := by
  have eq : Tri H i j k ↔ Tri H j i k :=
    ⟨fun h => ⟨h.1.symm,h.2.2,h.2.1⟩,fun h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  simp only [term,eq,mul_comm (w i) (w j)]

theorem term_flip (H : SimpleGraph I) (w : I → ℝ) (i j k : I) :
    term H w i j k = term H w i k j := by
  have eq : Tri H i j k ↔ Tri H i k j :=
    ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  simp only [term,eq,mul_right_comm (w i) (w j) (w k)]

theorem bill_nonneg (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) (H : SimpleGraph I)
    (y : I → ℝ) (i j k : I) : 0 ≤ bill H w x y i j k := by
  unfold bill
  split
  · exact le_rfl
  exact mul_nonneg (add_nonneg (hx i) (hx j)) (term_nonneg hw _ _ _ _)

theorem term_bill (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) (H : SimpleGraph I)
    (y : I → ℝ) (i j k : I) :
    x i*term H w i j k ≤ kept H w x y i j k +
      bill H w x y i j k + bill H w x y j i k + bill H w x y k i j := by
  have n := term_nonneg hw H i j k
  have a := bill_nonneg hw hx H y i j k
  have b := bill_nonneg hw hx H y j i k
  have c := bill_nonneg hw hx H y k i j
  by_cases hi : Good w x y i
  · by_cases hj : Good w x y j
    · by_cases hk : Good w x y k
      · rw [kept,ite_eq_left ⟨hi,hj,hk⟩]
        linarith only [a,b,c]
      simp only [kept,hk,and_false,ite_false,zero_add]
      have eq : bill H w x y k i j = (x k+x i)*term H w k i j := ite_eq_right hk
      rw [eq,term_swap H w k,term_flip H w i k]
      linarith only [a,b,mul_nonneg (hx k) n]
    simp only [kept,hj,false_and,and_false,ite_false,zero_add]
    have eq : bill H w x y j i k = (x j+x i)*term H w j i k := ite_eq_right hj
    rw [eq,term_swap H w j]
    linarith only [a,c,mul_nonneg (hx j) n]
  simp only [kept,hi,false_and,ite_false,zero_add]
  have eq : bill H w x y i j k = (x i+x j)*term H w i j k := ite_eq_right hi
  rw [eq]
  linarith only [b,c,mul_nonneg (hx j) n]

variable [Fintype I]

theorem term_sum (H : SimpleGraph I) (w : I → ℝ) (i j : I) :
    (∑ k, term H w i j k) =
      if H.Adj i j then w i*w j*common (neighbors H) w i j else 0 := by
  by_cases e : H.Adj i j
  · have eq : neighbors H i ∩ neighbors H j = univ.filter (fun k => H.Adj i k ∧ H.Adj j k) := by
      ext k
      simp [adjacent]
    rw [ite_eq_left e,common,eq,sum_filter,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [term,Tri,e,true_and,mul_ite,mul_zero]
  simp [term,Tri,e]

theorem ordered_sum (H : SimpleGraph I) (w : I → ℝ) (i : I) :
    (∑ j, ∑ k, term H w i j k) = triangles (neighbors H) w i := by
  simp only [term_sum]
  rw [← sum_filter,triangles,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq I]

theorem Valid.local_mass (valid : Valid H part w A Λ x y) (ha : 0 ≤ A) (i : I)
    (hi : w i ≤ 1) : ∑ j ∈ neighbors H i, (x i+x j)*w i*w j ≤ Λ*x i*w i+y i := by
  have d := valid.drop ha i hi
  have eq : (∑ j ∈ neighbors H i, (x i+x j)*w i*w j) =
      x i*w i*load (neighbors H) w i + w i*(∑ j ∈ neighbors H i, x j*w j) := by
    rw [load,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  linarith only [d]

omit [DecidableEq I] in
theorem common_le (hw : ∀ i, 0 ≤ w i) (H : SimpleGraph I) (i j : I) :
    common (neighbors H) w i j ≤ load (neighbors H) w i :=
  sum_le_sum_of_subset_of_nonneg inter_subset_left (fun k _ _ => hw k)

theorem Valid.bill_bound (valid : Valid H part w A Λ x y) (ha : 0 ≤ A) (hl : 1 ≤ Λ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (load_le : ∀ i, load (neighbors H) w i ≤ Λ) (i : I) :
    ∑ j, ∑ k, bill H w x y i j k ≤ 2*Λ^2*y i := by
  have h0 : 0 ≤ Λ := by linarith
  by_cases good : Good w x y i
  · simp only [bill,ite_eq_left good,sum_const_zero]
    exact mul_nonneg (by positivity) (hy i)
  have e : (∑ j, ∑ k, bill H w x y i j k) =
      ∑ j ∈ neighbors H i, (x i+x j)*w i*w j*common (neighbors H) w i j := by
    simp only [bill,ite_eq_right good,← mul_sum,term_sum]
    have eq (f : I → ℝ) : (∑ j ∈ neighbors H i, f j) =
        ∑ j, if H.Adj i j then f j else 0 := sum_filter _ _
    rw [eq]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  rw [e]
  have small (j : I) : common (neighbors H) w i j ≤ Λ :=
    (common_le (fun k => (hw k).1.le) H i j).trans (load_le i)
  refine le_trans (b:=(∑ j ∈ neighbors H i, (x i+x j)*w i*w j)*Λ) ?_ ?_
  · rw [sum_mul]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (small j) ?_
    exact mul_nonneg (mul_nonneg (add_nonneg (hx i) (hx j)) (hw i).1.le) (hw j).1.le
  have p := valid.local_mass ha i (hw i).2
  have low : x i*w i ≤ y i := le_of_not_gt good
  have cost : ∑ j ∈ neighbors H i, (x i+x j)*w i*w j ≤ 2*Λ*y i := by
    linarith only [p,mul_le_mul_of_nonneg_left low h0,mul_le_mul_of_nonneg_right hl (hy i)]
  linarith only [mul_le_mul_of_nonneg_right cost h0]

theorem Valid.bad_triangles (valid : Valid H part w A Λ x y) (ha : 0 ≤ A) (hl : 1 ≤ Λ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (load_le : ∀ i, load (neighbors H) w i ≤ Λ) :
    ∑ i, x i*triangles (neighbors H) w i ≤
      (∑ i, ∑ j, ∑ k, kept H w x y i j k) + 6*Λ^2*(∑ i, y i) := by
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun k _ => term_bill (fun i => (hw i).1) hx H y i j k
  have b := sum_le_sum (s:=univ) fun i _ => valid.bill_bound ha hl hw hx hy load_le i
  have swap : (∑ i, ∑ j, ∑ k, bill H w x y j i k) =
      ∑ i, ∑ j, ∑ k, bill H w x y i j k := sum_comm
  have rotate : (∑ i, ∑ j, ∑ k, bill H w x y k i j) =
      ∑ i, ∑ j, ∑ k, bill H w x y j i k :=
    sum_congr rfl fun _ _ => sum_comm
  simp only [sum_add_distrib,← mul_sum,ordered_sum,rotate,swap] at h
  rw [← mul_sum] at b
  linarith only [h,b]

end Dual

end
end CliqueFreePacking.Drift
