import Conjectures.CliqueFreePackingCrossCost

/-!
# Cross estimate on overlapping sets

A fair coloring retains one quarter of each ordered edge in
expectation. This step lets us use the disjoint estimate even
after projecting a graph in which vertices have been split.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Sparse

variable {I : Type} [Fintype I] {H F : SimpleGraph I} {S D : Finset I} {q : I → ℝ}
    {h η M : ℝ} {r : ℕ} {P : Price I}

private theorem selected (i : I) (v : ℝ) :
    mean splitLaw (fun χ => if χ i = false then v else 0) = v/2 := by
  have hi := quiet_mean (fun _ : I => (1/2 : ℝ)) (U:={i}) (N:=∅) (by simp) v
  simp [quiet,idleMass] at hi
  unfold splitLaw
  rw [one_div,hi]
  ring

private theorem quarter {i j : I} (hne : i ≠ j) (v : ℝ) :
    mean splitLaw (fun χ => if χ i = false then (if χ j = true then v else 0) else 0) =
      v/4 := by
  have hi := selected i v
  have hij := quiet_mean (fun _ : I => (1/2 : ℝ)) (U:={i}) (N:={j}) (by simp [hne]) v
  simp [mean,quiet,idleMass] at hij
  have eq (χ : I → Bool) :
      (if χ i = false then (if χ j = true then v else 0) else 0) =
        (if χ i = false then v else 0) - (if χ i = false ∧ χ j = false then v else 0) := by
    cases χ i <;> cases χ j <;> simp
  simp only [mean,eq,mul_sub,sum_sub_distrib]
  unfold mean at hi
  rw [hi]
  unfold splitLaw
  simp only [one_div,mul_ite_zero]
  rw [hij]
  ring

def left (S : Finset I) (χ : I → Bool) := S.filter fun i => χ i = false
def right (S : Finset I) (χ : I → Bool) := S.filter fun i => χ i = true

theorem half_weight (q : I → ℝ) (S : Finset I) :
    mean splitLaw (fun χ => ∑ i ∈ left S χ, q i) = (∑ i ∈ S, q i)/2 := by
  simp only [mean,left,sum_filter,mul_sum]
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun i _ => selected i _

theorem quarter_cross (F : SimpleGraph I) (q : I → ℝ) (S D : Finset I) :
    mean splitLaw (fun χ => cross F q (left S χ) (right D χ)) = cross F q S D/4 := by
  simp only [cross,mean,left,sum_filter,mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  have eq (χ : I → Bool) : (if χ i = false then row F q (right D χ) i else 0) =
      ∑ j ∈ D, if χ i = false then
        (if χ j = true then (if F.Adj i j then q i*q j else 0) else 0) else 0 := by
    cases χ i <;> simp [row,right,sum_filter]
  simp only [eq,mul_sum]
  rw [sum_comm,row,sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases adj : F.Adj i j
  · exact quarter adj.ne _
  simp [adj]

theorem cross_estimate (free : FreeOn H S (r+2)) (hq : ∀ i ∈ S ∪ D, 0 < q i)
    (hh : 32 ≤ h) (he : 0 ≤ η) (he' : η ≤ 2)
    (hs : ∑ i ∈ S, q i ≤ exp h) (hd : ∑ i ∈ D, q i ≤ exp h)
    (cap : ∀ i ∈ S, P.capped q η i) (cap' : ∀ i ∈ D, P.capped q 2 i)
    (up : ∀ i ∈ S ∪ D, ∀ j ∈ S ∪ D, P.between H F q i j)
    (lim : exp (factor r*h) ≤ M) (test : P.tested (S ∪ D) M) :
    cross F q S D ≤ 2*factor r*η*h*(∑ i ∈ S, q i) + exp (-3*h) := by
  have small (χ : I → Bool) :
      cross F q (left S χ) (right D χ) ≤
        factor r*η*h*(∑ i ∈ left S χ, q i) + exp (-3*h)/4 := by
    have dis : Disjoint (left S χ) (right D χ) := by
      apply disjoint_left.mpr
      intro i hi hj
      exact Bool.false_ne_true ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    have ls : left S χ ⊆ S := filter_subset _ _
    have rd : right D χ ⊆ D := filter_subset _ _
    have sub := union_subset_union ls rd
    have free' : FreeOn H (left S χ) (r+2) := fun T hT => free T (hT.trans ls)
    have hs' := (sum_le_sum_of_subset_of_nonneg ls
      (fun i hi _ => (hq i (mem_union_left D hi)).le)).trans hs
    have hd' := (sum_le_sum_of_subset_of_nonneg rd
      (fun i hi _ => (hq i (mem_union_right S hi)).le)).trans hd
    refine of_tests free' (fun i hi => hq i (sub hi)) hh he he' hs' hd' ?_
    exact disjoint_tests dis (fun i hi => hq i (sub hi)) hh he
      (fun i hi => cap i (ls hi)) (fun i hi => cap' i (rd hi))
      (fun i hi j hj => up i (sub hi) j (sub hj)) lim (Price.restrict test sub)
  have pay : cross F q S D/4 ≤
      factor r*η*h*((∑ i ∈ S, q i)/2) + exp (-3*h)/4 := by
    rw [← quarter_cross,← half_weight]
    have total : (∑ χ : I → Bool, splitLaw χ) = 1 := law_sum _
    rw [mean,mean,mul_sum,← one_mul (exp _ / 4),← total,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun χ _ => ?_
    have nn : 0 ≤ splitLaw χ := law_nonneg (fun _ => by norm_num) (fun _ => by norm_num) _
    linarith only [mul_le_mul_of_nonneg_left (small χ) nn]
  linarith only [pay]

end Sparse

end
end CliqueFreePacking.Drift
