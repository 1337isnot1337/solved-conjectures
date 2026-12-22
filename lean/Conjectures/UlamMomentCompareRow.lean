import Conjectures.UlamMomentJoint
import Conjectures.UlamMomentFirst

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r : ℕ} {s t : Sample n r} {p : Pattern r} {R : Fin n → Link n}

def pairAvg (R : Fin n → Link n) (s t : Sample n r) (σ : Move n) :=
  ∑ x, ∑ y, pick R s σ x * pick R t σ y

def sameAvg (R : Fin n → Link n) (s t : Sample n r) (σ : Move n) :=
  ∑ x, pick R s σ x * pick R t σ x

theorem pair_eq (R : Fin n → Link n) (s t : Sample n r) (σ : Move n) :
    pairAvg R s t σ =
      ((rows R).card:ℝ)⁻¹^2 *
        ∑ x ∈ rows R, ∑ y ∈ rows R, factor (R x) s σ * factor (R y) t σ := by
  rw [pairAvg,← show (∑ x, pick R s σ x) * (∑ y, pick R t σ y) =
      ∑ x, ∑ y, pick R s σ x * pick R t σ y from by rw [sum_mul]; simp only [mul_sum],
    pick_sum,pick_sum,sq,mul_mul_mul_comm]
  simp only [sum_mul,mul_sum]
  exact sum_comm

theorem same_eq (R : Fin n → Link n) (s t : Sample n r) (σ : Move n) :
    sameAvg R s t σ = ((rows R).card:ℝ)⁻¹^2 *
      ∑ x ∈ rows R, factor (R x) s σ * factor (R x) t σ := by
  rw [sameAvg,mul_sum]
  refine Eq.trans (sum_subset (f:=fun x => pick R s σ x * pick R t σ x)
    (subset_univ (rows R)) (fun x _ h => by simp [pick,h])).symm ?_
  exact sum_congr rfl fun x h => by simp only [pick,ite_eq_left h,sq]; ring

theorem pick_nn (R : Fin n → Link n) (s : Sample n r) (σ : Move n) (x : Fin n) :
    0 ≤ pick R s σ x := by
  unfold pick factor
  split
  · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (draw_nonneg _ _))
  exact le_rfl

theorem pair_nn (R : Fin n → Link n) (s t : Sample n r) :
    0 ≤ avg (pairAvg R s t) := by
  rw [avg_eq]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (pick_nn _ _ _ _) (pick_nn _ _ _ _))

theorem same_nn (R : Fin n → Link n) (s t : Sample n r) :
    0 ≤ avg (sameAvg R s t) := by
  rw [avg_eq]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (pick_nn _ _ _ _) (pick_nn _ _ _ _))

theorem pair_le (pn : 0 < n) (few : 8*r^2 ≤ n)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) (a : (rows R).Nonempty) {z : ℝ}
    (bound : ∀ x ∈ rows R, ∑ y ∈ rows R, corr (R x) (R y) p ≤ (rows R).card*z) :
    avg (pairAvg R s t) ≤ 4*(n:ℝ)^points p * z := by
  have pos : (0:ℝ) < (rows R).card := by exact_mod_cast card_pos.mpr a
  conv_lhs => arg 1; ext σ; rw [pair_eq]
  simp only [avg_mul,avg_sum]
  have one (x) (hx : x ∈ rows R) :
      ∑ y ∈ rows R, avg (fun σ => factor (R x) s σ * factor (R y) t σ) ≤
        4*(n:ℝ)^points p * ((rows R).card*z) := by
    refine (sum_le_sum (fun y _ => joint pn few hs ht e (R x) (R y))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (bound x hx) (by positivity)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum one) (by positivity :
    0 ≤ ((rows R).card:ℝ)⁻¹^2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem same_le (pn : 0 < n) (few : 8*r^2 ≤ n)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) (a : (rows R).Nonempty) {z : ℝ}
    (bound : ∀ x ∈ rows R, corr (R x) (R x) p ≤ z) :
    avg (sameAvg R s t) ≤ 4*(n:ℝ)^points p * z / (rows R).card := by
  have pos : (0:ℝ) < (rows R).card := by exact_mod_cast card_pos.mpr a
  conv_lhs => arg 1; ext σ; rw [same_eq]
  simp only [avg_mul,avg_sum]
  have one (x) (hx : x ∈ rows R) :
      avg (fun σ => factor (R x) s σ * factor (R x) t σ) ≤ 4*(n:ℝ)^points p * z :=
    (joint pn few hs ht e _ _).trans (mul_le_mul_of_nonneg_left (bound x hx) (by positivity))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum one) (by positivity :
    0 ≤ ((rows R).card:ℝ)⁻¹^2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

end
end Ulam.Moment
