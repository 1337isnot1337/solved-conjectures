import Conjectures.TutteGrowth.Components
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A derivative expressed in rooted sums

Differentiate the product once per class. Its size is the number of
vertices contributing the same term to the rooted sum. This calculation
does not require positivity of the factors.
-/

namespace TutteGrowth
open Finset
open scoped Classical

variable {V : Type*} {z : ℝ}

lemma fac_uniform (c u : ℝ) (X : Finset V) :
    fac c (fun _ ↦ u) X = 1 + c * u^X.card := by
  rw [fac,mono,prod_const]

lemma fac_deriv (c : ℝ) (X : Finset V) (hz : z ≠ 0) :
    HasDerivAt (fun u ↦ fac c (fun _ ↦ u) X)
      (c/z * (X.card : ℝ) * z^X.card) z := by
  simp_rw [fac_uniform]
  have d := ((hasDerivAt_pow X.card z).const_mul c).const_add 1
  convert d using 1
  by_cases hx : X.card = 0
  · simp [hx]
  · have hp : z^X.card = z^(X.card-1)*z := by
      rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.pos_of_ne_zero hx))]
    rw [hp]
    field_simp

variable [Fintype V]

theorem full_deriv (s : Setoid V) (c : ℝ) (hz : z ≠ 0) :
    HasDerivAt (fun u ↦ full c (fun _ ↦ u) s)
      (c/z * ∑ v : V, mono (fun _ ↦ z) (cls s v) * rest c (fun _ ↦ z) s v) z := by
  have h := HasDerivAt.fun_finsetProd (u := classes s) (f := fun X u ↦ fac c (fun _ ↦ u) X)
    (f' := fun X ↦ c/z * (X.card : ℝ) * z^X.card) (fun X _ ↦ fac_deriv c X hz)
  unfold full
  convert h using 1
  rw [← classes_cover s, sum_biUnion (classes_separate s), mul_sum]
  refine sum_congr rfl fun X hX ↦ ?_
  have he : ∀ v ∈ X, mono (fun _ ↦ z) (cls s v) * rest c (fun _ ↦ z) s v =
      z^X.card * ∏ Y ∈ (classes s).erase X, fac c (fun _ ↦ z) Y := by
    intro v hv
    rw [rest, ← cls_eq_of_mem hX hv, mono, prod_const]
  change c/z * (∑ v ∈ X, _) = _
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, smul_eq_mul]
  ring

theorem Z_deriv (s : Setoid V) (E : Finset (Sym2 V)) (w c : ℝ) (hz : z ≠ 0) :
    HasDerivAt (fun u ↦ Z w c s E (fun _ ↦ u))
      (c/z * ∑ v : V, W₁ w c s E (fun _ ↦ z) v) z := by
  have h := HasDerivAt.fun_sum (u := E.powerset)
    (A := fun F u ↦ w^F.card * full c (fun _ ↦ u) (join s F))
    (A' := fun F ↦ w^F.card * (c/z * ∑ v : V,
      mono (fun _ ↦ z) (cls (join s F) v) * rest c (fun _ ↦ z) (join s F) v))
    (fun F _ ↦ (full_deriv (join s F) c hz).const_mul (w^F.card))
  unfold Z W₁ cs
  convert h using 1
  dsimp only
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun F _ ↦ by rw [← mul_sum,mul_left_comm]

theorem log_Z_deriv (s : Setoid V) (E : Finset (Sym2 V)) (w c : ℝ) (hz : z ≠ 0)
    (hp : Z w c s E (fun _ ↦ z) ≠ 0) :
    HasDerivAt (fun u ↦ Real.log (Z w c s E (fun _ ↦ u)))
      (c/z * ∑ v : V, W₁ w c s E (fun _ ↦ z) v / Z w c s E (fun _ ↦ z)) z := by
  rw [← sum_div, ← mul_div_assoc]
  exact (Z_deriv s E w c hz).log hp

end TutteGrowth
