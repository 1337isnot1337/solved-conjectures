import Conjectures.JointWordArraySubsequence

/-! Ordered sampling from a mass function. A deterministic image of
one draw extends to every fixed number of independent draws. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P Q : Type} {k : ℕ} {x : P → ℝ} {y : Q → ℝ} {M : ℝ}

def weightMean (x : P → ℝ) (H : P → ℝ) := ∑' i, x i * H i

theorem weight_sum (hx : GoodMass x) {H : P → ℝ} (hh : ∀ i, |H i| ≤ M) :
    HasSum (fun i => x i * H i) (weightMean x H) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (hx.2.summable.mul_right M)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hx.1 _)]
  exact mul_le_mul_of_nonneg_left (hh i) (hx.1 _)

theorem weight_bound (hx : GoodMass x) {H : P → ℝ} (hh : ∀ i, |H i| ≤ M) :
    |weightMean x H| ≤ M := by
  have h := (weight_sum hx hh).summable.norm
  have hu := hx.2.mul_right M
  rw [one_mul] at hu
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm h).trans (hasSum_le ?_ h.hasSum hu)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hx.1 _)]
  exact mul_le_mul_of_nonneg_left (hh i) (hx.1 _)

def sampleMean (x : P → ℝ) (H : (Fin k → P) → ℝ) :=
  weightMean (fun r => chance x r) H

theorem sample_weight (hx : GoodMass x) (k : ℕ) :
    GoodMass (fun r : Fin k → P => chance x r) :=
  ⟨chance_nonneg hx,chance_total hx k⟩

theorem take_first (hx : GoodMass x) {H : (Fin (k+1) → P) → ℝ} (hh : ∀ r, |H r| ≤ M) :
    sampleMean x H =
      weightMean x (fun i => sampleMean x fun r => H (Fin.cons i r)) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => P)
  have hs := (weight_sum (sample_weight hx _) hh).summable
  rw [sampleMean,weightMean,← e.tsum_eq]
  refine (e.summable_iff.mpr hs).tsum_prod.trans ?_
  refine tsum_congr fun i => ?_
  simp only [sampleMean,weightMean,← tsum_mul_left]
  refine tsum_congr fun r => ?_
  change chance x (Fin.cons (α := fun _ => P) i r) * H (Fin.cons i r) = _
  simp only [chance,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]

def DrawMap (x : P → ℝ) (y : Q → ℝ) (π : P → Q) :=
  ∀ (F : Q → ℝ) (B : ℝ), (∀ i, |F i| ≤ B) →
    weightMean x (fun t => F (π t)) = weightMean y F

theorem DrawMap.many {π : P → Q} (h : DrawMap x y π) (hx : GoodMass x) (hy : GoodMass y)
    {H : (Fin k → Q) → ℝ} (hh : ∀ r, |H r| ≤ M) :
    sampleMean x (fun r => H (π ∘ r)) = sampleMean y H := by
  induction k with
  | zero =>
    simp only [sampleMean,weightMean,tsum_fintype,chance,Finset.univ_eq_empty,prod_empty,one_mul]
    simp
    exact congrArg H (Subsingleton.elim _ _)
  | succ k ih =>
    rw [take_first hx (fun _ => hh _),take_first hy hh]
    let A := fun i => sampleMean y fun t => H (Fin.cons i t)
    refine Eq.trans ?_ (h A M fun _ => weight_bound (sample_weight hy _) (fun _ => hh _))
    refine congrArg (weightMean x) (funext fun i => ?_)
    simp only [Fin.comp_cons]
    exact ih (H := fun t => H (Fin.cons (π i) t)) (fun _ => hh _)


end
end FerayNonpower.Joint
