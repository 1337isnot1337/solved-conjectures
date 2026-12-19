import Conjectures.JointWordDrawMap

/-! Taking a sample of independent pairs amounts to first sampling
the first coordinates, then the second coordinates independently. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P Q : Type} {k : ℕ} {x : P → ℝ} {y : Q → ℝ} {M : ℝ}

def paired (x : P → ℝ) (y : Q → ℝ) (v : P × Q) := x v.1 * y v.2

theorem good_paired (hx : GoodMass x) (hy : GoodMass y) : GoodMass (paired x y) := by
  refine ⟨fun v => mul_nonneg (hx.1 _) (hy.1 _),?_⟩
  have hs := hx.2.summable.mul_of_nonneg hy.2.summable hx.1 hy.1
  have hh := hs.hasSum
  rw [hs.tsum_prod] at hh
  unfold paired
  simpa only [tsum_mul_left,hx.2.tsum_eq,hy.2.tsum_eq,mul_one] using hh

theorem weight_pair (hx : GoodMass x) (hy : GoodMass y)
    {F : P × Q → ℝ} (hf : ∀ t, |F t| ≤ M) :
    weightMean (paired x y) F = weightMean x (fun i => weightMean y fun j => F (i,j)) := by
  have hs := weight_sum (good_paired hx hy) hf
  refine hs.summable.tsum_prod.trans ?_
  unfold weightMean
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun j => mul_assoc _ _ _

theorem sample_pair (hx : GoodMass x) (hy : GoodMass y)
    {F : (Fin k → P × Q) → ℝ} (hf : ∀ t, |F t| ≤ M) :
    sampleMean (paired x y) F =
      sampleMean x (fun a => sampleMean y fun b => F (fun i => (a i,b i))) := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => P) (fun _ => Q)).symm
  let H := fun t => F (e t)
  refine Eq.trans ?_ (weight_pair (sample_weight hx k) (sample_weight hy k)
    (F := H) (fun _ => hf _))
  unfold sampleMean weightMean
  rw [← e.tsum_eq]
  refine tsum_congr fun r => ?_
  exact congrArg (· * F (e r)) (show chance (paired x y) (e r) =
    chance x r.1 * chance y r.2 from prod_mul_distrib)


end
end FerayNonpower.Joint
