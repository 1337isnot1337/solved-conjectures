import Conjectures.GrinshpanDeterminant

/-!
# Coefficients of products in separate variables

The coefficient of a product of univariate series in distinct
indeterminates is the product of their coefficients. Thus a
determinant whose rows involve disjoint variables can be evaluated
at a multi-index by taking coefficients before the determinant.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def inVariable (f : PowerSeries ℂ) (i : ι) : MvPowerSeries ι ℂ :=
  f.subst (MvPowerSeries.X i)

theorem separated (f : ι → PowerSeries ℂ) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (∏ i, inVariable (f i) i) = ∏ i, PowerSeries.coeff (d i) (f i) := by
  let a : ι →₀ (ι →₀ ℕ) :=
    Finsupp.equivFunOnFinite.symm (fun i => Finsupp.single i (d i))
  have ha (i : ι) : a i = Finsupp.single i (d i) := by simp [a]
  have hm : a ∈ finsuppAntidiag univ d := by
    refine mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩
    ext i
    rw [Finsupp.finsetSum_apply,sum_eq_single_of_mem i (mem_univ _),ha,Finsupp.single_eq_same]
    exact fun j _ hji => by rw [ha,Finsupp.single_eq_of_ne hji.symm]
  rw [MvPowerSeries.coeff_prod,sum_eq_single_of_mem a hm]
  · apply prod_congr rfl
    intro i _
    rw [inVariable,PowerSeries.coeff_subst_single,ha,Finsupp.single_eq_same,ite_eq_left rfl]
  intro b hb hba
  by_contra hn
  have he (i : ι) : b i = Finsupp.single i (b i i) := by
    by_contra hi
    exact hn (prod_eq_zero (mem_univ i) (by
      rw [inVariable,PowerSeries.coeff_subst_single,ite_eq_right hi]))
  apply hba
  apply Finsupp.ext
  intro i
  have hu := congrArg (fun D : ι →₀ ℕ => D i) (mem_finsuppAntidiag.mp hb).1
  change (∑ j, b j) i = d i at hu
  rw [Finsupp.finsetSum_apply,sum_eq_single_of_mem i (mem_univ _)] at hu
  · exact (he i).trans (by rw [hu,ha])
  intro j _ hj
  rw [he j,Finsupp.single_eq_of_ne hj.symm]

theorem separated_det (M : Matrix ι ι (PowerSeries ℂ)) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (Matrix.of fun i j => inVariable (M i j) i).det =
      (Matrix.of fun i j => PowerSeries.coeff (d i) (M i j)).det := by
  rw [← Matrix.det_transpose,← Matrix.det_transpose (Matrix.of fun i j =>
    PowerSeries.coeff (d i) (M i j)),Matrix.det_apply,Matrix.det_apply,map_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply,Matrix.of_apply,Units.smul_def,map_zsmul]
  rw [separated (fun i => M i (σ i))]

theorem powers_det (f : PowerSeries ℂ) (k : ℕ) {r : ℕ} (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d
      (Matrix.of fun (i j : Fin r) => inVariable f i ^ (k+j.val)).det =
      (Matrix.of fun (i j : Fin r) => PowerSeries.coeff (d i) (f ^ (k+j.val))).det := by
  have hh := separated_det (Matrix.of fun (_ j : Fin r) => f ^ (k+j.val)) d
  simpa only [Matrix.of_apply,inVariable,PowerSeries.subst_pow (PowerSeries.HasSubst.X _)]
    using hh

end
end Grinshpan.Flow.Radial.Loewner
