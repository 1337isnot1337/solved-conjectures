import Conjectures.OddEquationKernel
import Conjectures.OddEquationModulus

/-! Finite differences turn the exact interval count into a sum over jump locations. -/
namespace OddEquation
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {a : I → ℤ}
  {M : ℤ} (p : ∀ i, Step (a i) M) {d : ℕ}

theorem edge_product (t : I → ℤ) :
    ∏ i, (p i).edge (t i) = (∏ i, (p i).orient) •
      ∑ c : (∀ i, Fin (p i).d), atom (edgeSum p c t) := by
  unfold Step.edge edgeSum
  rw [prod_smul,Fintype.prod_sum]
  simp_rw [prod_atoms]

def signProduct (a : I → ℤ) : ℝ := ∏ i, if 0 < a i then (1:ℝ) else -1

def gridSum (z : J → ℝ) (u : I → J) (n : ℕ) (c : ∀ i, Fin (p i).d) : ℤ :=
  edgeSum p c fun i => grid n (z (u i))

theorem transform (hM : 0 < M) (hd : Fintype.card I = d+1)
    {z w : J → ℝ} (hz : InUnit z) (hw : ∑ u, w u = 0) (n : ℕ) :
    count a (eval z w n) =
      ∑ u : I → J, (∏ i, w (u i)) * (signProduct a *
        ∑ c : (∀ i, Fin (p i).d), kernel M d (gridSum p z u n c)) := by
  rw [← read_count,← integrate hM d,← hd,← card_univ,← prod_const,← prod_mul_distrib]
  simp_rw [eval_series (p _) hz hw n]
  rw [Fintype.prod_sum,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_smul,edge_product,map_smul,map_smul,map_sum]
  simp only [read_atom,smul_eq_mul,Step.orient_value _ hM,signProduct,gridSum]

omit [DecidableEq I] [Fintype J] in
theorem approx_location {z : J → ℝ} (hz : InUnit z) (u : I → J) (c : ∀ i, Fin (p i).d)
    (n : ℕ) : |(gridSum p z u n c:ℝ) - (∑ i, a i*z (u i))*n| ≤
      ∑ i, |(a i:ℝ)| * (2*(p i).d+1) := by
  unfold gridSum edgeSum
  rw [Int.cast_sum,sum_mul,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (p i).loc_approx _ (hz _).1 n)

end
end OddEquation
