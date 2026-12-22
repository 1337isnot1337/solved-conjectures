import Conjectures.OddEquationTransform
import Conjectures.OddEquationLeadingKernel

/-! Limiting profile and a one-power error bound without any volume hypothesis. -/
namespace OddEquation
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {a : I → ℤ}
  {M : ℤ} (p : ∀ i, Step (a i) M) {d : ℕ}

def factor (d : ℕ) : ℝ :=
  ∑ c : (∀ i, Fin (p i).d), if compatible a M (p:=p) c then (denom M d)⁻¹ else 0

theorem factor_pos (hM : 0 < M) (d : ℕ) : 0 < factor p d := by
  have he : 0 < (denom M d)⁻¹ := inv_pos.mpr (denom_pos hM d)
  let c : ∀ i, Fin (p i).d := fun i => ⟨0,(p i).hd⟩
  refine sum_pos' (fun u _ => by split <;> linarith) ⟨c,mem_univ _,?_⟩
  rw [ite_eq_left (show compatible a M (p:=p) c by simp [compatible,c])]
  exact he

def form (a : I → ℤ) (x : I → ℝ) : ℝ := ∑ i, a i*x i

def volume (a : I → ℤ) (d : ℕ) (z w : J → ℝ) : ℝ :=
  ∑ u : I → J, (∏ i, w (u i)) * (signProduct a * cutPow d (-form a (z ∘ u)))

omit [Fintype J] in
theorem locations_lead (hM : 0 < M) (hd : 0 < d)
    {z : J → ℝ} (hz : InUnit z) (u : I → J) :
    Lead d (fun n => ∑ c : (∀ i, Fin (p i).d), kernel M d (gridSum p z u n c))
      (factor p d * cutPow d (-form a (z ∘ u))) := by
  rw [factor,sum_mul]
  apply Lead.sum
  intro c
  rw [ite_mul,zero_mul]
  apply kernel_lead hM hd (f:=fun n => gridSum p z u n c)
    (a:=form a (z ∘ u)) _ (approx_location p hz u c)
  · intro n; exact compatible_iff p c _
  · exact sum_nonneg fun i _ => by positivity

theorem volume_lead (hM : 0 < M) (hd : Fintype.card I = d+1) (hd' : 0 < d)
    {z w : J → ℝ} (hz : InUnit z) (hw : ∑ u, w u = 0) :
    Lead d (fun n => count a (eval z w n)) (factor p d * volume a d z w) := by
  simp_rw [transform p hM hd hz hw]
  rw [volume,mul_sum]
  apply Lead.sum
  intro u
  rw [mul_left_comm (factor p d),mul_left_comm (factor p d)]
  exact ((locations_lead p hM hd' hz u).smul (signProduct a)).smul _

end
end OddEquation
