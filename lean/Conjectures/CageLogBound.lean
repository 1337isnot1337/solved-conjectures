import Conjectures.CageLogResult

/-! Away from the path spectrum one high even moment pays for any fixed bounded error. -/
namespace MooreGap.Cage.Log
open Roots Finset Real
noncomputable section

def poly (a : ℕ → ℝ) (M : ℕ) (x : ℝ) := ∑ j ∈ range M, a j * p (2*j) x

theorem continuous_p (n : ℕ) : Continuous (p n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n h k =>
    rw [show p (n+2) = fun x => x*p (n+1) x - p n x from funext (p_step n)]
    exact (continuous_id.mul k).sub h

theorem bounded {D : ℝ} (hd : 2 < D) (a : ℕ → ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ D → |p 256 x| + |poly a M x| ≤ C := by
  have h : Continuous (poly a M) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_p (2*j))
  have c := (continuous_p 256).abs.add h.abs
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -D ≤ D by linarith)) c.continuousOn
  exact ⟨|p 256 t| + |poly a M t|,by positivity,fun _ hx => ht (abs_le.mp hx)⟩

theorem outside {x : ℝ} (hx : 2 ≤ |x|) (j : ℕ) : (j:ℝ)+1 ≤ |p j x| := by
  suffices (j:ℝ)+1 ≤ |p j x| ∧ |p j x| + 1 ≤ |p (j+1) x| from this.1
  induction j with
  | zero => norm_num [p_zero,p_one]; exact hx
  | succ n ih =>
    rw [Nat.cast_succ,p_step n]
    have h := abs_add_le (x*p (n+1) x - p n x) (p n x)
    rw [sub_add_cancel,abs_mul] at h
    constructor
    · linarith [ih.1,ih.2]
    linarith [ih.2,mul_le_mul_of_nonneg_right hx (abs_nonneg (p (n+1) x))]

theorem absorb {x C : ℝ} (hx : 2 ≤ |x|) {j : ℕ} (hj : 1000*C ≤ (j:ℝ)) :
    C ≤ p j x ^ 2 / 1000 := by
  have h := outside hx j
  nlinarith [sq_abs (p j x),Nat.cast_nonneg (α:=ℝ) j]

end
end MooreGap.Cage.Log
