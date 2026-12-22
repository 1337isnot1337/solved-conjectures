import Conjectures.MooreRootsMatrix

/-! The rank-one boundary term changes the roots but preserves orthogonality. -/

namespace MooreGap.Cage.Odd
open Finset Roots
noncomputable section

def F (b : ℝ) (s : ℕ) (x : ℝ) := p s x + b * p (s-1) x

def K (s : ℕ) (a x : ℝ) := ∑ j : Fin s, p j.val a * p j.val x

variable {s : ℕ} {b : ℝ}

theorem K_diag (hs : 0 < s) (x : ℝ) : 1 ≤ K s x x := by
  let j : Fin s := ⟨0,hs⟩
  have h := single_le_sum (f:=fun i : Fin s => p i.val x * p i.val x)
    (fun i _ => mul_self_nonneg _) (mem_univ j)
  simpa only [j,K,p_zero,one_mul] using h

theorem cross (hs : 0 < s) {a : ℝ} (ha : F b s a = 0) (x : ℝ) :
    (x-a)*K s a x = p (s-1) a * F b s x := by
  have e := kernel a x (s-1)
  rw [Nat.sub_add_cancel hs] at e
  rw [K,Fin.sum_univ_eq_sum_range (fun j => p j a * p j x),e]
  unfold F at ha ⊢
  linear_combination p (s-1) a * delta s a x - p s a * delta (s-1) a x - p (s-1) x * ha

theorem K_zero (hs : 0 < s) {a y : ℝ} (ha : F b s a = 0) (hy : F b s y = 0)
    (hne : a ≠ y) : K s a y = 0 := by
  have e := cross hs ha y
  rw [hy,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne.symm)

end
end MooreGap.Cage.Odd
