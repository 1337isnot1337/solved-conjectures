import Conjectures.CageOddBasic

/-! The reciprocals of the squared row norms recover all coordinate products. -/

namespace MooreGap.Cage.Odd
open Finset Roots
noncomputable section

variable {s : ℕ} {b : ℝ} {a : Fin s → ℝ}

def mass (s : ℕ) (x : ℝ) := (K s x x)⁻¹

theorem mass_pos (hs : 0 < s) (x : ℝ) : 0 < mass s x :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (K_diag hs x))

theorem coordinates (hs : 0 < s) (inj : Function.Injective a)
    (ha : ∀ i, F b s (a i) = 0) (h l : Fin s) :
    ∑ i, (p h.val (a i) * mass s (a i)) * p l.val (a i) =
      if h = l then 1 else 0 := by
  let A : Matrix (Fin s) (Fin s) ℝ := fun i j => p j.val (a i)
  let B : Matrix (Fin s) (Fin s) ℝ := fun j i => p j.val (a i) * mass s (a i)
  have right : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change ∑ k : Fin s, p k.val (a i) * (p k.val (a j) * mass s (a j)) = _
    simp only [← mul_assoc,← sum_mul]
    change K s (a i) (a j) * mass s (a j) = _
    by_cases eq : i = j
    · subst j
      rw [ite_eq_left rfl,mass,mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le (K_diag hs _)))]
    rw [ite_eq_right eq,K_zero hs (ha i) (ha j) (inj.ne eq),zero_mul]
  have left : B * A = 1 := mul_eq_one_comm.mp right
  have eq := congrFun (congrFun left h) l
  rw [Matrix.mul_apply,Matrix.one_apply] at eq
  exact eq

theorem last_norm (hs : 0 < s) (inj : Function.Injective a)
    (ha : ∀ i, F b s (a i) = 0) :
    ∑ i, p (s-1) (a i)^2 * mass s (a i) = 1 := by
  let j : Fin s := ⟨s-1, by omega⟩
  have h := coordinates hs inj ha j j
  rw [ite_eq_left rfl] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  change p (s-1) (a i)^2 * mass s (a i) = p (s-1) (a i) * _ * p (s-1) (a i)
  ring

end
end MooreGap.Cage.Odd
