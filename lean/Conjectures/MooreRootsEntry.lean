import Conjectures.MooreRootsMatrix

/-! Interpolation in the path basis. A largest divided difference controls
both the constant polynomial and the penultimate path polynomial. -/

namespace MooreGap.Roots
open Finset
noncomputable section

variable {k : ℕ}

theorem interpolate (x : ℝ) {j : ℕ} (hj : j < k) :
    ∑ i : Fin k, (p (k-1) (alpha i) * slope k (alpha i) x) *
      (p j (alpha i) * weight i) = p j x := by
  have hk : 1 ≤ k := by omega
  have each (i : Fin k) : p (k-1) (alpha i)*slope k (alpha i) x =
      ∑ h : Fin k, p h.val (alpha i)*p h.val x := by
    have eq := kernel (alpha i) x (k-1)
    rw [Nat.sub_add_cancel hk,root,zero_mul,sub_zero] at eq
    rw [Fin.sum_univ_eq_sum_range (fun h => p h (alpha i)*p h x)]
    exact eq.symm
  simp only [each,sum_mul]
  rw [sum_comm]
  have term (h : Fin k) :
      ∑ i : Fin k, p h.val (alpha i)*p h.val x * (p j (alpha i)*weight i) =
      p h.val x*(if (⟨j,hj⟩:Fin k) = h then 1 else 0) := by
    rw [← dual (k:=k) ⟨j,hj⟩ h,mul_sum]
    exact sum_congr rfl fun i _ => by dsimp; ring
  simp only [term]
  simp

theorem mass (hk : 0 < k) : ∑ i : Fin k, weight i = 1 := by
  simpa [p_zero] using moment hk

theorem interpolation_le {j : ℕ} (hj : j < k) (x M : ℝ)
    (maximal : ∀ i : Fin k, |slope k (alpha i) x| ≤ M)
    (bound : ∀ i : Fin k, |p j (alpha i)| = 1) : |p j x| ≤ M := by
  rw [← interpolate x hj]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin k, M*weight i := by
      refine sum_le_sum fun i _ => ?_
      have ab : |p (k-1) (alpha i)| = 1 := by simp [prev]
      rw [abs_mul,abs_mul,abs_mul,ab,bound,abs_of_pos (weight_pos i),one_mul,one_mul]
      exact mul_le_mul_of_nonneg_right (maximal i) (weight_pos i).le
    _ = M := by rw [← mul_sum,mass (by omega : 0 < k),mul_one]

theorem select (hk : 0 < k) (x : ℝ) :
    ∃ i : Fin k, 1 ≤ |slope k (alpha i) x| ∧ |p (k-1) x| ≤ |slope k (alpha i) x| := by
  obtain ⟨i,_,best⟩ := exists_max_image (univ : Finset (Fin k)) (fun i => |slope k (alpha i) x|)
    ⟨⟨0,hk⟩,mem_univ _⟩
  have m := fun j => best j (mem_univ j)
  exact ⟨i,by simpa [p_zero] using interpolation_le hk x _ m (by simp [p_zero]),
    interpolation_le (Nat.sub_lt hk zero_lt_one) x _ m (by simp [prev])⟩

end
end MooreGap.Roots
