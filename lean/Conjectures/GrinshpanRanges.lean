import Conjectures.GrinshpanFactors
import Conjectures.GrinshpanSquares

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def Outer (p m : ℕ) := p ≤ 3 ∨ 20*p*(p-1) ≤ (m+p+1)*(p+2)

def Window (i m : ℕ) := i = 3 ∧ m ≤ 35 ∨ 4 ≤ i ∧ m ≤ 19*i

variable {i : ℕ}

theorem window (h : ¬Outer p m) (hi : i ≤ p) (hl : p-i < 2) : Window i m := by
  unfold Outer at h
  push Not at h
  rcases h with ⟨hp,hm⟩
  by_cases he : p = 4
  · subst p
    unfold Window
    omega
  have ha : m+p+1 < 20*(p-1) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p+2 from Nat.zero_le _)
    refine hm.trans_le ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right p 2)
  exact Or.inr ⟨by omega,by omega⟩

def Removed (f : PowerSeries ℂ) (F : PowerSeries ℝ) (m : ℕ) :=
  ∃ (u v : PowerSeries ℂ) (V : PowerSeries ℝ),
    f = u * v ∧ F = kernel * V ∧ Major u kernel ∧ ∀ i ≤ m, Squares v V i

theorem Removed.local_bound (h : Removed f F m) : Local f F m := by
  obtain ⟨u,v,V,rfl,rfl,hu,hv⟩ := h
  exact single_term hu hv

/-- Inputs from the large-index and small-degree arguments and from the
two different sum-of-squares estimates. -/
structure Input (r : ℕ → PowerSeries ℂ) : Prop where
  small : ∀ p m, 0 < p → Outer p m → ‖coeff m (r p)‖ ≤ coeff m (target p)
  squares : ∀ p m, 0 < p → Squares (factors r p) (factors target p) m
  removed : ∀ p m, Window p m → Removed (factors r p) (factors target p) m

end
end Grinshpan
