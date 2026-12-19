import Conjectures.OddEquationExtreme
import Conjectures.OddEquationVolume

/-! Cancellation over all arm assignments can be checked in a single marked slot. -/
namespace OddEquation
open Finset Function
noncomputable section

variable {I X : Type} [DecidableEq I]

def swapAt (i : I) (X : Type) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun y := (update y.1 i y.2,y.1 i)
  invFun y := (update y.1 i y.2,y.1 i)
  left_inv y := by simp
  right_inv y := by simp

theorem sum_swap [Fintype I] [Fintype X] [Nonempty X] (f : (I → X) → ℝ) (i : I)
    (h : ∀ y, ∑ x : X, f (update y i x) = 0) : ∑ y, f y = 0 := by
  have he := (swapAt i X).sum_comp (fun z => f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ y, ∑ x : X, f (update y i x)) = ∑ y, ∑ _ : X, f y at he
  simp only [h,sum_const_zero,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

variable {k d : ℕ}

def wave (a : I → ℤ) (s : Finset I) (x : I → Arm k) : ℝ :=
  ∑ i ∈ s, (a i:ℝ)*node (x i)
def phase (s : Finset I) (x : I → Arm k) : ℝ :=
  ∏ i ∈ s, alt (x i)

theorem wave_update (a : I → ℤ) {s : Finset I} {i : I} (hi : i ∈ s)
    (x : I → Arm k) (u : Arm k) :
    wave a s (update x i u) = (a i:ℝ)*node u + wave a (s.erase i) x := by
  rw [wave,← add_sum_erase _ _ hi,update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem phase_update {s : Finset I} {i : I} (hi : i ∈ s)
    (x : I → Arm k) (u : Arm k) :
    phase s (update x i u) = alt u * phase (s.erase i) x := by
  rw [phase,← mul_prod_erase _ _ hi,update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

variable [Fintype I]

theorem wave_moment (a : I → ℤ) {s : Finset I} (h : s.Nonempty)
    (hd : d < k) (ρ y : ℝ) :
    ∑ x : I → Arm k, phase s x * (y+ρ*wave a s x)^d = 0 := by
  obtain ⟨i,hi⟩ := h
  apply sum_swap _ i
  intro z
  calc
    _ = phase (s.erase i) z * (∑ t : Arm k,
        alt t * (y+ρ*wave a (s.erase i) z + (ρ*a i)*node t)^d) := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [phase_update hi,wave_update a hi]
      ring
    _ = 0 := by rw [affine_moment hd, mul_zero]

def signed (k d : ℕ) (a : I → ℤ) (s : Finset I) (ρ y : ℝ) : ℝ :=
  ∑ x : I → Arm k, phase s x * cutPow d (-(y+ρ*wave a s x))

end
end OddEquation
