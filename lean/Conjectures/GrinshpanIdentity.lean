import Conjectures.GrinshpanBalance

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

def slope (a : Parameters) (r z : ℕ → ℂ) (t : ℕ → ℝ) (j : ℕ) :=
  a.h j * ((a.d j * t j - a.e j * t (j+1)) * deficit (r j) +
    (t j + t (j+1)) * rate (a.d j) (r j) (z j))

def gain (a : Parameters) (r z v : ℕ → ℂ) (t : ℕ → ℝ) (j : ℕ) :=
  a.w j * t j * cost (a.q j) (v j) (r j) (z j) +
  a.d j * a.h j * (t j - a.d j/a.e j * t (j+1)) * ‖z j‖^2

theorem shift (f : ℕ → ℝ) (m : ℕ) (ht : t (m+1) = 0) :
    (∑ j ∈ range (m+1), t (j+1) * f j) = ∑ j ∈ range m, t (j+1) * f j := by
  rw [sum_range_succ,ht,zero_mul,add_zero]

theorem Recurs.shifted (h : Recurs a r z v l) (ht : t (m+1) = 0) :
    (∑ j ∈ range (m+1), t j * (enter a r z j - charge a r z v j)) =
      ∑ j ∈ range (m+1), t (j+1) * carry a r z j := by
  rw [shift _ m ht,sum_range_succ',h.start,sub_self,mul_zero,add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [h.balance,add_sub_cancel_left]

theorem difference (a : Parameters) (r z v : ℕ → ℂ) (t : ℕ → ℝ) (j : ℕ) :
    slope a r z t j - gain a r z v t j =
      t j * (enter a r z j - charge a r z v j) - t (j+1) * carry a r z j := by
  unfold slope gain enter charge carry
  ring

/-- Algebraic part of the energy identity (11), including the first and
last indices of the sum. -/
theorem identity (h : Recurs a r z v l) (ht : t (m+1) = 0) :
    (∑ j ∈ range (m+1), slope a r z t j) =
      ∑ j ∈ range (m+1), gain a r z v t j := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp only [difference]
  rw [sum_sub_distrib,h.shifted ht,sub_self]

end
end Grinshpan.Flow
