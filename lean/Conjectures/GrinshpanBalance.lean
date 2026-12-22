import Conjectures.GrinshpanLoss

namespace Grinshpan.Flow
open Finset
noncomputable section

structure Parameters where
  d : ℕ → ℝ
  e : ℕ → ℝ
  h : ℕ → ℝ
  w : ℕ → ℝ
  q : ℕ → ℝ
  dp : ∀ i, 0 < d i
  ep : ∀ i, 0 < e i
  hp : ∀ i, 0 < h i
  wp : ∀ i, 0 < w i
  q0 : q 0 = 0
  qp : ∀ i, 0 < q (i+1)
  first : ∀ i, d i * h i * (1-q i) = w i
  second : ∀ i, d (i+1) * h (i+1) * q (i+1) = h i * e i

def Recurs (a : Parameters) (r z v : ℕ → ℂ) (l : ℂ) :=
  ‖l‖ = 1 ∧ r 0 + z 0 = v 0 ∧ ∀ j,
    r (j+1) + z (j+1) = (1-a.q (j+1)) • v (j+1) +
      a.q (j+1) • (l*(r j - (a.d j/a.e j) • z j))

def enter (a : Parameters) (r z : ℕ → ℂ) (j : ℕ) :=
  a.h j * (a.d j * deficit (r j) + rate (a.d j) (r j) (z j))

def carry (a : Parameters) (r z : ℕ → ℂ) (j : ℕ) :=
  a.h j * (a.e j * deficit (r j) - rate (a.d j) (r j) (z j) -
    a.d j ^ 2 / a.e j * ‖z j‖ ^ 2)

def charge (a : Parameters) (r z v : ℕ → ℂ) (j : ℕ) :=
  a.w j * cost (a.q j) (v j) (r j) (z j) + a.d j * a.h j * ‖z j‖ ^ 2

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

theorem enter_eq (a : Parameters) (r z : ℕ → ℂ) (j : ℕ) :
    enter a r z j = a.d j * a.h j * deficit (r j + z j)
      + a.d j * a.h j * ‖z j‖^2 := by
  rw [enter,mul_comm (a.d j) (a.h j),mul_assoc,forward]
  ring

theorem Recurs.start (h : Recurs a r z v l) : enter a r z 0 = charge a r z v 0 := by
  rw [enter_eq,charge,cost,h.2.1,← a.first,a.q0,div_zero,add_zero,sub_zero,mul_one]

theorem Recurs.balance (h : Recurs a r z v l) (j : ℕ) :
    enter a r z (j+1) = charge a r z v (j+1) + carry a r z j := by
  rw [enter_eq,convex_identity _ _ (a.qp j) (h.2.2 j),phase h.1,
    mul_add,← mul_assoc,← mul_assoc,a.first,a.second,mul_assoc (a.h j),
    backward (a.ep _),charge,cost,carry]
  ring

end
end Grinshpan.Flow
