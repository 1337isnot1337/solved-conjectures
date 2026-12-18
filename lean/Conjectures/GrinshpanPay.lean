import Conjectures.GrinshpanIdentity

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {b : ℕ → ℝ}

def income (a : Parameters) (r z v : ℕ → ℂ) (j : ℕ) :=
  a.w j * cost (a.q j) (v j) (r j) (z j)

def debit (a : Parameters) (z : ℕ → ℂ) (j : ℕ) :=
  a.d j * a.h j * (a.d j/a.e j - 1) * ‖z j‖ ^ 2

structure Payment (a : Parameters) (r z v : ℕ → ℂ) (b : ℕ → ℝ) (m : ℕ) : Prop where
  part : ∀ j ≤ m, 0 ≤ b j ∧ b j ≤ income a r z v j
  local_cost : ∀ j < m, debit a z j ≤ income a r z v j - b j + b (j+1)

structure Weights (t : ℕ → ℝ) (m : ℕ) : Prop where
  end_zero : t (m+1) = 0
  decreasing : ∀ j ≤ m, 0 ≤ t (j+1) ∧ t (j+1) ≤ t j

/-- Portion of the jth term set aside for its predecessor. -/
def portion (b t : ℕ → ℝ) (j : ℕ) := t j * b j

theorem Payment.step (h : Payment a r z v b m) (ht : Weights t m) (j : ℕ) (hj : j ≤ m) :
    portion b t j - portion b t (j+1) ≤ gain a r z v t j := by
  obtain ⟨hu,hv⟩ := ht.decreasing j hj
  have hi := (h.part j hj).2
  have h1 := sub_nonneg.mpr hv
  have hg : gain a r z v t j =
      t j * income a r z v j - t (j+1) * debit a z j +
        a.d j * a.h j * (t j-t (j+1)) * ‖z j‖^2 := by
    unfold gain income debit
    ring
  rw [hg]
  apply le_add_of_le_of_nonneg _ (mul_nonneg
    (mul_nonneg (mul_nonneg (a.dp _).le (a.hp _).le) h1) (sq_nonneg _))
  have hloc : t (j+1) * debit a z j ≤ t (j+1) * (income a r z v j - b j + b (j+1)) := by
    rcases hj.eq_or_lt with he|hl
    · rw [he,ht.end_zero,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (h.local_cost j hl) hu
  unfold portion
  linarith only [hloc,mul_nonneg h1 (sub_nonneg.mpr hi)]

theorem paid (h : Recurs a r z v l) (ht : Weights t m) (hb : Payment a r z v b m) :
    0 ≤ ∑ j ∈ range (m+1), slope a r z t j := by
  rw [identity h ht.end_zero]
  have he := sum_le_sum (s:=range (m+1)) (fun j hj =>
    hb.step ht j (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [sum_range_sub'] at he
  apply le_trans _ he
  unfold portion
  rw [ht.end_zero,zero_mul,sub_zero]
  obtain ⟨hl,hu⟩ := ht.decreasing 0 (Nat.zero_le _)
  exact mul_nonneg (hl.trans hu) (hb.part _ (Nat.zero_le _)).1

end
end Grinshpan.Flow
