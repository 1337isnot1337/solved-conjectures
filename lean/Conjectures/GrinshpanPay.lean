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
  local_cost : ∀ j < m, debit a z j ≤ b j +
    ((income a r z v j - b j) + (income a r z v (j+1) - b (j+1))) / 2

structure Weights (t : ℕ → ℝ) (m : ℕ) : Prop where
  end_zero : t (m+1) = 0
  decreasing : ∀ j ≤ m, 0 ≤ t (j+1) ∧ t (j+1) ≤ t j

def half (a : Parameters) (r z v : ℕ → ℂ) (b t : ℕ → ℝ) (j : ℕ) :=
  t j * (income a r z v j - b j) / 2

theorem Payment.step (h : Payment a r z v b m) (ht : Weights t m) (j : ℕ) (hj : j ≤ m) :
    half a r z v b t j - half a r z v b t (j+1) ≤ gain a r z v t j := by
  obtain ⟨hu,hv⟩ := ht.decreasing j hj
  obtain ⟨hb,hi⟩ := h.part j hj
  have h0 : 0 ≤ income a r z v j := hb.trans hi
  have h1 := sub_nonneg.mpr hv
  have hg : gain a r z v t j =
      t j * income a r z v j - t (j+1) * debit a z j +
        a.d j * a.h j * (t j-t (j+1)) * ‖z j‖^2 := by
    unfold gain income debit
    ring
  rw [hg]
  apply le_add_of_le_of_nonneg _ (mul_nonneg
    (mul_nonneg (mul_nonneg (a.dp _).le (a.hp _).le) h1) (sq_nonneg _))
  have hloc : t (j+1) * debit a z j ≤ t (j+1) * (b j +
      ((income a r z v j-b j) + (income a r z v (j+1)-b (j+1))) / 2) := by
    rcases hj.eq_or_lt with he|hl
    · rw [he,ht.end_zero,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (h.local_cost j hl) hu
  unfold half
  linarith only [hloc,mul_nonneg h1 (add_nonneg hb h0)]

theorem paid (h : Recurs a r z v l) (ht : Weights t m) (hb : Payment a r z v b m) :
    0 ≤ ∑ j ∈ range (m+1), slope a r z t j := by
  rw [identity h ht.end_zero]
  have he := sum_le_sum (s:=range (m+1)) (fun j hj =>
    hb.step ht j (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [sum_range_sub'] at he
  apply le_trans _ he
  unfold half
  rw [ht.end_zero,zero_mul,zero_div,sub_zero]
  obtain ⟨hl,hu⟩ := ht.decreasing 0 (Nat.zero_le _)
  exact div_nonneg (mul_nonneg (hl.trans hu)
    (sub_nonneg.mpr (hb.part _ (Nat.zero_le _)).2)) (by norm_num)

end
end Grinshpan.Flow
