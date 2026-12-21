import Conjectures.OddEquationCore

/-! A common finite-difference step for coefficients of either sign. -/
namespace OddEquation
open Finset
noncomputable section

structure Step (a M : ℤ) where
  d : ℕ
  hd : 0 < d
  relate : a*d = M ∨ a*d = -M

namespace Step
variable {a M : ℤ} (p : Step a M)

theorem hdZ : 0 < (p.d:ℤ) := by exact_mod_cast p.hd

def last (c : Fin p.d) (t : ℤ) := t - (t - c.val) % p.d

theorem range_last (c : Fin p.d) (t : ℤ) :
    t - p.d < p.last c t ∧ p.last c t ≤ t := by
  have := Int.emod_nonneg (t-c.val) p.hdZ.ne'
  have := Int.emod_lt_of_pos (t-c.val) p.hdZ
  unfold last
  omega

theorem mod_last (c : Fin p.d) (t : ℤ) : (p.d:ℤ) ∣ p.last c t - c.val := by
  refine ⟨(t-c.val)/p.d, ?_⟩
  have := Int.emod_add_mul_ediv (t-c.val) (p.d:ℤ)
  unfold last
  omega

def rem (t : ℤ) : Fin p.d :=
  ⟨(t % p.d).toNat,by
    have := Int.emod_lt_of_pos t p.hdZ
    have := p.hd
    omega⟩

theorem last_succ (c : Fin p.d) (t : ℤ) :
    p.last c (t+1) = if c = p.rem (t+1) then p.last c t+p.d else p.last c t := by
  have h₁ := p.range_last c t
  have h₂ := p.range_last c (t+1)
  have h₃ : (p.d:ℤ) ∣ p.last c (t+1)-p.last c t := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (p.mod_last c (t+1)) (p.mod_last c t)
  have hc : p.last c (t+1) = t+1 ↔ c = p.rem (t+1) := by
    have h : ((p.rem (t+1)).val:ℤ) = (t+1)%p.d := Int.toNat_of_nonneg
      (Int.emod_nonneg _ p.hdZ.ne')
    have h' := Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ c.val) (show (c.val:ℤ) < p.d by omega)
    have h'' := @Int.emod_eq_emod_iff_emod_sub_eq_zero (t+1) p.d c.val
    rw [h'] at h''
    unfold last
    rw [Fin.ext_iff]
    omega
  split
  · have : 0 < p.last c (t+1)-p.last c t := by omega
    have := Int.le_of_dvd this h₃
    omega
  · by_contra hx
    rcases lt_or_gt_of_ne hx with h|h
    · have := Int.le_of_dvd (sub_pos.mpr h) (by rw [← neg_sub]; exact dvd_neg.mpr h₃ :
        (p.d:ℤ) ∣ p.last c t-p.last c (t+1))
      omega
    · have := Int.le_of_dvd (sub_pos.mpr h) h₃
      omega

theorem last_rem (t : ℤ) : p.last (p.rem t) t = t := by
  have h : ((p.rem t).val:ℤ) = t%p.d := Int.toNat_of_nonneg (Int.emod_nonneg _ p.hdZ.ne')
  have he : (t - (p.rem t).val) % (p.d:ℤ) = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by rw [h,Int.emod_emod])
  rw [last,he,sub_zero]

def orient : ℝ := if a*p.d = M then 1 else -1
def shift : ℤ := if a*p.d = M then p.d else 0
def loc (c : Fin p.d) (t : ℤ) : ℤ := a * (p.last c t + p.shift)
def edge (t : ℤ) : Series := p.orient • ∑ c, atom (p.loc c t)

theorem change_edge (t : ℤ) :
    p.edge t - p.edge (t+1) = (1-atom M) * atom (a*(t+1)) := by
  rw [edge,edge,← smul_sub,← sum_sub_distrib,Fintype.sum_eq_single (p.rem (t+1))]
  · have h := p.last_succ (p.rem (t+1)) t
    rw [ite_eq_left rfl,p.last_rem] at h
    have ht : p.last (p.rem (t+1)) t = t+1-p.d := by omega
    rw [loc,loc,ht,p.last_rem,sub_mul,one_mul,atom_mul]
    by_cases hp : a*p.d = M
    · simp only [orient,shift,ite_eq_left hp,one_smul,sub_add_cancel]
      rw [mul_add a (t+1),hp,add_comm M]
    · have he := p.relate.resolve_left hp
      simp only [orient,shift,ite_eq_right hp,add_zero,neg_smul,one_smul,neg_sub]
      rw [mul_sub,he,sub_neg_eq_add,add_comm M]
  · intro c hc
    simp only [loc,p.last_succ c t,ite_eq_right hc,sub_self]

end Step
end
end OddEquation
