import HookGrid

/-! # The boundary profiles at the two cuts -/

namespace HookAudit.Gaps
open Finset

structure Profile (a q : ℕ) (A : ℕ → ℕ) : Prop where
  ordered : MonotoneOn A (range a)
  sum_le : ∑ i ∈ range a, A i ≤ q

namespace Profile
variable {a q r w : ℕ} {A B : ℕ → ℕ}

theorem split (h : Profile a q A) (r : ℕ) (lt : r < a) :
    r*A 0 + (a-r)*A r ≤ q := by
  have h₁ : ∑ _ ∈ range r, A 0 ≤ ∑ i ∈ range r, A i := by
    apply sum_le_sum
    intro i hi
    exact h.ordered (mem_range.mpr (by omega)) (mem_range.mpr ((mem_range.mp hi).trans lt))
      (Nat.zero_le _)
  have h₂ : ∑ _ ∈ Ico r a, A r ≤ ∑ i ∈ Ico r a, A i := by
    apply sum_le_sum
    intro i hi
    exact h.ordered (mem_range.mpr lt) (mem_range.mpr (mem_Ico.mp hi).2) (mem_Ico.mp hi).1
  have t := Nat.add_le_add h₁ h₂
  rw [sum_const,card_range,sum_const,Nat.card_Ico,smul_eq_mul,smul_eq_mul,
    sum_range_add_sum_Ico A lt.le] at t
  exact t.trans h.sum_le

theorem bottom (h : Profile a q A) (pos : 0 < a) : a*A 0 ≤ q := by
  simpa using h.split 0 pos

theorem third (h : Profile a q A) (pos : 0 < a) (le : 3*r ≤ 2*a) :
    a*(A r+2*A 0) ≤ 3*q := by
  have lt : r < a := by omega
  have v := h.split r lt
  have t := h.ordered (mem_range.mpr pos) (mem_range.mpr lt) (Nat.zero_le _)
  have w := Nat.mul_le_mul_left (2*a-3*r) t
  have e := congrArg (fun x => x * A r) (Nat.sub_add_cancel (Nat.le_of_lt lt))
  have z := congrArg (fun x => x * A r) (Nat.sub_add_cancel le)
  have u := congrArg (fun x => x * A 0) (Nat.sub_add_cancel le)
  nlinarith only [w,e,z,u,v,Nat.zero_le (a*A 0)]

theorem half (h : Profile a q A) (pos : 0 < a) (le : 2*r ≤ a) :
    a*(A r+A 0) ≤ 2*q := by
  have lt : r < a := by omega
  have v := h.split r lt
  have t := h.ordered (mem_range.mpr pos) (mem_range.mpr lt) (Nat.zero_le _)
  have w := Nat.mul_le_mul_left (a-2*r) t
  have e := congrArg (fun x => x * A r) (Nat.sub_add_cancel (Nat.le_of_lt lt))
  have z := congrArg (fun x => x * A r) (Nat.sub_add_cancel le)
  have u := congrArg (fun x => x * A 0) (Nat.sub_add_cancel le)
  nlinarith only [w,e,z,u,v,Nat.zero_le (a*A 0)]

theorem late (h : Profile a q A) (pos : 0 < a) (le : 20*r ≤ 17*a) :
    3*a*(A r+2*A 0) ≤ 20*q := by
  have lt : r < a := by omega
  have v := h.split r lt
  have t := h.ordered (mem_range.mpr pos) (mem_range.mpr lt) (Nat.zero_le _)
  have w := Nat.mul_le_mul_left (17*a-20*r) t
  have e := congrArg (fun x => x * A r) (Nat.sub_add_cancel (Nat.le_of_lt lt))
  have z := congrArg (fun x => x * A r) (Nat.sub_add_cancel le)
  have u := congrArg (fun x => x * A 0) (Nat.sub_add_cancel le)
  nlinarith only [w,e,z,u,v,Nat.zero_le (a*A 0)]

private theorem triangle (h : Profile w q B) (pos : 0 < w) :
    ∃ s R : ℕ, s < w ∧ R+s+B 0+1 = w+B s ∧ R*R+2*w*B 0 ≤ 2*q := by
  obtain ⟨s,hs,small⟩ := exists_min_image (range w) (fun s => w-1-s+B s)
    (nonempty_range_iff.mpr pos.ne')
  have low := h.ordered (mem_range.mpr pos) hs (Nat.zero_le _)
  let R := w-1-s+B s-B 0
  have hs' := mem_range.mp hs
  have eq : R+s+B 0+1 = w+B s := by unfold R; omega
  have rw' : R < w := by
    have m := small 0 (mem_range.mpr pos)
    simp only [Nat.sub_zero] at m
    omega
  have lo : ∑ _ ∈ range (w-R), B 0 ≤ ∑ i ∈ range (w-R), B i := by
    apply sum_le_sum
    intro i hi
    exact h.ordered (mem_range.mpr pos) (mem_range.mpr (by have := mem_range.mp hi; omega))
      (Nat.zero_le _)
  have hi : ∑ i ∈ range R, (B 0+1+i) ≤ ∑ i ∈ Ico (w-R) w, B i := by
    rw [sum_Ico_eq_sum_range,show w-(w-R) = R by omega]
    apply sum_le_sum
    intro i hi
    have t := mem_range.mp hi
    have m := small (w-R+i) (mem_range.mpr (by omega))
    omega
  have total := Nat.add_le_add lo hi
  rw [sum_range_add_sum_Ico B (by omega)] at total
  have bound := total.trans h.sum_le
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_const,card_range,
    smul_eq_mul] at bound
  have formula : (∑ i ∈ range R, i)*2 + R = R*R := by
    rw [sum_range_id_mul_two]
    rcases Nat.eq_zero_or_pos R with z|z
    · simp [z]
    have a := congrArg (fun x => R*x) (Nat.sub_add_cancel z)
    simpa [Nat.mul_add] using a
  have aux := congrArg (fun x => x * B 0) (Nat.sub_add_cancel rw'.le)
  exact ⟨s,R,hs',eq,by nlinarith only [bound,formula,aux,Nat.zero_le R]⟩

theorem maximum (h : Profile w q B) (pos : 19 ≤ w) (short : 5*q < w*w) :
    ∃ s, s < w ∧ w < 5*s ∧
      5*w*w + 6*w*(B s + 2*B 0) ≤ 6*w*(s+1) + 18*q ∧
      4*w*(B s + B 0) ≤ 8*q + w*w := by
  obtain ⟨s,R,l,e,t⟩ := h.triangle (by omega)
  have link := Nat.mul_le_mul_left w e.le
  have link' := Nat.mul_le_mul_left w e.ge
  have low := h.ordered (mem_range.mpr (by omega)) (mem_range.mpr l) (Nat.zero_le _)
  have len : w < 5*s := by
    by_contra! z
    have a : 3*w ≤ 5*R := by omega
    have b := Nat.mul_le_mul a a
    nlinarith
  refine ⟨s,l,len,?_,?_⟩
  · nlinarith [two_mul_le_add_sq (3*R) w]
  nlinarith [two_mul_le_add_sq (2*R) w]

end Profile
end HookAudit.Gaps
