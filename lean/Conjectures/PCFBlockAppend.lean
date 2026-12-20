import Conjectures.PCFBlockOverlap

/-! Double-count edges from a core to the vertices being appended.
The degree budget allows at most 7aQ such vertices. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}

theorem Simple.sum_neighbors (h : Simple N) (S T : Finset V) :
    ∑ x ∈ S, ((N x ∩ T).card:ℝ) = ∑ y ∈ T, ((N y ∩ S).card:ℝ) := by
  have count (W : Finset V) (x : V) :
      ((N x ∩ W).card:ℝ) = ∑ y ∈ W, if y ∈ N x then (1:ℝ) else 0 := by
    rw [show N x ∩ W = W.filter (fun y => y ∈ N x) by ext; simp [and_comm],card_filter]
    simp
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [show y ∈ N x ↔ x ∈ N y from ⟨h.symm,h.symm⟩]

theorem Rigid.append_size (h : Rigid N A Q a x) (hs : Simple N) (hd : ∀ v, (N v).card ≤ Q)
    (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q) (E : Finset V)
    (disj : Disjoint (core N A Q a x) E)
    (inside : ∀ z ∈ E, (1-8*a)*Q ≤ ((N z ∩ core N A Q a x).card:ℝ)) :
    (E.card:ℝ) ≤ 7*a*Q := by
  let S := core N A Q a x
  have outside (y : V) (hy : y ∈ S) : ((N y ∩ E).card:ℝ) ≤ 6*a*Q := by
    have sub : N y ∩ E ⊆ N y \ S := by
      intro z hz
      obtain ⟨hn,he⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨hn,fun h' => disjoint_left.mp disj h' he⟩
    have le : ((N y ∩ E).card:ℝ) ≤ (N y \ S).card := by exact_mod_cast card_le_card sub
    have degree : ((N y).card:ℝ) ≤ Q := by exact_mod_cast hd y
    have lo : (1-6*a)*Q ≤ ((N y ∩ S).card:ℝ) := h.core_inside hd ha small big hy
    linarith only [degree,lo,le,sdiff_size (N y) S]
  have high := sum_le_sum (s:=S) outside
  have low := sum_le_sum (s:=E) inside
  rw [sum_const,nsmul_eq_mul] at high low
  rw [hs.sum_neighbors E S] at low
  have sz : (S.card:ℝ) ≤ Q := by exact_mod_cast (card_le_card core_subset).trans (hd x)
  have pos : 0 < (1-8*a)*Q := by
    have hq : 0 < (Q:ℝ) := by
      by_contra! bad
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) bad,big]
    exact mul_pos (by linarith) hq
  apply le_of_mul_le_mul_right _ pos
  refine low.trans (high.trans ?_)
  refine (mul_le_mul_of_nonneg_right sz (by positivity : 0 ≤ 6*a*Q)).trans ?_
  linarith only [mul_nonneg (show 0 ≤ 1-56*a by linarith)
    (mul_nonneg ha.le (sq_nonneg (Q:ℝ)))]

end
end PCF
