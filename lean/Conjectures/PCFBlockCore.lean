import Conjectures.PCFBlockMissing

/-! Every rejected neighbor costs at least aQ, either in missing
neighbors or in colors outside the reference list. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}

theorem Rigid.core_size (h : Rigid N A Q a x) (hd : (N x).card ≤ Q)
    (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q) :
    (1-4*a)*Q ≤ ((core N A Q a x).card:ℝ) := by
  have hQ : 0 < (Q:ℝ) := by
    by_contra! bad
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) bad,big]
  let L := N x \ core N A Q a x
  let f (y : V) := ((N x \ N y).card:ℝ) + ((A y \ A x).card:ℝ)
  have gap : a^2*Q ≤ 1/100*a*Q :=
    mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_right small ha.le) hQ.le
  have each (y : V) (hy : y ∈ L) : a*Q ≤ f y := by
    obtain ⟨hn,hc⟩ := mem_sdiff.mp hy
    by_cases e : ((A y \ A x).card:ℝ) ≤ a*Q
    · have hm : ((N y ∩ N x).card:ℝ) < (1-2*a)*Q :=
        lt_of_not_ge fun hi => hc (mem_core.mpr ⟨hn,hi,e⟩)
      have eq := sdiff_size (N x) (N y)
      rw [inter_comm] at eq
      unfold f
      linarith only [gap,mul_pos ha hQ,h.degree,hm,eq,Nat.cast_nonneg (α:=ℝ) (A y \ A x).card]
    unfold f
    exact (lt_of_not_ge e).le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have bound : (L.card:ℝ)*(a*Q) ≤ (13/4)*a^2*(Q:ℝ)^2 := by
    have low := sum_le_sum (s:=L) each
    rw [sum_const,nsmul_eq_mul] at low
    refine low.trans (le_trans ?_ (h.charges hd big))
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
  have sz : (L.card:ℝ) ≤ 13/4*a*Q := by
    apply le_of_mul_le_mul_right _ (mul_pos ha hQ)
    linarith only [bound]
  have eq : (L.card:ℝ) + (core N A Q a x).card = (N x).card :=
    by exact_mod_cast card_sdiff_add_card_eq_card (core_subset (x:=x) (Q:=Q) (a:=a) (N:=N) (A:=A))
  linarith only [sz,eq,gap,mul_pos ha hQ,h.degree]

end
end PCF
