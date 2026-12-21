import Conjectures.MooreNonlinearPair
import Conjectures.MooreNonlinearIntegral

/-! For small degrees, use the integral trace with the sign of the imbalance.
Each root on the more populous side then gives a small linear factor. -/

namespace MooreGap.Nonlinear
open Finset Real Polynomial

variable {S : Finset ℝ} {z b x e : ℝ}

theorem Geometry.entry (h : Geometry S z b) (hx : x ∈ S) (he : |e| = 1) :
    |imbalance S * x - e * ∑ y ∈ S, y| ≤ (S.card * (16*b)) * width z (e*side x) := by
  rw [imbalance,sum_mul,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y hy => h.pair hx hy he).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]; ring

theorem Geometry.resultant {p : ℤ[X]} (h : Geometry S z b) (r : Factor.Record p S)
    (size : 2 ≤ S.card) (ne : imbalance S ≠ 0) :
    |imbalance S| * log z ≤ S.card * log (S.card * (16*b)) := by
  let e := side (imbalance S)
  have eq : e * imbalance S = |imbalance S| := by
    unfold e side
    split
    next hp => rw [one_mul,abs_of_nonneg hp]
    next hp => rw [neg_one_mul,abs_of_neg (lt_of_not_ge hp)]
  obtain ⟨q,hq⟩ := imbalance_integer S
  have nq : q ≠ 0 := by intro zero; exact ne (by rw [hq,zero,Int.cast_zero])
  have ht : ∃ t : ℤ, e * ∑ x ∈ S, x = (t:ℝ) := by
    obtain ⟨l,hl⟩ := r.valid.trace
    rw [hl]
    rcases side_cases (imbalance S) with h|h
    · exact ⟨l,by rw [show e = 1 from h,one_mul]⟩
    · exact ⟨-l,by rw [show e = -1 from h,neg_one_mul,Int.cast_neg]⟩
  obtain ⟨t,ht⟩ := ht
  have le := log_nonneg (linear_product r size nq t)
  rw [log_prod (fun x hx => abs_ne_zero.mpr (linear_ne r size nq t hx))] at le
  have upper (x : ℝ) (hx : x ∈ S) :
      log |(q:ℝ)*x-t| ≤ log (S.card * (16*b)) - e*side x*log z := by
    have sp : 0 < (S.card:ℝ) := by exact_mod_cast (by omega : 0 < S.card)
    have bp := h.hb
    apply log_control h.hz (by positivity) (by rw [abs_mul,side_abs,side_abs,one_mul])
      (abs_pos.mpr (linear_ne r size nq t hx))
    rw [← hq,← ht]
    exact h.entry hx (side_abs _)
  have summed := le.trans (sum_le_sum upper)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum] at summed
  rw [← eq]
  exact sub_nonneg.mp summed

end MooreGap.Nonlinear
