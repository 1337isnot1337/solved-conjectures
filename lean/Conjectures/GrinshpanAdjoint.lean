import Conjectures.GrinshpanJacobiCurve
import Conjectures.GrinshpanAreaEnergy

/-!
# An adjoint estimate for the centered reciprocal root

At index zero add one to the first coefficient of the reciprocal root.
The incoming value is then 1−λ and the outgoing value is unchanged.
For every prefix, the logarithmic derivative of its negative squared
norm, including the exponential weight, leaves just two boundary terms.
Half the sum of these prefix energies absorbs the errors from replacing
the driver by one in the adjoint equations.
-/

namespace Grinshpan.Flow.Milin
open Finset Jacobi
noncomputable section

def Centered (u z : ℕ → ℂ) (l : ℂ) :=
  ‖l‖ = 1 ∧ incoming 0 (u 0) (z 0) = 1-l ∧ ∀ j,
    incoming (j+1) (u (j+1)) (z (j+1)) = l * outgoing j (u j) (z j)

variable {u z : ℕ → ℂ} {t s : ℝ} {l : ℂ}

def spent (u : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ range (i+1), (2*(j:ℝ)+1)*(deficit (u j)-1)

def spentRate (u z : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ range (i+1), (2*(j:ℝ)+1)*Flow.rate 1 (u j) (z j)

private theorem flux (j : ℕ) (a b : ℂ) :
    (2*(j:ℝ)+1)*(deficit a-1 + Flow.rate 1 a b) =
      ‖outgoing j a b‖^2 - ‖incoming j a b‖^2 := by
  simp only [deficit,Flow.rate,incoming,outgoing,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.natCast_re,Complex.natCast_im,Complex.one_re,
    Complex.one_im]
  ring

private theorem norm_loss (hl : ‖l‖ = 1) : ‖1-l‖^2 = 2*(1-l.re) := by
  have hh := congrArg (· ^ 2) hl
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im] at hh ⊢
  linarith only [hh]

theorem Centered.flux (h : Centered u z l) (i : ℕ) :
    spent u i + spentRate u z i = ‖outgoing i (u i) (z i)‖^2 - 2*(1-l.re) := by
  rw [spent,spentRate,← sum_add_distrib]
  simp only [← mul_add,Milin.flux,sum_sub_distrib]
  rw [sum_range_succ,sum_range_succ' (fun j => ‖incoming j (u j) (z j)‖^2),h.2.1,
    norm_loss h.1]
  simp only [h.2.2,norm_mul,h.1,one_mul]
  ring

def pairing (n : ℕ) (t : ℝ) (u : ℕ → ℂ) :=
  (∑ j ∈ range n, (K n j t + K n (j+1) t)*(u j).re) + K n n t*(u n).re

def pairingRate (n : ℕ) (t : ℝ) (u z : ℕ → ℂ) :=
  (∑ j ∈ range n, ((Jacobi.rate n j t + Jacobi.rate n (j+1) t)*(u j).re +
    (K n j t + K n (j+1) t)*(z j).re)) +
    (Jacobi.rate n n t*(u n).re + K n n t*(z n).re)

private theorem row (n : ℕ) (j : ℕ) (hj : j < n) (t : ℝ) (a b : ℂ) :
    (K n j t + K n (j+1) t)*a.re +
      ((Jacobi.rate n j t + Jacobi.rate n (j+1) t)*a.re + (K n j t + K n (j+1) t)*b.re) =
      K n j t*(incoming j a b).re - K n (j+1) t*(outgoing j a b).re := by
  rw [Jacobi.recurrence hj]
  simp [incoming,outgoing,Complex.mul_re]
  ring

private theorem last_row (n : ℕ) (t : ℝ) (a b : ℂ) :
    K n n t*a.re + (Jacobi.rate n n t*a.re + K n n t*b.re) =
      K n n t*(incoming n a b).re := by
  rw [Jacobi.last]
  simp [incoming,Complex.mul_re]
  ring

theorem Centered.adjoint (h : Centered u z l) (n : ℕ) (t : ℝ) :
    pairing n t u + pairingRate n t u z =
      K n 0 t * (1-l.re) +
      ∑ j ∈ range n, K n (j+1) t * ((l-1)*outgoing j (u j) (z j)).re := by
  have he (j : ℕ) (hj : j ∈ range n) := row n j (mem_range.mp hj) t (u j) (z j)
  rw [pairing,pairingRate,add_add_add_comm,← sum_add_distrib,last_row,sum_congr rfl he,
    sum_sub_distrib,sub_add_eq_add_sub,← sum_range_succ,
    sum_range_succ' (fun j => K n j t*(incoming j (u j) (z j)).re),h.2.1,add_comm,
    add_sub_assoc,← sum_sub_distrib,Complex.sub_re,Complex.one_re]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [h.2.2,sub_mul,one_mul,Complex.sub_re,mul_sub]

private theorem phase_error (hl : ‖l‖ = 1) (hs : |s| ≤ 1) (v : ℂ) :
    s*((l-1)*v).re ≤ 1-l.re + ‖v‖^2/2 := by
  have hv := Complex.abs_re_le_norm ((l-1)*v)
  rw [norm_mul,norm_sub_rev] at hv
  have hh : s*((l-1)*v).re ≤ ‖1-l‖*‖v‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hs hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith only [hh,norm_loss hl,sq_nonneg (‖1-l‖-‖v‖)]

def budget (n : ℕ) (s t : ℝ) (u : ℕ → ℂ) :=
  (2*(n:ℝ)+1)*(u 0).re + (∑ i ∈ range n, spent u i)/2 - s*pairing n t u

def budgetRate (n : ℕ) (s t : ℝ) (u z : ℕ → ℂ) :=
  (2*(n:ℝ)+1)*(z 0).re + (∑ i ∈ range n, spentRate u z i)/2 - s*pairingRate n t u z

theorem Centered.increase (h : Centered u z l) (hs : |s| ≤ 1) (ht : t ≤ 0) (n : ℕ) :
    0 ≤ budget n s t u + budgetRate n s t u z := by
  have hm (j : ℕ) : |s*K n j t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hs (K_bound _ _ ht) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₀ := congrArg Complex.re h.2.1
  simp [incoming] at h₀
  have hz := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (hm 0))
    (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq h.1))
  have hi (j : ℕ) : s * (K n (j+1) t * ((l-1)*outgoing j (u j) (z j)).re) ≤
      2*(1-l.re) + (spent u j + spentRate u z j)/2 := by
    rw [h.flux,← mul_assoc]
    linarith only [phase_error h.1 (hm (j+1)) (outgoing j (u j) (z j))]
  have he := sum_le_sum (s := range n) fun j _ => hi j
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_div,
    sum_add_distrib] at he
  have hp := congrArg (s * ·) (h.adjoint n t)
  have hq := congrArg ((2*(n:ℝ)+1) * ·) h₀
  unfold budget budgetRate
  linarith only [hz,he,hp,hq]

theorem pairing_zero (u : ℕ → ℂ) (n : ℕ) : pairing n 0 u = (u n).re := by
  have he (j : ℕ) (hj : j ∈ range n) : K n j 0 + K n (j+1) 0 = 0 := by
    have := mem_range.mp hj
    rw [K_zero,K_zero,show n-j = n-(j+1)+1 by omega,pow_succ]
    ring
  rw [pairing,sum_eq_zero (fun j hj => by rw [he j hj,zero_mul]),K_zero,
    Nat.sub_self,pow_zero,one_mul,zero_add]

theorem endpoint_bound (u : ℕ → ℂ) (n : ℕ)
    (h : ∀ s : ℝ, |s| ≤ 1 → 0 ≤ budget n s 0 u) :
    |(u n).re| ≤ (2*(n:ℝ)+1)*(u 0).re := by
  have hs : ∑ i ∈ range n, spent u i ≤ 0 := by
    apply sum_nonpos
    intro i _
    apply sum_nonpos
    intro j _
    rw [deficit,sub_right_comm,sub_self,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (sq_nonneg _))
  have hl := h (-1) (by norm_num)
  have hr := h 1 (by norm_num)
  rw [budget,pairing_zero] at hl hr
  exact abs_le.mpr ⟨by linarith only [hs,hl],by linarith only [hs,hr]⟩

end
end Grinshpan.Flow.Milin
