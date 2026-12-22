import Conjectures.GrinshpanMilinEnergy

/-!
# An area inequality along the logarithmic flow

Write Uⱼ for coefficient j+1 of the reciprocal of the square root.
The derivative of exp(t) times 1 - ∑(2j+1)|Uⱼ|² is a single
nonnegative boundary term.
-/

namespace Grinshpan.Flow.Milin
open Finset Generating MeasureTheory Filter Real
open scoped Topology
noncomputable section

def incoming (j : ℕ) (u z : ℂ) := ((j:ℂ)+1)*u + z
def outgoing (j : ℕ) (u z : ℂ) := (j:ℂ)*u - z

def Reciprocal (u z : ℕ → ℂ) (l : ℂ) :=
  ‖l‖ = 1 ∧ incoming 0 (u 0) (z 0) = -l ∧ ∀ j,
    incoming (j+1) (u (j+1)) (z (j+1)) = l * outgoing j (u j) (z j)

private theorem identity (j : ℕ) (u z : ℂ) :
    (2*(j:ℝ)+1)*(deficit u-1 + rate 1 u z) =
      deficit (incoming j u z) - deficit (outgoing j u z) := by
  simp only [deficit,rate,incoming,outgoing,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.natCast_re,Complex.natCast_im,Complex.one_re,
    Complex.one_im]
  ring

def remaining (u : ℕ → ℂ) (n : ℕ) :=
  1 + ∑ j ∈ range (n+1), (2*(j:ℝ)+1)*(deficit (u j)-1)

private theorem last {u z : ℕ → ℂ} {l : ℂ} (h : Reciprocal u z l) (n : ℕ) :
    remaining u n + (∑ j ∈ range (n+1), (2*(j:ℝ)+1)*rate 1 (u j) (z j)) =
      ‖outgoing n (u n) (z n)‖^2 := by
  have hz : deficit (incoming 0 (u 0) (z 0)) = 0 := by
    rw [h.2.1,deficit,norm_neg,h.1]; norm_num
  rw [remaining,add_assoc,← sum_add_distrib]
  simp only [← mul_add,identity,sum_sub_distrib]
  rw [sum_range_succ',hz,add_zero,sum_range_succ (fun j => deficit (outgoing j (u j) (z j)))]
  simp only [h.2.2,phase h.1,← sub_sub,sub_self]
  unfold deficit
  ring

private def areaPotential (U : ℝ → ℕ → ℂ) (n : ℕ) (t : ℝ) :=
  exp t * remaining (U t) n

theorem area_energy {U : ℝ → ℕ → ℂ} (hb : ∀ j, BoundedAC (fun t => U t j))
    (he : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ z l, Reciprocal (U t) z l ∧
      ∀ j, HasDerivAt (fun x => U x j) (z j) t) (n : ℕ) :
    0 ≤ remaining (U 0) n := by
  suffices hh : 0 ≤ areaPotential U n 0 by simpa [areaPotential] using hh
  apply nonnegative
  · intro x hx
    have hc (r : ℝ) : AbsolutelyContinuousOnInterval (fun _ => r) x 0 :=
      (LipschitzWith.const r).lipschitzOnWith.absolutelyContinuousOnInterval
    have ha := (Real.contDiff_exp (n := 1)).contDiffOn (s := Set.uIcc x 0)
    exact ha.absolutelyContinuousOnInterval.mul ((hc 1).add
      (ac_sum (range (n+1)) (fun j t => (2*(j:ℝ)+1)*(deficit (U t j)-1))
        fun j _ => (hc _).mul (((hb j).deficit_ac hx).sub (hc 1))))
  · have hterm (j : ℕ) (_ : j ∈ range (n+1)) : Tendsto (fun t =>
        (2*(j:ℝ)+1)*(exp t*(deficit (U t j)-1))) atBot (𝓝 0) := by
      have ht := tendsto_exp_atBot.zero_mul_isBoundedUnder_le (g := fun t => deficit (U t j))
        (hb j).deficit_bounded
      simpa only [sub_zero,mul_zero,mul_sub,mul_one] using
        (ht.sub tendsto_exp_atBot).const_mul (2*(j:ℝ)+1)
    have hh := tendsto_exp_atBot.add (tendsto_finsetSum _ hterm)
    simp only [sum_const_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards with t
    rw [areaPotential,remaining,mul_add,mul_one,mul_sum]
    exact congrArg (exp t + ·) (sum_congr rfl fun j _ => mul_left_comm _ _ _)
  · filter_upwards [he] with t ht ht0
    obtain ⟨z,l,hr,hz⟩ := ht ht0
    have hd : HasDerivAt (fun x => remaining (U x) n)
        (∑ j ∈ range (n+1), (2*(j:ℝ)+1)*rate 1 (U t j) (z j)) t := by
      unfold remaining
      apply HasDerivAt.const_add
      apply HasDerivAt.fun_sum
      intro j _
      have h : HasDerivAt (fun x => U x j) ((1:ℝ) • z j) t := by
        rw [one_smul]
        exact hz j
      exact ((deficit_deriv h).sub_const 1).const_mul _
    have hder := ((Real.hasDerivAt_exp t).mul hd).deriv
    rw [← mul_add,last hr] at hder
    rw [show deriv (areaPotential U n) t = _ from hder]
    positivity

theorem area {U : ℝ → ℕ → ℂ} (hb : ∀ j, BoundedAC (fun t => U t j))
    (he : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ z l, Reciprocal (U t) z l ∧
      ∀ j, HasDerivAt (fun x => U x j) (z j) t) :
    Root.Area (-(U 0 0)) (PowerSeries.mk fun j => U 0 (j+1)) := by
  intro n
  have h := area_energy hb he n
  rw [remaining,sum_range_succ'] at h
  simp only [deficit,sub_sub_cancel_left,Nat.cast_zero,mul_zero,zero_add,one_mul,
    mul_neg, sum_neg_distrib] at h
  simp only [PowerSeries.coeff_mk,norm_neg]
  rw [mul_comm,mul_sum]
  have hs : (∑ j ∈ range n, 3*‖U 0 (j+1)‖^2) ≤
      ∑ j ∈ range n, (2*((j+1:ℕ):ℝ)+1)*‖U 0 (j+1)‖^2 := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  linarith

end
end Grinshpan.Flow.Milin
