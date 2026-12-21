import Conjectures.GrinshpanCutoffs
import Conjectures.GrinshpanExtremal

/-!
# The remaining small-loss ranges

For the fifth quadratic coefficient, an elementary consequence of the
reciprocal square-root area inequality suffices to reach |a₂| ≤ 19/10.
Equality |a₂| = 2 is covered separately by the rotated Koebe identity.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {F : ℝ → Series}

private theorem low_product (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    coeff 5 (remainder f (rev f) 2 1) =
      3*coeff 2 f^2*coeff 3 f - first f^2 - recip f 4 := by
  have he := congrArg (coeff 5) (equation h₀ h₁)
  have hq : recip f 1 = coeff 2 f := by
    rw [recip.eq_1 f 1]
    simp [Radial.zero h₁]
  have hu : recip f 2 = coeff 3 f - coeff 2 f ^ 2 := by
    rw [recip.eq_1 f 2]
    norm_num [Fin.sum_univ_succ,Radial.zero h₁,hq,sq]
  have hv : recip f 3 = coeff 4 f - 2*coeff 2 f*coeff 3 f + coeff 2 f ^ 3 := by
    rw [recip.eq_1 f 3]
    norm_num [Fin.sum_univ_succ,Radial.zero h₁,hq,hu]
    ring
  rw [quadratic_coeff h₀ h₁ (by decide)]
  norm_num [first,sq,coeff_X,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,coeff_J,h₀,h₁,Radial.zero h₁,hq,hu,hv] at he ⊢
  linear_combination -he

private theorem low_four (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    -recip f 4 = 2*(coeff 2 (Milin.tail f)-coeff 2 f/2*coeff 1 (Milin.tail f)) +
      coeff 0 (Milin.tail f)^2 := by
  have he : reciprocal f ^ 2 = 1 - J f := by
    calc
      _ = (1-J f)*(reciprocal f * root f) := by rw [reciprocal]; ring
      _ = _ := by rw [reciprocal_mul h₀ h₁,mul_one]
  have h := congrArg (coeff 4) he
  have hi : coeff 1 (reciprocal f) = -coeff 2 f / 2 := reciprocal_one h₀ h₁
  norm_num [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,reciprocal_zero h₀ h₁,hi,coeff_J] at h
  norm_num [Milin.tail,inverseCoeff]
  linear_combination -h

private theorem fourth_norm (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1)
    (ha : Root.Area (coeff 2 f / 2) (Milin.tail f)) : ‖recip f 4‖ ≤ 3/2 := by
  have h := ha 3
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero] at h
  let a := ‖coeff 2 f / 2‖
  let x := ‖coeff 0 (Milin.tail f)‖
  let y := ‖coeff 1 (Milin.tail f)‖
  let z := ‖coeff 2 (Milin.tail f)‖
  change (0 + x^2 + y^2 + z^2)*3 ≤ 1-a^2 at h
  have hs : x^2 ≤ 1/3 := by nlinarith [sq_nonneg a,sq_nonneg y,sq_nonneg z]
  have ht : (z+a*y)^2 ≤ 1/3 := by
    have hu : 3*(y^2+z^2) ≤ 1-a^2 := by nlinarith [sq_nonneg x]
    nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+a^2 by positivity),
      sq_nonneg (y-a*z),sq_nonneg (a^2)]
  have hh : z+a*y ≤ 7/12 := by nlinarith only [ht]
  rw [← norm_neg,low_four h₀ h₁]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat,norm_pow]
  have hv := norm_sub_le (coeff 2 (Milin.tail f)) (coeff 2 f/2 * coeff 1 (Milin.tail f))
  rw [norm_mul] at hv
  unfold x at hs
  unfold z a y at hh
  linarith only [hv,hs,hh]

theorem fifth (h : DirectFlow F) (ha : ‖coeff 2 (F 0)‖ ≤ 19/10) : Bound (F 0) 2 5 := by
  obtain ⟨_,_,hh⟩ := h.approx 0 le_rfl
  obtain ⟨h₀,h₁⟩ := hh.normalized
  have hu := fourth_norm h₀ h₁ (h.estimates le_rfl).area
  have hb : ‖coeff 3 (F 0)‖ ≤ 3 := by simpa using direct_bound (direct_major h) 3
  have hc := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ha 2) (by norm_num : (0:ℝ) ≤ 3))
    hb (norm_nonneg _) (by norm_num)
  rw [Bound,low_product h₀ h₁,explicit (by decide) (by decide)]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (norm_sub_le _ _) hu) ?_)
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  norm_num [weight,Nat.factorial]
  linarith only [hc,pow_le_pow_left₀ (norm_nonneg _) (first_norm hh) 2]

/-- The residual near-Koebe cases, all with positive δ. -/
structure Narrow (f : Series) : Prop where
  quadratic : ∀ m : ℕ, 5 ≤ m → m ≤ 10 → 0 < 2-‖coeff 2 f‖ →
    (m = 5 → 2-‖coeff 2 f‖ < 1/10) →
    (2-‖coeff 2 f‖)*((m:ℝ)^2-1) < 12 → Bound f 2 m
  cubic : ∀ m : ℕ, 6 ≤ m → m < 24 → 0 < 2-‖coeff 2 f‖ →
    (2-‖coeff 2 f‖)*((m:ℝ)^2-4) < 20 → Bound f 3 m
  single : ∀ m : ℕ, 11 ≤ m → 0 < 2-‖coeff 2 f‖ →
    (2-‖coeff 2 f‖)*((m:ℝ)+17)*(m+1) < 36 → Single f m

theorem narrow_polynomial {n p : ℕ} (h : DirectFlow F) (hr : Narrow (F 0))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ p) (hn : p < n) :
    ‖coeff n (q.eval₂ C (F 0))‖ ≤
      ∑ k ∈ Icc 1 p, weight n p k * ‖coeff k (q.eval₂ C (F 0))‖ := by
  have hu : ‖coeff 2 (F 0)‖ ≤ 2 := by simpa using direct_bound (direct_major h) 2
  rcases hu.eq_or_lt with he|he
  · exact extremal_polynomial h he q hq hn
  have hd := sub_pos.mpr he
  apply near_polynomial h _ q hq hn
  refine ⟨fun m hm ht hx => ?_,fun m hm ht => hr.cubic m hm ht hd,fun m hm => hr.single m hm hd⟩
  by_cases hp : m = 5
  · subst m
    by_cases ha : ‖coeff 2 (F 0)‖ ≤ 19/10
    · exact fifth h ha
    exact hr.quadratic _ hm ht hd (fun _ => by linarith only [ha]) hx
  exact hr.quadratic _ hm ht hd (fun h => (hp h).elim) hx

end
end Grinshpan.Linear
