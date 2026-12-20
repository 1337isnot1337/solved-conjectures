import Conjectures.GrinshpanRealPart
import Conjectures.GrinshpanClassical

/-!
# Rotated reciprocal-root estimates for the direct flow

For |r| = 1, write e for the reciprocal square root at rz minus
1−z. The index j of centered below is the coefficient of z^(j+1)
in e. Rotation replaces the driver λ by rλ. The estimate is uniform
in the rotation, with δ = 2 − Re(r a₂).
-/

namespace Grinshpan.Flow.Milin
open Finset PowerSeries Filter MeasureTheory Generating Radial
open scoped Topology
noncomputable section

def centered (r : ℂ) (f : Series) (j : ℕ) :=
  r^(j+1) * inverseCoeff f j + if j = 0 then 1 else 0

variable {f : ℝ → Series} {r : ℂ}

private theorem centered_step {t : ℝ} {z : ℕ → ℂ} {l : ℂ}
    (hr : ‖r‖ = 1) (h : Reciprocal (inverseCoeff (f t)) z l) :
    Centered (centered r (f t)) (fun j => r^(j+1)*z j) (r*l) := by
  refine ⟨by rw [norm_mul,hr,h.1,one_mul],?_,fun j => ?_⟩
  · have he := h.2.1
    simp [incoming,centered] at he ⊢
    linear_combination r*he
  have he := h.2.2 j
  cases j with
  | zero =>
    simp [incoming,outgoing,centered] at he ⊢
    linear_combination r^2*he
  | succ i =>
    simp only [incoming,outgoing,centered,Nat.succ_ne_zero,ite_false,add_zero] at he ⊢
    rw [pow_succ r (i+1+1)]
    linear_combination r^(i+1+1)*r*he

private theorem DirectFlow.reciprocal_rates (h : DirectFlow f) :
    ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ z l, Reciprocal (inverseCoeff (f t)) z l ∧
      ∀ j, HasDerivAt (fun x => inverseCoeff (f x) j) (z j) t := by
  have hf := uniform h.ac h.approx
  have reg {g : ℝ → Series} (hg : SeriesAC g) : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → Regular g t :=
    LocallyAC.regular (fun j => (hg j).ac)
  have hn : ∀ᵐ x ∂volume, x ≠ (0:ℝ) := by simp [ae_iff,measure_singleton]
  filter_upwards [h.pde,reg (root_ac hf),reg (reciprocal_ac hf),reg (logarithm_ac hf),hn]
    with t he hc hh hl hn ht
  obtain ⟨l,hu,hp⟩ := he ht
  have hnorm : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1 := by
    filter_upwards [Iio_mem_nhds (lt_of_le_of_ne ht hn)] with x hx
    exact h.normalized hx.le
  obtain ⟨z,hz,hd⟩ := (root_equations (hc ht) (hh ht) (hl ht) hnorm hu hp).2
  exact ⟨z,l,hz,hd⟩

private theorem initial_re {F : Series} (h₀ : constantCoeff F = 0) (h₁ : coeff 1 F = 1)
    (r : ℂ) : (centered r F 0).re = (2-(r*coeff 2 F).re)/2 := by
  rw [centered,reciprocal_one h₀ h₁,pow_one,← mul_div_assoc,mul_neg]
  norm_num
  ring

/-- In degree N = j+1 the multiplier on δ is N−1/2. -/
theorem DirectFlow.real_part (h : DirectFlow f) (hr : ‖r‖ = 1) (j : ℕ) :
    |(centered r (f 0) j).re| ≤ ((j:ℝ)+1/2)*(2-(r*coeff 2 (f 0)).re) := by
  have hh := reciprocal_ac (uniform h.ac h.approx)
  have hc (i : ℕ) : BoundedAC (fun t => centered r (f t) i) :=
    ((BoundedAC.const _).mul (hh (i+1))).add (BoundedAC.const _)
  obtain ⟨h₀,h₁⟩ := h.normalized le_rfl
  refine (centered_estimate (U := fun t => centered r (f t)) hc ?_ j).trans_eq ?_
  · filter_upwards [h.reciprocal_rates] with t ht ht0
    obtain ⟨z,l,hz,hd⟩ := ht ht0
    exact ⟨_,_,centered_step hr hz,fun i => ((hd i).const_mul _).add_const _⟩
  rw [initial_re h₀ h₁]
  ring

theorem DirectFlow.centered_area (h : DirectFlow f) (hr : ‖r‖ = 1) (n : ℕ) :
    ∑ j ∈ range (n+1), (2*(j:ℝ)+1)*‖centered r (f 0) j‖^2 ≤
      2-(r*coeff 2 (f 0)).re := by
  have hh := reciprocal_ac (uniform h.ac h.approx)
  have he := area_energy (U := fun t => inverseCoeff (f t))
    (fun j => hh (j+1)) h.reciprocal_rates n
  rw [remaining,sum_range_succ'] at he
  simp only [deficit,sub_sub_cancel_left,Nat.cast_zero,mul_zero,zero_add,one_mul,
    mul_neg,sum_neg_distrib] at he
  have hn (j : ℕ) : ‖centered r (f 0) (j+1)‖ = ‖inverseCoeff (f 0) (j+1)‖ := by
    simp [centered,norm_pow,hr]
  have hu : ‖centered r (f 0) 0‖^2 =
      ‖inverseCoeff (f 0) 0‖^2 + 1 - (r*coeff 2 (f 0)).re := by
    obtain ⟨h₀,h₁⟩ := h.normalized le_rfl
    have hc : ‖r*inverseCoeff (f 0) 0‖^2 = ‖inverseCoeff (f 0) 0‖^2 := by
      rw [norm_mul,hr,one_mul]
    rw [centered,pow_one,ite_eq_left rfl,← hc,reciprocal_one h₀ h₁,← mul_div_assoc,mul_neg]
    generalize r*coeff 2 (f 0) = a
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im]
    norm_num
    ring
  rw [sum_range_succ',hu]
  simp only [hn,Nat.cast_zero,mul_zero,zero_add,one_mul]
  linarith only [he]

end
end Grinshpan.Flow.Milin
