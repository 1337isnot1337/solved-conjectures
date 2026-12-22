import Conjectures.GrinshpanSlitPlane

/-!
# Elementary slit maps

The map E(z) = λ⁻¹ K⁻¹(a K(λz)) is a univalent self-map of the disk
with derivative a at zero. Taking λ = −exp(−iθ) aligns the omitted
segment with the ray of argument θ.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric Set Function
open scoped Topology
noncomputable section

variable {z l : ℂ} {a s : ℝ}

def elementary (l : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  l⁻¹ * invFunOn koebeMap (ball 0 1) ((a:ℂ)*koebeMap (l*z))

theorem unit_mul (hl : ‖l‖ = 1) (hz : z ∈ ball (0:ℂ) 1) : l*z ∈ ball (0:ℂ) 1 := by
  rwa [mem_ball_zero_iff,norm_mul,hl,one_mul,← mem_ball_zero_iff]

theorem unit_ne (hl : ‖l‖ = 1) : l ≠ 0 := norm_pos_iff.mp (hl ▸ zero_lt_one)

theorem elementary_spec (hl : ‖l‖ = 1) (ha : a ∈ Ioc (0:ℝ) 1)
    (hz : z ∈ ball (0:ℂ) 1) :
    elementary l a z ∈ ball (0:ℂ) 1 ∧
    koebeMap (l * elementary l a z) = (a:ℂ)*koebeMap (l*z) := by
  have hs := koebe_scale ha (w:=koebeMap (l*z)) ⟨_,unit_mul hl hz,rfl⟩
  rw [elementary,mul_inv_cancel_left₀ (unit_ne hl)]
  exact ⟨unit_mul (by rw [norm_inv,hl,inv_one]) (invFunOn_mem hs),invFunOn_eq hs⟩

theorem elementary_one (hl : ‖l‖ = 1) (hz : z ∈ ball (0:ℂ) 1) :
    elementary l 1 z = z := by
  rw [elementary,Complex.ofReal_one,one_mul,
    koebeMap_injective.leftInvOn_invFunOn (unit_mul hl hz),inv_mul_cancel_left₀ (unit_ne hl)]

theorem elementary_zero (l : ℂ) (a : ℝ) : elementary l a 0 = 0 := by
  have he : koebeMap 0 = 0 := by simp [koebeMap]
  have hu := koebeMap_injective.leftInvOn_invFunOn (mem_ball_self zero_lt_one)
  rw [he] at hu
  rw [elementary,mul_zero,he,mul_zero,hu,mul_zero]

theorem elementary_disk (hl : ‖l‖ = 1) (ha : a ∈ Ioc (0:ℝ) 1) :
    DiskMap (elementary l a) 1 := by
  constructor
  · have hf : DifferentiableOn ℂ (fun z => koebeMap (l*z)) (ball 0 1) :=
      koebeMap_holomorphic.comp (by fun_prop) fun _ => unit_mul hl
    exact (differentiableOn_const l⁻¹).mul (koebe_disk.inverse.comp (hf.const_mul (a:ℂ))
      fun _ hz => koebe_scale ha ⟨_,unit_mul hl hz,rfl⟩)
  intro x hx y hy he
  have hx' := (elementary_spec hl ha hx).2
  rw [he,(elementary_spec hl ha hy).2] at hx'
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.1.ne'
  exact mul_left_cancel₀ (unit_ne hl)
    (koebeMap_injective (unit_mul hl hx) (unit_mul hl hy) (mul_left_cancel₀ hn hx'.symm))

theorem elementary_linear (hl : ‖l‖ = 1) (ha : a ∈ Ioc (0:ℝ) 1) :
    deriv (elementary l a) 0 = (a:ℂ) := by
  have hk : HasDerivAt koebeMap 1 0 := by
    simpa using koebe_derivative (mem_ball_self zero_lt_one)
  have hd := ((elementary_disk hl ha).hol.differentiableAt
    (ball_mem_nhds 0 zero_lt_one)).hasDerivAt
  have he : (fun z => koebeMap (l*elementary l a z)) =ᶠ[𝓝 0]
      (fun z => (a:ℂ)*koebeMap (l*z)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact (elementary_spec hl ha hz).2
  have h₁ := (show HasDerivAt koebeMap 1 (l*elementary l a 0) by
    rwa [elementary_zero,mul_zero]).comp 0 (hd.const_mul l)
  have h₂ := ((show HasDerivAt koebeMap 1 (l*0) by rwa [mul_zero]).comp 0
    ((hasDerivAt_id' (0:ℂ)).const_mul l)).const_mul (a:ℂ)
  have hu := h₁.unique (h₂.congr_of_eventuallyEq he)
  simp only [one_mul,mul_one] at hu
  exact mul_left_cancel₀ (unit_ne hl) (hu.trans (mul_comm _ _))

theorem elementary_omitted (hl : ‖l‖ = 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ ball (0:ℂ) 1) (hn : z ∉ elementary l (contraction s) '' ball 0 1) :
    ∃ t ∈ Ico s 1, l*z = -(t:ℂ) := by
  apply koebe_omitted hs (unit_mul hl hz)
  rintro ⟨w,hw,he⟩
  have hm : l⁻¹*w ∈ ball (0:ℂ) 1 := unit_mul (by rw [norm_inv,hl,inv_one]) hw
  refine hn ⟨_,hm,?_⟩
  obtain ⟨h₁,h₂⟩ := elementary_spec hl (Ioo_subset_Ioc_self (contraction_mem hs)) hm
  have ha : (contraction s:ℂ) ≠ 0 := by exact_mod_cast (contraction_mem hs).1.ne'
  rw [mul_inv_cancel_left₀ (unit_ne hl),he,mul_div_cancel₀ _ ha] at h₂
  exact mul_left_cancel₀ (unit_ne hl) (koebeMap_injective (unit_mul hl h₁) (unit_mul hl hz) h₂)

theorem elementary_cover (hs : s ∈ Ioo (0:ℝ) 1) (θ : ℝ) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ ∀ z ∈ ball (0:ℂ) 1,
      z ∉ elementary l (contraction s) '' ball 0 1 → ∃ t ∈ Ico s 1, z = circleMap 0 t θ := by
  let u := Complex.exp ((θ:ℂ)*Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hl : ‖-u⁻¹‖ = 1 := by rw [norm_neg,norm_inv,hu,inv_one]
  refine ⟨_,hl,fun z hz hn => ?_⟩
  obtain ⟨t,ht,he⟩ := elementary_omitted hl hs hz hn
  refine ⟨t,ht,?_⟩
  apply mul_left_cancel₀ (unit_ne hl)
  rw [he,circleMap_zero]
  change -(t:ℂ) = -u⁻¹ * ((t:ℂ)*u)
  rw [neg_mul,mul_comm (t:ℂ),inv_mul_cancel_left₀ (unit_ne hu)]

end
end Grinshpan.Flow.Radial.Loewner
