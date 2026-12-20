import Conjectures.GrinshpanExhaustion
import Conjectures.GrinshpanSchwarzLimit
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Approximation on compact subsets by finite slit compositions

For a target g and a slit composition f whose image contains g(D),
U = f⁻¹ ∘ g is a disk self-map fixing zero. If both maps have positive
real derivative at zero, closeness of their derivatives controls the
error f−g on every smaller disk.
-/

namespace Grinshpan.Flow.Radial.Loewner.SlitWord
open Metric Set Function Filter
open scoped Topology
noncomputable section

variable {f g : ℂ → ℂ} {a b R η : ℝ}

theorem approximation_error (h : SlitWord f a) (hg : DiskMap g 1)
    (h₀ : g 0 = 0) (h₁ : deriv g 0 = (b:ℂ)) (hb : 0 < b)
    (hi : g '' ball 0 1 ⊆ f '' ball 0 1) (hη : 0 < η) (ha : a < b+b*η)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖f z - g z‖ ≤ 4*η/(1-‖z‖)^2 := by
  let u := invFunOn f (ball 0 1) ∘ g
  have hu : DifferentiableOn ℂ u (ball 0 1) :=
    h.disk.inverse.comp hg.hol fun _ hx => hi ⟨_,hx,rfl⟩
  have hm : MapsTo u (ball 0 1) (ball 0 1) := fun _ hx => invFunOn_mem (hi ⟨_,hx,rfl⟩)
  have hu₀ : u 0 = 0 := by
    unfold u
    rw [Function.comp_apply,h₀]
    simpa [h.center] using h.disk.inj.leftInvOn_invFunOn (mem_ball_self zero_lt_one)
  have hu₁ : deriv u 0 = ((b/a:ℝ):ℂ) := by
    have he : g =ᶠ[𝓝 0] f ∘ u := by
      filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with x hx
      exact (invFunOn_eq (hi ⟨x,hx,rfl⟩)).symm
    have hd := h.disk.hol.differentiableAt (ball_mem_nhds 0 zero_lt_one)
    rw [he.deriv_eq,deriv_comp _ (by rwa [hu₀]) (hu.differentiableAt
      (ball_mem_nhds 0 zero_lt_one)),hu₀,h.linear] at h₁
    rw [Complex.ofReal_div,eq_div_iff (by exact_mod_cast h.scale.1.ne' : (a:ℂ) ≠ 0),mul_comm]
    exact h₁
  have hba : b ≤ a := by
    have hh := h.disk.radius hg.hol one_pos one_pos (h₀.trans h.center.symm) hi
    rwa [h.linear_norm,h₁,Complex.norm_real,Real.norm_of_nonneg hb.le,mul_one,mul_one] at hh
  have hd : 1-b/a ∈ Icc 0 η := by
    refine ⟨sub_nonneg.mpr ((div_le_one h.scale.1).mpr hba),?_⟩
    rw [sub_le_comm,le_div_iff₀ h.scale.1]
    linarith only [ha,mul_le_mul_of_nonneg_right hba hη.le]
  have hw := schwarz_composition h.disk.hol h.maps hu hm hu₀ hu₁ hd hη hz
  have he : f (u z) = g z := invFunOn_eq (hi ⟨_,mem_ball_zero_iff.mpr hz,rfl⟩)
  rwa [he] at hw

theorem exhaustion_limit (h : DiskMap g R) (hR : 1 < R) (hg : MapsTo g (ball 0 1) (ball 0 1))
    (h₀ : g 0 = 0) (h₁ : deriv g 0 = (b:ℂ)) (hb : 0 < b) :
    ∃ (F : ℕ → ℂ → ℂ) (a : ℕ → ℝ), (∀ i, SlitWord (F i) (a i)) ∧
      TendstoLocallyUniformlyOn F g atTop (ball 0 1) := by
  let η := fun i : ℕ => 1/((i:ℝ)+1)
  have hη (i : ℕ) : 0 < η i := by unfold η; positivity
  choose F a hF hi ha using fun i => exhaustion h hR hg h₀ (mul_pos hb (hη i))
  refine ⟨F,a,hF,isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_⟩
  intro z hz
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hfst : Tendsto (fun p : ℕ × ℂ => η p.1) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst
  have hsnd : Tendsto (fun p : ℕ × ℂ => p.2) l (𝓝 z) := tendsto_snd
  have hc := (h.hol.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))).continuousAt
  have ht := hc.tendsto.comp hsnd
  have hw : Tendsto (fun p : ℕ × ℂ => F p.1 p.2 - g p.2) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn := (sub_pos.mpr (mem_ball_zero_iff.mp hz)).ne'
    have hp := (hfst.const_mul 4).div ((hsnd.norm.const_sub 1).pow 2) (pow_ne_zero 2 hn)
    rw [mul_zero,zero_div] at hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hsnd.eventually (isOpen_ball.mem_nhds hz)] with p hp
    have hv := ha p.1
    rw [h₁,Complex.norm_real,Real.norm_of_nonneg hb.le] at hv
    exact (hF p.1).approximation_error (h.mono hR.le) h₀ h₁ hb (hi p.1)
      (hη p.1) hv (mem_ball_zero_iff.mp hp)
  have hv : Tendsto (fun p : ℕ × ℂ => F p.1 p.2) l (𝓝 (g z)) := by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hw.add ht
  exact (ht.prodMk_nhds hv).mono_right (nhds_le_uniformity _)

end
end Grinshpan.Flow.Radial.Loewner.SlitWord
