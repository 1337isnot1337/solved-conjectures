import Conjectures.GrinshpanLoewner

/-!
# Removing the affine normalization

Apply the normalized inequality at centers a with nonzero derivative,
using z ↦ a + (1−|a|)z to stay in the disk. Such centers accumulate at
zero by the mean value theorem and injectivity. Pass to the limit in
the finite coefficient inequality. This needs only the classical
one-slit representation and density theorem for the normalized class S.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Finset Metric PowerSeries Filter
open scoped Topology PowerSeries.WithPiTopology
noncomputable section

variable {g : ℂ → ℂ} {P n : ℕ} {a : ℂ}

private theorem regular_points (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : Set.InjOn g (ball 0 1)) :
    ∃ a : ℕ → ℂ, (∀ i, a i ∈ ball (0:ℂ) 1 ∧ deriv g (a i) ≠ 0) ∧
      Tendsto a atTop (𝓝 0) := by
  apply (mem_closure_iff_seq_limit (s:={z | z ∈ ball (0:ℂ) 1 ∧ deriv g z ≠ 0})).mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hu : ball (0:ℂ) r ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  by_contra h
  have hv : Set.EqOn (deriv g) 0 (ball 0 r) := by
    intro z hz
    by_contra hn
    apply h
    refine ⟨z,⟨hu hz,hn⟩,?_⟩
    rw [dist_comm]
    exact (mem_ball.mp hz).trans_le (min_le_left _ _)
  have he : ((r/2:ℝ):ℂ) ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  have hz := mem_ball_self (x:=(0:ℂ)) hr
  have hf := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (hg.mono hu) hv he hz
  exact (by exact_mod_cast (by positivity : (r/2:ℝ) ≠ 0) : ((r/2:ℝ):ℂ) ≠ 0)
    (hi (hu he) (hu hz) hf)

private def zoom (a z : ℂ) := a + ((1-‖a‖:ℝ):ℂ)*z

private theorem zoom_properties (ha : a ∈ ball (0:ℂ) 1) :
    Set.MapsTo (zoom a) (ball 0 1) (ball 0 1) ∧ Function.Injective (zoom a) ∧
    HasDerivAt (zoom a) ((1-‖a‖:ℝ):ℂ) 0 ∧ ((1-‖a‖:ℝ):ℂ) ≠ 0 := by
  have h₁ : 0 < 1-‖a‖ := sub_pos.mpr (by simpa using ha)
  have h₂ : ((1-‖a‖:ℝ):ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  refine ⟨?_,?_,?_,h₂⟩
  · intro z hz
    have h₃ : ‖z‖ < 1 := by simpa using hz
    rw [mem_ball,dist_zero_right,zoom]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h₁.le]
    linarith only [mul_lt_mul_of_pos_left h₃ h₁]
  · exact fun _ _ h => mul_left_cancel₀ h₂ (add_left_cancel h)
  simpa only [zoom,mul_one] using! (((hasDerivAt_id' (0:ℂ)).const_mul
    ((1-‖a‖:ℝ):ℂ)).const_add a)

private theorem zoom_holomorphic (hg : DifferentiableOn ℂ g (ball 0 1))
    (ha : a ∈ ball (0:ℂ) 1) : DifferentiableOn ℂ (fun z => g (zoom a z)) (ball 0 1) :=
  hg.comp (by unfold zoom; fun_prop) (zoom_properties ha).1

private theorem zoom_limit (hg : DifferentiableOn ℂ g (ball 0 1))
    {A : ℕ → ℂ} (ha : Tendsto A atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun i z => g (zoom (A i) z)) g atTop (ball 0 1) := by
  apply isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  have hc := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
  have h₁ : Tendsto (fun p : ℕ × ℂ => A p.1) (atTop ×ˢ 𝓝 z) (𝓝 0) :=
    ha.comp tendsto_fst
  have h₂ : Tendsto (fun p : ℕ × ℂ => p.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have h₃ : Tendsto (fun p : ℕ × ℂ => zoom (A p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := by
    have hs : Continuous (Function.uncurry zoom) := by unfold zoom Function.uncurry; fun_prop
    have hu := (hs.tendsto (0,z)).comp (h₁.prodMk_nhds h₂)
    rw [show Function.uncurry zoom (0,z) = z by simp [Function.uncurry,zoom]] at hu
    exact hu
  exact ((hc.tendsto.comp h₂).prodMk_nhds (hc.tendsto.comp h₃)).mono_right
    (nhds_le_uniformity _)

private theorem regular_bound (h : Density) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : Set.InjOn g (ball 0 1)) (hv : deriv g 0 ≠ 0)
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C (taylor g))‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C (taylor g))‖ := by
  have hf : DifferentiableOn ℂ (normalize g) (ball 0 1) :=
    (hg.sub (differentiableOn_const _)).div_const _
  have hu : Set.InjOn (normalize g) (ball 0 1) := by
    intro a ha b hb he
    apply hi ha hb
    exact sub_left_inj.mp ((div_left_inj' hv).mp he)
  have h₀ : normalize g 0 = 0 := by simp [normalize]
  have h₁ : deriv (normalize g) 0 = 1 := by
    unfold normalize
    rw [deriv_div_const,deriv_sub_const,div_self hv]
  obtain ⟨_,_,ha⟩ := h.approximates hf hu h₀ h₁
  rw [← taylor_comp (hg.analyticAt (ball_mem_nhds 0 zero_lt_one))]
  simp only [taylor_coeff]
  exact ha.normalized_bound hg q hq hn

/-- The full polynomial composition inequality, with the classical
geometric theorem Density as its only external input. -/
theorem Density.grinshpan (h : Density) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : Set.InjOn g (ball 0 1)) (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (g z)) 0 / n.factorial‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖iteratedDeriv k (fun z => q.eval (g z)) 0 / k.factorial‖ := by
  obtain ⟨A,ha,ht⟩ := regular_points hg hi
  have hh : Tendsto (fun i => taylor (fun z => g (zoom (A i) z))) atTop (𝓝 (taylor g)) :=
    (WithPiTopology.tendsto_iff_coeff_tendsto ℂ _ _ _).mpr
      (taylor_limit hg (fun i => zoom_holomorphic hg (ha i).1) (zoom_limit hg ht))
  have hb : ∀ i, ‖coeff n (q.eval₂ C (taylor (fun z => g (zoom (A i) z))))‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C (taylor (fun z => g (zoom (A i) z))))‖ := by
    intro i
    obtain ⟨hu,hv,hd,he⟩ := zoom_properties (ha i).1
    refine regular_bound h (zoom_holomorphic hg (ha i).1) ?_ ?_ q hq hn
    · exact fun _ hx _ hy hxy => hv (hi (hu hx) (hu hy) hxy)
    have ha' : zoom (A i) 0 = A i := by simp [zoom]
    have hs := (hg.differentiableAt (isOpen_ball.mem_nhds (ha i).1)).hasDerivAt
    have hz := hs.comp_of_eq 0 hd ha'.symm
    exact hz.deriv.symm ▸ mul_ne_zero (ha i).2 he
  have he := polynomial_limit hh q hb
  rw [← taylor_comp (hg.analyticAt (ball_mem_nhds 0 zero_lt_one))] at he
  simpa only [taylor_coeff] using he

end
end Grinshpan.Flow.Radial.Loewner
