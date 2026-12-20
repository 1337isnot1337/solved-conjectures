import Conjectures.GrinshpanSlitSegment

/-!
# Concatenating slit segments

We keep a Lipschitz bound for each coefficient on the partial interval.
The maximum of two bounds works after joining at a common value. The
control may jump at the junction, where the direct equation is needed
only almost everywhere.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric MeasureTheory Set PowerSeries Filter
open scoped Topology NNReal
noncomputable section

private structure PartialFlow (G : ℝ → PowerSeries ℂ) (d : ℝ → ℂ) (b : ℝ) : Prop where
  initial : G 0 = X
  normal : ∀ x ∈ Icc 0 b, constantCoeff (G x) = 0 ∧ coeff 1 (G x) = 1
  lipschitz : ∀ n, ∃ K, LipschitzOnWith K (fun x => coeff n (G x)) (Icc 0 b)
  valid : ∀ᵐ x ∂volume, x ∈ Ioo 0 b → ‖d x‖ = 1 ∧
    (1-C (d x*((1-x:ℝ):ℂ))*G x)*velocity G x = -(C (2*d x)*G x^2)

variable {G W : ℝ → PowerSeries ℂ} {d : ℝ → ℂ} {b c : ℝ} {D : PowerSeries ℂ} {l : ℂ}

private theorem combined {F : ℝ → ℂ} {K : ℝ≥0}
    (hf : LipschitzOnWith K F (Icc 0 b)) (hg : LipschitzOnWith K F (Icc b c)) :
    LipschitzOnWith K F (Icc 0 c) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm,dist_comm x]
    exact this y hy x hx (le_of_not_ge hxy)
  rcases le_total y b with h|h
  · exact hf.dist_le_mul _ ⟨hx.1,hxy.trans h⟩ _ ⟨hy.1,h⟩
  rcases le_total b x with h'|h'
  · exact hg.dist_le_mul _ ⟨h',hx.2⟩ _ ⟨h,hy.2⟩
  refine (dist_triangle _ (F b) _).trans ?_
  have ht := add_le_add
    (hf.dist_le_mul x ⟨hx.1,h'⟩ b ⟨hx.1.trans h',le_rfl⟩)
    (hg.dist_le_mul b ⟨le_rfl,h.trans hy.2⟩ y ⟨h,hy.2⟩)
  refine ht.trans_eq ?_
  rw [← mul_add,Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h'),
    abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr hxy)]
  ring

private theorem local_velocity {x : ℝ} (he : G =ᶠ[𝓝 x] W) :
    velocity G x = velocity W x := by
  ext n
  rw [velocity,velocity,coeff_mk,coeff_mk]
  exact (he.fun_comp (coeff n)).deriv_eq

private theorem PartialFlow.join (h : PartialFlow G d b) (hw : ImplicitFlow D l W b 1)
    (hl : ‖l‖ = 1) (he : G b = W b) (hb : 0 ≤ b) (hc : c ∈ Icc b 1) :
    ∃ F u, PartialFlow F u c ∧ F c = W c := by
  let F := fun x => if x ≤ b then G x else W x
  let u := fun x => if x ≤ b then d x else -l
  have h₁ {x : ℝ} (hx : x ≤ b) : F x = G x := ite_eq_left hx
  have h₂ {x : ℝ} (hx : b ≤ x) : F x = W x := by
    rcases hx.eq_or_lt with h₀|h₀
    · subst x
      exact (h₁ le_rfl).trans he
    exact ite_eq_right (not_le_of_gt h₀)
  refine ⟨F,u,⟨(h₁ hb).trans h.initial,?_,?_,?_⟩,h₂ hc.1⟩
  · intro x hx
    rcases le_total x b with hxb|hxb
    · rw [h₁ hxb]
      exact h.normal x ⟨hx.1,hxb⟩
    rw [h₂ hxb]
    exact hw.normalized ⟨hxb,hx.2.trans hc.2⟩
  · intro n
    obtain ⟨K,hK⟩ := h.lipschitz n
    obtain ⟨L,hL⟩ := (hw.smooth n).exists_lipschitzOnWith (by decide)
      (convex_Icc _ _) isCompact_Icc
    refine ⟨max K L,combined (b:=b) ?_ ?_⟩
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [h₁ hx.2,h₁ hy.2]
      exact (hK.weaken (le_max_left K L)).dist_le_mul _ hx _ hy
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [h₂ hx.1,h₂ hy.1]
    exact ((hL.mono (Icc_subset_Icc_right hc.2)).weaken (le_max_right K L)).dist_le_mul _ hx _ hy
  have hn : ∀ᵐ x ∂volume, x ≠ b := by simp [ae_iff,measure_singleton]
  filter_upwards [hn,h.valid] with x hx hv hxc
  rcases lt_or_gt_of_ne hx with hxb|hxb
  · have heq : F =ᶠ[𝓝 x] G := (gt_mem_nhds hxb : ∀ᶠ y in 𝓝 x, y < b).mono
      fun _ hy => h₁ hy.le
    rw [show u x = d x from ite_eq_left hxb.le,h₁ hxb.le,local_velocity heq]
    exact hv ⟨hxc.1,hxb⟩
  have heq : F =ᶠ[𝓝 x] W := (lt_mem_nhds hxb : ∀ᶠ y in 𝓝 x, b < y).mono
    fun _ hy => h₂ hy.le
  rw [show u x = -l from ite_eq_right (not_le_of_gt hxb),h₂ hxb.le,local_velocity heq,norm_neg]
  exact ⟨hl,hw.equation_deriv ⟨hxb,hxc.2.trans_le hc.2⟩⟩

private theorem PartialFlow.full (h : PartialFlow G d 1) : Direct G d := by
  have hn : ∀ᵐ x ∂volume, x ≠ (1:ℝ) := by simp [ae_iff,measure_singleton]
  refine ⟨h.initial,fun x hx => (h.normal x hx).1,fun x hx => (h.normal x hx).2,?_,?_,?_⟩
  · intro n
    obtain ⟨K,hK⟩ := h.lipschitz n
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=K)
    rwa [uIcc_of_le zero_le_one]
  · filter_upwards [hn,h.valid] with x hx hv ht
    exact (hv ⟨ht.1,lt_of_le_of_ne ht.2 hx⟩).1
  filter_upwards [hn,h.valid] with x hx hv ht
  exact (hv ⟨ht.1,lt_of_le_of_ne ht.2 hx⟩).2

namespace SlitWord
variable {f : ℂ → ℂ} {a : ℝ}

private theorem realise (h : SlitWord f a) :
    ∃ G d, PartialFlow G d (1-a) ∧ G (1-a) = taylor (fun z => f z / (a:ℂ)) := by
  induction h with
  | empty =>
    rw [sub_self]
    refine ⟨fun _ => X,fun _ => 1,⟨rfl,by simp,?_,by simp⟩,?_⟩
    · exact fun _ => ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩
    simp only [id_eq,Complex.ofReal_one,div_one]
    ext n
    rw [taylor_coeff,iteratedDeriv_fun_id_zero,coeff_X]
    split <;> simp_all
  | @extend f a b l h hl hb ih =>
    obtain ⟨G,d,hG,he⟩ := ih
    have hs : 1-b*a ∈ Icc (1-a) 1 :=
      ⟨sub_le_sub_left (mul_le_of_le_one_left h.scale.1.le hb.2.le) _,
        sub_le_self _ (mul_pos hb.1 h.scale.1).le⟩
    obtain ⟨F,u,hF,h₀⟩ := hG.join (h.implicit_flow hl) hl
      (he.trans (h.path_start hl).symm) (sub_nonneg.mpr h.scale.2) hs
    exact ⟨F,u,hF,h₀.trans (h.path_step hb l)⟩

theorem direct (h : SlitWord f a) (hl : ‖l‖ = 1) :
    ∃ G d, Direct G d ∧ G 1 = taylor (terminal f a l) := by
  obtain ⟨G,d,hG,he⟩ := h.realise
  obtain ⟨F,u,hF,h₀⟩ := hG.join (h.implicit_flow hl) hl
    (he.trans (h.path_start hl).symm) (sub_nonneg.mpr h.scale.2)
    (show (1:ℝ) ∈ Icc (1-a) 1 from ⟨sub_le_self _ h.scale.1.le,le_rfl⟩)
  exact ⟨F,u,hF.full,h₀.trans (path_end f a l)⟩

end SlitWord
end
end Grinshpan.Flow.Radial.Loewner
