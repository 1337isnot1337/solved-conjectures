import Conjectures.ConstantinescuSewing.Weld
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The conformal map of the half-strip onto the domain of a zigzag

We normalize the conformal map such that the corner `0` of the half-strip goes to `0` and the point
`i + a` goes to `2 π i`, and show that it realizes a sewing function.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

local notation "π" => Real.pi

variable {D : Set ℂ} {σ : ℝ → ℂ} {Q : Set ℝ} {z₀ : ℂ} {Φ F : ℂ → ℂ} {X : ℝ → ℝ}

/-- The scale of the normalization. -/
noncomputable def lam (X : ℝ → ℝ) (a : ℝ) : ℝ := (X 0 - X (-1)) / (1 + Real.cosh (π * a))

lemma lam_pos (h : StrictMono X) (a : ℝ) : 0 < lam X a :=
  div_pos (sub_pos.2 (h (by norm_num))) (by positivity)

/-- The normalized map `g` of the half-strip, and the parameter `T` of its boundary values. -/
structure Norm (D : Set ℂ) (σ : ℝ → ℂ) (X : ℝ → ℝ) (a : ℝ) (g : ℂ → ℂ) (T : ℝ → ℝ) : Prop where
  T_eq : ∀ r, X (T r) = X 0 + (r - 1) * lam X a
  T_mono : StrictMono T
  T_cont : Continuous T
  T_surj : Function.Surjective T
  cont : ContinuousOn g Hc
  diff : DifferentiableOn ℂ g Hs
  maps : MapsTo g Hs D
  inj : InjOn g Hs
  onto : D ⊆ g '' Hs
  bdry : ∀ z ∈ Hc, z ∉ Hs → g z = σ (T (ch z).re)
  inf : Tendsto g (cocompact ℂ ⊓ 𝓟 Hs) (cocompact ℂ)

lemma affine_tendsto {u v : ℂ} (hv : v ≠ 0) : Tendsto (fun z => u + (z - 1) * v) (cocompact ℂ)
    (cocompact ℂ) :=
  (((Homeomorph.subRight (1 : ℂ)).trans (Homeomorph.mulRight₀ v hv)).trans
    (Homeomorph.addLeft u)).isClosedEmbedding.tendsto_cocompact

open Classical in
lemma HMap.exists_norm (h : HMap D σ Q z₀ Φ F X) (hσ : Continuous σ) (a : ℝ) :
    ∃ g T, Norm D σ X a g T := by
  have hl := lam_pos h.X_mono a
  set e := h.X_mono.orderIsoOfSurjective X h.X_surj
  have he : ∀ y, X (e.symm y) = y := fun y => e.apply_symm_apply y
  set T : ℝ → ℝ := fun r => e.symm (X 0 + (r - 1) * lam X a) with hT
  have T1 : ∀ r, X (T r) = X 0 + (r - 1) * lam X a := fun r => he _
  have T2 : StrictMono T := fun r r' hr => e.symm.strictMono (by nlinarith)
  have T3 : Continuous T := e.symm.continuous.comp (by fun_prop)
  have T4 : Function.Surjective T := fun t => ⟨(X t - X 0) / lam X a + 1, by
    refine h.X_mono.injective ?_
    rw [T1]; field_simp; ring⟩
  set k : ℂ → ℂ := fun z => X 0 + (ch z - 1) * lam X a with hk
  have k_im : ∀ z, (k z).im = (ch z).im * lam X a := fun z => by simp [hk]
  have k_mem : ∀ z ∈ Hs, k z ∈ upper := fun z hz => by
    rw [mem_upper, k_im]; exact mul_pos (ch_mem hz) hl
  have k_cont : Continuous k := by
    have := ch_cont; fun_prop
  have k_diff : Differentiable ℂ k := by
    have := ch_diff; fun_prop
  have l0 : (lam X a : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  set g : ℂ → ℂ := fun z => if z ∈ Hs then F (k z) else σ (T (ch z).re)
  have g1 : EqOn g (F ∘ k) Hs := fun z hz => ite_eq_left hz
  have g2 : ∀ z, z ∉ Hs → g z = σ (T (ch z).re) := fun z hz => ite_eq_right hz
  have gd : DifferentiableOn ℂ g Hs :=
    (h.dF.comp k_diff.differentiableOn k_mem).congr g1
  refine ⟨g, T, T1, T2, T3, T4, ?_, gd, ?_, ?_, ?_, fun z _ hz => g2 z hz, ?_⟩
  · intro z hz
    by_cases hz' : z ∈ Hs
    · exact ((gd.differentiableAt (isOpen_Hs.mem_nhds hz')).continuousAt).continuousWithinAt
    have e1 : k z = (X (T (ch z).re) : ℂ) := by
      rw [T1]
      have h1 : ch z = ((ch z).re : ℂ) := by
        apply Complex.ext <;> simp [ch_im_zero hz hz']
      simp only [hk]; rw [h1]; push_cast; simp
    have t1 : Tendsto g (𝓝[Hs] z) (𝓝 (g z)) := by
      rw [g2 z hz']
      refine Tendsto.congr' (f₁ := F ∘ k) ?_ ((h.F_lim _).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
      · filter_upwards [self_mem_nhdsWithin] with w hw using (g1 hw).symm
      · rw [← e1]; exact k_cont.continuousAt.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using k_mem w hw
    have t2 : Tendsto g (𝓝[Hsᶜ] z) (𝓝 (g z)) := by
      have h1 : Continuous fun z => σ (T (ch z).re) :=
        hσ.comp (T3.comp (continuous_re.comp ch_cont))
      have h2 := (h1.tendsto z).mono_left (nhdsWithin_le_nhds (s := Hsᶜ))
      rw [← g2 z hz'] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (g2 w hw).symm
    have h3 : Tendsto g (𝓝[Hs ∪ Hsᶜ] z) (𝓝 (g z)) := by
      rw [nhdsWithin_union]; exact t1.sup t2
    exact h3.mono_left (nhdsWithin_mono _ fun w _ => Classical.em (w ∈ Hs))
  · intro z hz; rw [g1 hz]; exact h.mF (k_mem z hz)
  · intro z hz z' hz' e
    rw [g1 hz, g1 hz'] at e
    have h1 : k z = k z' := by
      rw [← h.ΦF _ (k_mem z hz), ← h.ΦF _ (k_mem z' hz')]; exact congrArg Φ e
    exact ch_inj hz hz' (sub_left_injective (mul_right_cancel₀ l0 (add_left_cancel h1)))
  · intro w hw
    have h1 := h.mΦ hw
    obtain ⟨z, hz, e⟩ := ch_surj (w := (Φ w - X 0) / lam X a + 1) (by
      have : ((Φ w - X 0) / lam X a + 1).im = (Φ w).im / lam X a := by
        simp [div_ofReal_im]
      rw [mem_upper, this]; exact div_pos h1 hl)
    refine ⟨z, hz, ?_⟩
    have : k z = Φ w := by
      simp only [hk]; rw [e]; field_simp; ring
    rw [g1 hz, Function.comp, this, h.FΦ w hw]
  · have h1 : Tendsto k (cocompact ℂ ⊓ 𝓟 Hs) (cocompact ℂ ⊓ 𝓟 upper) :=
      tendsto_inf.2 ⟨(affine_tendsto l0).comp ch_tendsto,
        tendsto_principal.2 (mem_inf_of_right k_mem)⟩
    refine (h.F_inf.comp h1).congr' ?_
    exact mem_inf_of_right fun z hz => (g1 hz).symm

namespace Norm

variable {a : ℝ} {g : ℂ → ℂ} {T : ℝ → ℝ} (h : Norm D σ X a g T)

include h

lemma T_one (hX : StrictMono X) : T 1 = 0 := hX.injective (by rw [h.T_eq]; ring)

lemma T_neg (hX : StrictMono X) : T (-Real.cosh (π * a)) = -1 := hX.injective (by
  have : 1 + Real.cosh (π * a) ≠ 0 := by positivity
  rw [h.T_eq, lam]; field_simp; ring)

lemma lower (x : ℝ) (hx : 0 < x) : g x = σ (T (Real.cosh (π * x))) := by
  rw [h.bdry _ (Hb_sub le_rfl (Hl_sub (lower_mem hx))) (fun h => by simpa using h.2.1),
    ch_lower (by simp)]
  simp

lemma upper (ha : 0 ≤ a) (y : ℝ) (hy : a < y) : g (y + I) = σ (T (-Real.cosh (π * y))) := by
  rw [h.bdry _ (Hb_sub ha (upper_mem hy)) (fun h => by simpa using h.2.2), ch_upper (by simp)]
  simp

end Norm

lemma cosh_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : Real.cosh (π * x) < Real.cosh (π * y) :=
  Real.cosh_strictMonoOn (by simp only [mem_Ici]; positivity)
    (by simp only [mem_Ici]; have := hx.trans h.le; positivity)
    (mul_lt_mul_of_pos_left h Real.pi_pos)

lemma exists_cosh {a r : ℝ} (h : Real.cosh (π * a) < r) :
    ∃ x, a < x ∧ Real.cosh (π * x) = r := by
  have h1 : 1 ≤ r := (Real.one_le_cosh _).trans h.le
  have e : Real.cosh (π * (Real.arcosh r / π)) = r := by
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cosh_arcosh h1]
  refine ⟨_, ?_, e⟩
  by_contra hc
  rw [not_lt] at hc
  have h0 : 0 ≤ Real.arcosh r / π := div_nonneg (Real.arcosh_nonneg h1) Real.pi_pos.le
  rcases hc.eq_or_lt with h2 | h2
  · rw [h2] at e; exact h.ne e
  · exact absurd (cosh_lt h0 h2) (by rw [e]; exact not_lt.2 h.le)

end ConstantinescuSewing
