import Conjectures.SymmetricProjections.MaxPoints
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Touching points and nearby symmetry groups

* `Data.exists_touch`: if the maximum of `g - ⟪cen g u, ·⟫` on the equators is not constant near
  `u₀`, then there is a point `u` near `u₀` where a smooth function with a nonzero gradient touches
  the maximum from above. The written proof uses points of differentiability of the maximum.
* `Data.gam_near`: a finite symmetry group `Gam g u` has at least as many elements as the groups of
  the nearby points. If the numbers are equal, then every element of `Gam g u` is close to an
  element of the nearby group. This replaces the theorem of Montgomery and Zippin.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma cen_continuous {g : E → ℝ} (hg : Continuous g) : Continuous (cen g) := by
  unfold cen
  refine continuous_const.smul ?_
  exact continuous_parametric_integral_of_continuous
    (f := fun (u y : E) => g (P u y) • P u y)
    (by have := continuous_P₂ (E := E); simp only [Function.uncurry_def]; fun_prop)
    (isCompact_closedBall _ _)

lemma Gf_continuous₂ {g : E → ℝ} (hg : Continuous g) :
    Continuous fun p : E × E => Gf g p.1 p.2 := by
  have := cen_continuous hg
  unfold Gf; fun_prop

namespace Data

variable {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
include hd

/-- A smooth function with the nonzero gradient `-w` touches the maximum from above at `u`. By
`Data.touch` this gives an equation at all maximum points. -/
def Touch (g : E → ℝ) (q : E → E) (u w : E) : Prop :=
  w ≠ 0 ∧ ⟪u, w⟫ = 0 ∧ ∀ x, MaxPt g u x → ⟪q x, u⟫ • x + Cop q u x = w

/-- One of the two inequalities in `exists_touch`. -/
lemma max_le_of_no_touch (hE : 3 ≤ Module.finrank ℝ E) {p : E} (hp : ‖p‖ = 1) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hno : ∀ u, ‖u‖ = 1 → ‖u - p‖ ≤ ρ → ∀ w, ¬ Touch g q u w)
    {u x y : E} (hu : ‖u‖ = 1) (hup : ‖u - p‖ < ρ) (hx : MaxPt g u x) (hy : MaxPt g p y) :
    Gf g u x ≤ Gf g p y := by
  have hc := Gf_continuous₂ hd.g_continuous
  set S : Set (E × E) := {z | ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 ∧ ⟪z.1, z.2⟫ = 0 ∧ ‖z.1 - p‖ ≤ ρ}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_closedBall (x := (0 : E × E)) (r := 1)).subset fun z hz => ?_)
    · have e1 : IsClosed {z : E × E | ‖z.1‖ = 1} := isClosed_eq (by fun_prop) (by fun_prop)
      have e2 : IsClosed {z : E × E | ‖z.2‖ = 1} := isClosed_eq (by fun_prop) (by fun_prop)
      have e3 : IsClosed {z : E × E | ⟪z.1, z.2⟫ = 0} := isClosed_eq (by fun_prop) (by fun_prop)
      have e4 : IsClosed {z : E × E | ‖z.1 - p‖ ≤ ρ} := isClosed_le (by fun_prop) (by fun_prop)
      exact e1.inter (e2.inter (e3.inter e4))
    · rw [mem_closedBall_zero_iff, Prod.norm_def, hz.1, hz.2.1, max_self]
  have hpS : (p, y) ∈ S := ⟨hp, hy.hx, hy.hux, by simpa using hρ.le⟩
  obtain ⟨zM, hzM, hM⟩ := hS.exists_isMaxOn ⟨_, hpS⟩ hc.continuousOn
  set M := Gf g zM.1 zM.2
  have hyM : Gf g p y ≤ M := hM hpS
  have hy0 := hd.maxPt_nonneg hy
  have hM0 : 0 ≤ M := hy0.trans hyM
  -- the barrier
  set b : ℕ → E → ℝ := fun k u => (M + 1) * (‖u - p‖ ^ 2 / ρ ^ 2) ^ k with hb
  have key : ∀ k : ℕ, Gf g u x ≤ Gf g p y + b (k + 1) u := by
    intro k
    have hbc : Continuous (b (k + 1)) := by simp only [hb]; fun_prop
    obtain ⟨⟨u₁, x₁⟩, hz₁, hmax⟩ := hS.exists_isMaxOn ⟨_, hpS⟩
      (f := fun z : E × E => Gf g z.1 z.2 - b (k + 1) z.1) (by fun_prop)
    obtain ⟨hu₁, hx₁, hux₁, hup₁⟩ := hz₁
    simp only at hu₁ hx₁ hux₁ hup₁
    have hbp : b (k + 1) p = 0 := by simp [hb]
    have h1 : Gf g p y ≤ Gf g u₁ x₁ - b (k + 1) u₁ := by
      have := hmax hpS
      simpa [hbp] using this
    -- the maximum is not attained on the boundary
    have hlt : ‖u₁ - p‖ < ρ := by
      refine lt_of_le_of_ne hup₁ fun h => ?_
      have h2 : b (k + 1) u₁ = M + 1 := by
        simp only [hb]; rw [h, div_self (by positivity), one_pow, mul_one]
      have h3 : Gf g u₁ x₁ ≤ M := hM (a := (u₁, x₁)) ⟨hu₁, hx₁, hux₁, hup₁⟩
      linarith
    have hm₁ : MaxPt g u₁ x₁ := by
      refine ⟨hx₁, hux₁, fun z hz => ?_⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · have := hd.Gf_hom u₁ 0 0
        simp only [zero_smul, zero_mul] at this
        rw [this, norm_zero, mul_zero]
      · have h2 := hmax (a := (u₁, ‖z‖⁻¹ • z)) ⟨hu₁, norm_normalize hz0, by
          rw [inner_smul_right, hz, mul_zero], hup₁⟩
        simp only [mem_ofPred_eq] at h2
        have h3 : Gf g u₁ (‖z‖⁻¹ • z) ≤ Gf g u₁ x₁ := by linarith
        rw [hd.Gf_hom, inv_mul_le_iff₀ (norm_pos_iff.2 hz0)] at h3
        linarith
    -- the maximum is attained at `p`
    have hu₁p : u₁ = p := by
      by_contra hne
      have hd0 : 0 < ‖u₁ - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      set s := (M + 1) * ((k + 1 : ℕ) * (‖u₁ - p‖ ^ 2 / ρ ^ 2) ^ k * (2 / ρ ^ 2)) with hs
      have hs0 : 0 < s := by positivity
      refine hno u₁ hu₁ hup₁ (s • P u₁ p) ⟨?_, ?_, fun x' hx' => ?_⟩
      · refine smul_ne_zero hs0.ne' fun h0 => ?_
        have h2 := P_norm_sq hu₁ p
        rw [h0, norm_zero, hp] at h2
        have h3 := norm_sub_sq_real u₁ p
        rw [hu₁, hp] at h3
        have h4 : ‖u₁ - p‖ ^ 2 ≤ 1 := pow_le_one₀ hd0.le (hup₁.trans hρ1)
        have h5 : 0 < ‖u₁ - p‖ ^ 2 := by positivity
        nlinarith
      · rw [inner_smul_right, inner_P hu₁, mul_zero]
      · have hval : Gf g u₁ x' = Gf g u₁ x₁ := by
          have i1 := hm₁.le x' hx'.hux
          have i2 := hx'.le x₁ hux₁
          rw [hx'.hx, mul_one] at i1
          rw [hx₁, mul_one] at i2
          exact le_antisymm i1 i2
        have hv : ∀ v, ON u₁ v →
            ⟪⟪q x', u₁⟫ • x' + Cop q u₁ x' - s • P u₁ p, v⟫ = 0 := by
          intro v h
          have hdist : ∀ t, ‖ut u₁ v t - p‖ ^ 2 =
              2 - 2 * (Real.cos t * ⟪u₁, p⟫ + Real.sin t * ⟪v, p⟫) := by
            intro t
            rw [norm_sub_sq_real, ut_norm h, hp, ut, inner_add_left, inner_smul_left,
              inner_smul_left]
            simp only [conj_trivial]; ring
          have h2 := hd.touch hE h hx'
            (ψ := fun t => Gf g u₁ x₁ + (b (k + 1) (ut u₁ v t) - b (k + 1) u₁))
            (ψ' := -(s * ⟪v, p⟫)) (by simp [hval, ut_zero]) ?_ ?_
          · rw [inner_sub_left, inner_smul_left, conj_trivial, inner_P_of_orth p h.huv,
              real_inner_comm v p]
            linarith
          · have e : (fun t => Gf g u₁ x₁ + (b (k + 1) (ut u₁ v t) - b (k + 1) u₁)) =
                fun t => Gf g u₁ x₁ + ((M + 1) * ((2 - 2 * (Real.cos t * ⟪u₁, p⟫ +
                  Real.sin t * ⟪v, p⟫)) / ρ ^ 2) ^ (k + 1) - b (k + 1) u₁) := by
              ext t; simp only [hb]; rw [hdist]
            rw [e]
            have d1 : HasDerivAt (fun t => (2 - 2 * (Real.cos t * ⟪u₁, p⟫ +
                Real.sin t * ⟪v, p⟫)) / ρ ^ 2) (-(2 * ⟪v, p⟫) / ρ ^ 2) 0 := by
              have := ((((Real.hasDerivAt_cos 0).mul_const ⟪u₁, p⟫).add
                ((Real.hasDerivAt_sin 0).mul_const ⟪v, p⟫)).const_mul 2).const_sub 2
              have h3 := this.div_const (ρ ^ 2)
              simpa using h3
            have d2 := (((d1.pow (k + 1)).const_mul (M + 1)).sub_const
              (b (k + 1) u₁)).const_add (Gf g u₁ x₁)
            refine d2.congr_deriv ?_
            have h3 := hdist 0
            rw [ut_zero] at h3
            rw [hs, h3]
            simp only [Nat.add_sub_cancel]
            ring
          · have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), ‖ut u₁ v t - p‖ < ρ := by
              have : Continuous fun t => ‖ut u₁ v t - p‖ := by unfold ut; fun_prop
              refine this.continuousAt.eventually_lt continuousAt_const ?_
              rwa [ut_zero]
            filter_upwards [hopen] with t ht x'' hx''
            have h3 := hmax (a := (ut u₁ v t, x'')) ⟨ut_norm h t, hx''.hx, hx''.hux, ht.le⟩
            simp only [mem_ofPred_eq] at h3
            linarith
        set d := ⟪q x', u₁⟫ • x' + Cop q u₁ x' - s • P u₁ p with hd'
        have hdu : ⟪u₁, d⟫ = 0 := by
          rw [hd', inner_sub_right, inner_add_right, inner_smul_right, hx'.hux, hd.Cop_orth hu₁,
            inner_smul_right, inner_P hu₁]; ring
        by_contra hd0'
        have hd1 : d ≠ 0 := fun h => hd0' (sub_eq_zero.1 h)
        have h1 := hv (‖d‖⁻¹ • d) ⟨hu₁, norm_normalize hd1, by
          rw [inner_smul_right, hdu, mul_zero]⟩
        rw [inner_smul_right, real_inner_self_eq_norm_sq] at h1
        have := norm_pos_iff.2 hd1
        have : 0 < ‖d‖⁻¹ * ‖d‖ ^ 2 := by positivity
        linarith
    subst hu₁p
    have h2 : Gf g u₁ x₁ = Gf g u₁ y := by
      have i1 := hy.le x₁ hux₁
      rw [hx₁, mul_one] at i1
      rw [hbp, sub_zero] at h1
      exact le_antisymm i1 h1
    have h3 := hmax (a := (u, x)) ⟨hu, hx.hx, hx.hux, hup.le⟩
    simp only [mem_ofPred_eq, hbp, h2] at h3
    linarith
  -- let `k` tend to infinity
  have hlim : Tendsto (fun k : ℕ => Gf g p y + b (k + 1) u) atTop (𝓝 (Gf g p y + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h1 : ‖u - p‖ ^ 2 / ρ ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ hup (norm_nonneg _) two_ne_zero
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).const_mul (M + 1)
    rw [mul_zero] at h2
    exact h2.comp (tendsto_add_atTop_nat 1)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim key

/-- Either there is a touching point with a nonzero gradient near `u₀`, or the maximum is constant
near `u₀`. -/
lemma exists_touch (hE : 3 ≤ Module.finrank ℝ E) {u₀ : E} (hu₀ : ‖u₀‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hno : ∀ u, ‖u‖ = 1 → ‖u - u₀‖ < ρ → ∀ w, ¬ Touch g q u w) :
    ∃ ρ' > 0, ∃ e₀ : ℝ, ∀ u, ‖u‖ = 1 → ‖u - u₀‖ < ρ' → ∀ x, MaxPt g u x → Gf g u x = e₀ := by
  set ρ₁ := min (ρ / 2) 1 with hρ₁
  have h1 : 0 < ρ₁ := by positivity
  have h2 : ρ₁ ≤ ρ / 2 := min_le_left _ _
  obtain ⟨x₀, hx₀⟩ := hd.exists_maxPt hE u₀
  refine ⟨ρ₁, h1, Gf g u₀ x₀, fun u hu hu' x hx => le_antisymm ?_ ?_⟩
  · exact hd.max_le_of_no_touch hE hu₀ h1 (min_le_right _ _)
      (fun u hu h => hno u hu (by linarith)) hu hu' hx hx₀
  · refine hd.max_le_of_no_touch hE hu h1 (min_le_right _ _)
      (fun u'' hu'' h => hno u'' hu'' ?_) hu₀ (by rwa [norm_sub_rev]) hx₀ hx
    have := norm_add_le (u'' - u) (u - u₀)
    rw [sub_add_sub_cancel] at this
    linarith

/-! ### Nearby groups -/

/-- A limit of symmetries is a symmetry. -/
lemma gam_closed {ι : Type*} {l : Filter ι} [l.NeBot] {u : E} {f : ι → E} {φ : ι → Q E} {ψ : Q E}
    (hf1 : ∀ i, ‖f i‖ = 1) (hf : Tendsto f l (𝓝 u)) (hφ : Tendsto φ l (𝓝 ψ))
    (h : ∀ i, φ i ∈ Gam g (f i)) : ψ ∈ Gam g u := by
  have ap : ∀ {a : ι → E} {b : E}, Tendsto a l (𝓝 b) →
      Tendsto (fun i => φ i (a i)) l (𝓝 (ψ b)) := fun {a b} ha =>
    (continuous_Q_apply.tendsto (ψ, b)).comp (hφ.prodMk_nhds ha)
  refine ⟨tendsto_nhds_unique (ap hf) (hf.congr fun i => ((h i).1).symm), fun x hx => ?_⟩
  have hP : Tendsto (fun i => P (f i) x) l (𝓝 x) := by
    have h1 : Continuous fun u : E => P u x :=
      continuous_P₂.comp (continuous_id.prodMk continuous_const)
    have h2 := (h1.tendsto u).comp hf
    rwa [P_of_orth hx] at h2
  have hG := Gf_continuous₂ hd.g_continuous
  have h1 : Tendsto (fun i => Gf g (f i) (φ i (P (f i) x))) l (𝓝 (Gf g u (ψ x))) :=
    (hG.tendsto (u, ψ x)).comp (hf.prodMk_nhds (ap hP))
  have h2 : Tendsto (fun i => Gf g (f i) (P (f i) x)) l (𝓝 (Gf g u x)) :=
    (hG.tendsto (u, x)).comp (hf.prodMk_nhds hP)
  exact tendsto_nhds_unique h1 (h2.congr fun i => ((h i).2 _ (inner_P (hf1 i) x)).symm)

end Data

omit [MeasurableSpace E] [BorelSpace E] in
/-- The orthogonal group has no small subgroups. -/
lemma no_small {T : Q E} {δ : ℝ} (hδ : δ < 1) (h : ∀ n : ℕ, dist (T ^ n) 1 ≤ δ) : T = 1 := by
  have hdist : ∀ S : Q E, dist S 1 = ‖(S : E →L[ℝ] E) - 1‖ := fun S => by
    rw [Subtype.dist_eq, dist_eq_norm]; rfl
  have step : ∀ S : Q E, dist S 1 ≤ δ → (2 - δ) * dist S 1 ≤ dist (S ^ 2) 1 := by
    intro S hS
    rw [hdist] at hS ⊢
    rw [hdist]
    set A : E →L[ℝ] E := (S : E →L[ℝ] E) - 1 with hA
    have e : ((S ^ 2 : Q E) : E →L[ℝ] E) - 1 = (2 : ℝ) • A + A * A := by
      rw [SubmonoidClass.coe_pow, hA, two_smul]; noncomm_ring
    rw [e]
    have h1 := norm_sub_le ((2 : ℝ) • A + A * A) (A * A)
    rw [add_sub_cancel_right, norm_smul] at h1
    have h2 := norm_mul_le A A
    have h3 := mul_le_mul_of_nonneg_right hS (norm_nonneg A)
    norm_num at h1
    linarith
  have pow : ∀ k : ℕ, (2 - δ) ^ k * dist T 1 ≤ dist (T ^ 2 ^ k) 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := step (T ^ 2 ^ k) (h _)
      rw [← pow_mul, ← pow_succ] at h1
      have h2 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 2 - δ)
      rw [pow_succ]
      linarith
  by_contra hT
  have hpos : 0 < dist T 1 := dist_pos.2 hT
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 2 - δ)).eventually_gt_atTop
    (δ / dist T 1)).exists
  rw [div_lt_iff₀ hpos] at hk
  linarith [pow k, h (2 ^ k)]

namespace Data

variable {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
include hd

/-- Different elements of the nearby groups of a finite group have a distance that is bounded
below. -/
lemma gam_separated (u : E) [Finite (Gam g u)] : ∃ ε > 0, ∃ ρ > 0, ∀ u', ‖u'‖ = 1 →
    ‖u' - u‖ < ρ → ∀ φ ∈ Gam g u', ∀ φ' ∈ Gam g u', dist φ φ' < ε → φ = φ' := by
  -- a number that is not the distance of an element of `Gam g u` from the identity
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδ⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1, δ ∉ range fun φ : Gam g u => dist (φ : Q E) 1 :=
    ((Ioo_infinite one_pos).sdiff (finite_range _)).nonempty
  by_contra! hcon
  choose! f hf1 hf2 φ hφ φ' hφ' hdist hne using
    fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity) (1 / ((n : ℝ) + 1)) (by positivity)
  set T : ℕ → Q E := fun n => (φ n)⁻¹ * φ' n with hT
  have hTmem : ∀ n, T n ∈ Gam g (f n) := fun n => (Gam g _).mul_mem ((Gam g _).inv_mem (hφ n)) (hφ' n)
  have hT1 : ∀ n, dist (T n) 1 < 1 / ((n : ℝ) + 1) := by
    intro n
    have : dist (T n) 1 = dist (φ n) (φ' n) := by
      rw [dist_comm (φ n), Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have e : ((φ' n : Q E) : E →L[ℝ] E) - (φ n : E →L[ℝ] E) =
          (φ n : E →L[ℝ] E) * ((T n : E →L[ℝ] E) - 1) := by
        rw [mul_sub, mul_one]
        have : (φ n : E →L[ℝ] E) * (T n : E →L[ℝ] E) = ((φ n * T n : Q E) : E →L[ℝ] E) := rfl
        rw [this, hT, mul_inv_cancel_left]
      rw [e]
      have : ‖(φ n : E →L[ℝ] E) * ((T n : E →L[ℝ] E) - 1)‖ = ‖(T n : E →L[ℝ] E) - 1‖ := by
        refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
          (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
        · rw [mul_apply_eq_comp, Q_norm]
          exact ContinuousLinearMap.le_opNorm _ x
        · rw [← Q_norm (φ n), ← mul_apply_eq_comp]
          exact ContinuousLinearMap.le_opNorm _ x
      rw [this]; rfl
    rw [this]; exact hdist n
  have hTne : ∀ n, T n ≠ 1 := fun n h => hne n (inv_mul_eq_one.1 h)
  -- the first power that leaves the ball of radius `δ`
  have hex : ∀ n, ∃ S ∈ Gam g (f n), δ < dist S 1 ∧ dist S 1 ≤ δ + 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : ∃ k : ℕ, δ < dist (T n ^ k) 1 := by
      by_contra! h
      exact hTne n (no_small hδ1 h)
    classical
    refine ⟨T n ^ Nat.find h1, (Gam g _).pow_mem (hTmem n) _, Nat.find_spec h1, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, Nat.find h1 = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      have := Nat.find_spec h1
      rw [h0, pow_zero, dist_self] at this
      linarith
    have h2 : dist (T n ^ k) 1 ≤ δ := not_lt.1 (Nat.find_min h1 (by omega))
    rw [hk]
    have h3 : dist (T n ^ (k + 1)) (T n ^ k) ≤ dist (T n) 1 := by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have e : ((T n ^ (k + 1) : Q E) : E →L[ℝ] E) - ((T n ^ k : Q E) : E →L[ℝ] E) =
          ((T n ^ k : Q E) : E →L[ℝ] E) * ((T n : E →L[ℝ] E) - ((1 : Q E) : E →L[ℝ] E)) := by
        rw [mul_sub, pow_succ]
        congr 1
      rw [e]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      rw [mul_apply_eq_comp, Q_norm]
      exact ContinuousLinearMap.le_opNorm _ x
    have := dist_triangle (T n ^ (k + 1)) (T n ^ k) 1
    linarith [hT1 n]
  choose S hS1 hS2 hS3 using hex
  obtain ⟨ψ, -, σ, hσ, hlim⟩ := isCompact_univ.tendsto_subseq (x := S) fun _ => mem_univ _
  have hinv : Tendsto (fun n => 1 / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have hfl : Tendsto (f ∘ σ) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf2 (σ n)).le) hinv
  have hψ : ψ ∈ Gam g u := hd.gam_closed (fun n => hf1 (σ n)) hfl hlim fun n => hS1 (σ n)
  refine hδ ⟨⟨ψ, hψ⟩, ?_⟩
  have h1 : Tendsto (fun n => dist (S (σ n)) 1) atTop (𝓝 (dist ψ 1)) :=
    hlim.dist tendsto_const_nhds
  have h2 : Tendsto (fun n => δ + 1 / ((σ n : ℝ) + 1)) atTop (𝓝 (δ + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at h2
  exact tendsto_nhds_unique h1
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => (hS2 _).le)
      fun n => hS3 _)

/-- The elements of the nearby groups are close to elements of the group. -/
lemma gam_upper (u : E) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ u', ‖u'‖ = 1 →
    ‖u' - u‖ < ρ → ∀ φ ∈ Gam g u', ∃ ψ ∈ Gam g u, dist φ ψ < ε := by
  by_contra! hcon
  choose! f hf1 hf2 φ hφ hdist using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨ψ, -, σ, hσ, hlim⟩ := isCompact_univ.tendsto_subseq (x := φ) fun _ => mem_univ _
  have hinv : Tendsto (fun n => 1 / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have hfl : Tendsto (f ∘ σ) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf2 (σ n)).le) hinv
  have hψ : ψ ∈ Gam g u := hd.gam_closed (fun n => hf1 (σ n)) hfl hlim fun n => hφ (σ n)
  have h1 : Tendsto (fun n => dist (φ (σ n)) ψ) atTop (𝓝 0) := by
    simpa using hlim.dist (tendsto_const_nhds (x := ψ))
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const hε).exists
  exact absurd (hdist (σ n) ψ hψ) (not_le.2 hn)

/-- Comparison of a finite symmetry group with the nearby groups. -/
lemma gam_near (u : E) [Finite (Gam g u)] {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ u', ‖u'‖ = 1 → ‖u' - u‖ < ρ → Finite (Gam g u') ∧
      Nat.card (Gam g u') ≤ Nat.card (Gam g u) ∧
      (Nat.card (Gam g u') = Nat.card (Gam g u) →
        ∀ ψ ∈ Gam g u, ∃ φ ∈ Gam g u', dist φ ψ < ε) := by
  obtain ⟨ε₁, hε₁, ρ₁, hρ₁, h1⟩ := hd.gam_separated u
  obtain ⟨ρ₂, hρ₂, h2⟩ := hd.gam_upper u (ε := min ε (ε₁ / 2)) (by positivity)
  refine ⟨min ρ₁ ρ₂, by positivity, fun u' hu' hd' => ?_⟩
  have h2' := h2 u' hu' (hd'.trans_le (min_le_right _ _))
  choose F hF1 hF2 using fun φ : Gam g u' => h2' φ φ.2
  set Fm : Gam g u' → Gam g u := fun φ => ⟨F φ, hF1 φ⟩
  have hinj : Function.Injective Fm := by
    intro φ φ' h
    have h3 : F φ = F φ' := congrArg Subtype.val h
    refine Subtype.ext (h1 u' hu' (hd'.trans_le (min_le_left _ _)) _ φ.2 _ φ'.2 ?_)
    have i1 := (hF2 φ).trans_le (min_le_right _ _)
    have i2 := (hF2 φ').trans_le (min_le_right _ _)
    rw [← h3] at i2
    have := dist_triangle_right (φ : Q E) φ' (F φ)
    linarith
  have hfin := Finite.of_injective Fm hinj
  refine ⟨hfin, Nat.card_le_card_of_injective Fm hinj, fun hcard ψ hψ => ?_⟩
  have hbij := (Nat.bijective_iff_injective_and_card Fm).2 ⟨hinj, hcard⟩
  obtain ⟨φ, hφ⟩ := hbij.2 ⟨ψ, hψ⟩
  refine ⟨φ, φ.2, ?_⟩
  have h3 : F φ = ψ := congrArg Subtype.val hφ
  rw [← h3]
  exact (hF2 φ).trans_le (min_le_left _ _)

end Data

end SymmetricProjections
