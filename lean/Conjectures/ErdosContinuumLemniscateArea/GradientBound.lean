import Conjectures.ErdosContinuumLemniscateArea.InverseDerivative
import Conjectures.ErdosContinuumLemniscateArea.Products
import Conjectures.DiscriminantsAndCapacity.ExteriorMap
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The weak fourth-power bound for the exterior gradient

Let `p` be a monic product of linear factors with all zeros in a connected set on which `|p| < 1`.
The gradient `|p' / (m p)|` on `{|p| > 1}` satisfies a weak fourth-power bound with an absolute
constant. The file also has the facts about circles that the local estimate needs.
-/

open MeasureTheory Set Metric Filter Topology Function DurenTauberianCoefficients Bornology
open DiscriminantsAndCapacity (rootPoly rootPoly_eval exists_exterior_map)

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- All zeros of the monic product lie in the connected compact set `K`, where the product is
smaller than `1`. -/
structure Encloses (K : Set ℂ) {m : ℕ} (x : Fin m → ℂ) : Prop where
  compact : IsCompact K
  conn : IsPreconnected K
  pos : 0 < m
  mem : ∀ i, x i ∈ K
  small : ∀ z ∈ K, ‖prodFun 1 x z‖ < 1

variable {K : Set ℂ} {m : ℕ} {x : Fin m → ℂ}

lemma norm_prodFun_one (x : Fin m → ℂ) (z : ℂ) : ‖prodFun 1 x z‖ = ∏ i, ‖z - x i‖ := by
  simp [prodFun]

/-! ### Circles -/

lemma Encloses.subset_ball (h : Encloses K x) {a : ℂ} {t : ℝ} (hK : (K ∩ ball a t).Nonempty)
    (hs : ∀ z ∈ sphere a t, 1 < ‖prodFun 1 x z‖) : K ⊆ ball a t := by
  refine h.conn.subset_left_of_subset_union isOpen_ball
    (isClosed_closedBall (x := a) (ε := t)).isOpen_compl ?_ ?_ hK
  · exact disjoint_compl_right.mono_left ball_subset_closedBall
  · intro z hz
    by_cases h1 : z ∈ ball a t
    · exact Or.inl h1
    · refine Or.inr fun h2 => ?_
      have : z ∈ sphere a t := by
        rw [mem_sphere]; exact le_antisymm (mem_closedBall.1 h2) (not_lt.1 (by simpa using h1))
      exact absurd (hs z this) (not_lt.2 (h.small z hz).le)

/-- A circle of radius at most `1/2` about a point of `K` meets `{|p| ≤ 1}`. -/
lemma Encloses.circle_meets (h : Encloses K x) {a : ℂ} (ha : a ∈ K) {t : ℝ} (ht : 0 < t)
    (ht2 : t ≤ 1 / 2) : ∃ z ∈ sphere a t, ‖prodFun 1 x z‖ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hsub := h.subset_ball ⟨a, ha, mem_ball_self ht⟩ hcon
  obtain ⟨z, hz⟩ : (sphere a t).Nonempty := NormedSpace.sphere_nonempty.2 ht.le
  refine absurd (hcon z hz) (not_lt.2 ?_)
  rw [norm_prodFun_one]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  have h1 := mem_ball.1 (hsub (h.mem i))
  have h2 := mem_sphere.1 hz
  rw [← dist_eq_norm]
  linarith [dist_triangle_right z (x i) a]

/-- A circle of radius at most `1/2` about a point with `|p| ≥ 1` contains a point with the same
value of `|p|`. -/
lemma Encloses.circle_level (h : Encloses K x) {b : ℂ} (hb : 1 ≤ ‖prodFun 1 x b‖) {t : ℝ}
    (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ∃ z ∈ sphere b t, ‖prodFun 1 x z‖ = ‖prodFun 1 x b‖ := by
  set p := prodFun 1 x with hp
  have hd : Differentiable ℂ p := differentiable_prodFun 1 x
  have hne : (sphere b t).Nonempty := NormedSpace.sphere_nonempty.2 ht.le
  have hbounded : IsBounded (ball b t) := isBounded_ball
  have hfr : frontier (ball b t) = sphere b t := frontier_ball b ht.ne'
  have hbc : b ∈ closure (ball b t) := subset_closure (mem_ball_self ht)
  have hup : ∃ z ∈ sphere b t, ‖p b‖ ≤ ‖p z‖ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, hmax⟩ := (isCompact_sphere b t).exists_isMaxOn hne hd.continuous.norm.continuousOn
    exact absurd (Complex.norm_le_of_forall_mem_frontier_norm_le hbounded hd.diffContOnCl
      (fun z hz => hmax (hfr ▸ hz)) hbc) (not_le.2 (hcon w hw))
  have hlo : ∃ z ∈ sphere b t, ‖p z‖ ≤ ‖p b‖ := by
    by_contra hcon
    push Not at hcon
    by_cases hK : (K ∩ ball b t).Nonempty
    · have hsub := h.subset_ball hK fun z hz => hb.trans_lt (hcon z hz)
      refine absurd hb (not_le.2 ?_)
      rw [hp, norm_prodFun_one]
      have h1 : ∀ i, ‖b - x i‖ < 1 := fun i => by
        have := mem_ball'.1 (hsub (h.mem i)); rw [dist_eq_norm] at this; linarith
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := h.pos; omega⟩
      rw [Fin.prod_univ_succ]
      calc ‖b - x 0‖ * ∏ i : Fin m', ‖b - x i.succ‖ ≤ ‖b - x 0‖ * 1 := by
            gcongr
            exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => (h1 _).le
        _ < 1 := by rw [mul_one]; exact h1 0
    · have hnz : ∀ z ∈ closure (ball b t), p z ≠ 0 := by
        intro z hz h0
        rw [closure_ball b ht.ne'] at hz
        obtain ⟨i, hi⟩ := (prodFun_eq_zero_iff one_ne_zero).1 h0
        by_cases hzb : z ∈ ball b t
        · exact hK ⟨z, by rw [hi]; exact h.mem i, hzb⟩
        · have hzs : z ∈ sphere b t := by
            rw [mem_sphere]
            exact le_antisymm (mem_closedBall.1 hz) (not_lt.1 (by simpa using hzb))
          have := hcon z hzs
          rw [h0, norm_zero] at this
          linarith
      obtain ⟨w, hw, hmin⟩ := (isCompact_sphere b t).exists_isMinOn hne
        hd.continuous.norm.continuousOn
      have hw0 : 0 < ‖p w‖ := by linarith [hcon w hw]
      have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => (p z)⁻¹)
        (C := ‖p w‖⁻¹) hbounded (hd.diffContOnCl.inv hnz) (fun z hz => by
          rw [norm_inv]
          exact inv_anti₀ hw0 (hmin (hfr ▸ hz))) hbc
      rw [norm_inv] at h2
      exact absurd ((inv_le_inv₀ (by linarith) hw0).1 h2) (not_le.2 (hcon w hw))
  obtain ⟨z₁, h1, h1'⟩ := hlo
  obtain ⟨z₂, h2, h2'⟩ := hup
  have hconn : IsPreconnected (sphere b t) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) b t
  exact hconn.intermediate_value h1 h2 hd.continuous.norm.continuousOn ⟨h1', h2'⟩

/-! ### The exterior map -/

/-- The normalized function `1 / (f (1 / w) - a)`. -/
def invMap (f : ℂ → ℂ) (a w : ℂ) : ℂ := (f w⁻¹ - a)⁻¹

/-- The facts about the exterior map that we use. -/
structure ExtMap (x : Fin m → ℂ) (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f {ζ | 1 < ‖ζ‖}
  inj : InjOn f {ζ | 1 < ‖ζ‖}
  range : f '' {ζ | 1 < ‖ζ‖} = {z | 1 < ‖prodFun 1 x z‖}
  pow : ∀ ζ, 1 < ‖ζ‖ → prodFun 1 x (f ζ) = ζ ^ m
  lim : Tendsto (fun ζ => f ζ / ζ) (cobounded ℂ) (𝓝 1)

lemma Encloses.exists_extMap (h : Encloses K x) : ∃ f, ExtMap x f := by
  have e : ∀ z, (rootPoly x).eval z = prodFun 1 x z := fun z => by
    rw [rootPoly_eval, prodFun, one_mul]
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_exterior_map h.compact h.conn h.pos x h.mem
    fun z hz => by rw [e]; exact h.small z hz
  refine ⟨f, h1, h2, h3.trans ?_, fun ζ hζ => (e _).symm.trans (h4 ζ hζ), h5⟩
  ext z
  change 1 < ‖(rootPoly x).eval z‖ ↔ _
  rw [e]; rfl

variable {f : ℂ → ℂ}

lemma one_lt_norm_inv {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (h0 : w ≠ 0) : 1 < ‖w⁻¹‖ := by
  rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 (by simpa using hw)

lemma ExtMap.large (h : ExtMap x f) {ζ : ℂ} (hζ : 1 < ‖ζ‖) : 1 < ‖prodFun 1 x (f ζ)‖ := by
  have : f ζ ∈ f '' {ζ | 1 < ‖ζ‖} := mem_image_of_mem f hζ
  rw [h.range] at this; exact this

lemma ExtMap.sub_ne (h : ExtMap x f) {a : ℂ} (ha : ‖prodFun 1 x a‖ ≤ 1) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    f ζ - a ≠ 0 := fun h0 => by
  have := h.large hζ
  rw [sub_eq_zero.1 h0] at this; linarith

lemma isOpen_ext : IsOpen {ζ : ℂ | 1 < ‖ζ‖} := isOpen_lt continuous_const continuous_norm

lemma ExtMap.hasDerivAt_invMap (h : ExtMap x f) {a : ℂ} (ha : ‖prodFun 1 x a‖ ≤ 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (h0 : w ≠ 0) :
    HasDerivAt (invMap f a) (deriv f w⁻¹ / w ^ 2 * invMap f a w ^ 2) w := by
  have hζ := one_lt_norm_inv hw h0
  have h1 := (h.hol.differentiableAt (isOpen_ext.mem_nhds hζ)).hasDerivAt.comp w (hasDerivAt_inv h0)
  refine ((h1.sub_const a).inv (h.sub_ne ha hζ)).congr_deriv ?_
  simp only [invMap, Function.comp_apply]
  field_simp

/-- The function `1 / (f (1 / w) - a)` is in the class `S`, with value `0` at `0`. -/
lemma ExtMap.isS (h : ExtMap x f) {a : ℂ} (ha : ‖prodFun 1 x a‖ ≤ 1) :
    IsS (update (invMap f a) 0 0) := by
  set F := update (invMap f a) 0 0 with hF
  have hF0 : F 0 = 0 := by simp [hF]
  have hFw : ∀ w, w ≠ 0 → F w = invMap f a w := fun w hw => by simp [hF, hw]
  have hslope : Tendsto (fun w => F w / w) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun w : ℂ => f w⁻¹ / w⁻¹) (𝓝[≠] 0) (𝓝 1) :=
      h.lim.comp tendsto_inv₀_nhdsNE_zero
    have h2 : Tendsto (fun w : ℂ => a * w) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun w : ℂ => a * w) (𝓝 0) (𝓝 (a * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := (h1.sub h2).inv₀ (by simp)
    rw [sub_zero, inv_one] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := hw
    rw [hFw w hw0, invMap, div_inv_eq_mul, div_eq_mul_inv, ← mul_inv]
    congr 1; ring
  have hd0 : HasDerivAt F 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine hslope.congr fun w => ?_
    rw [slope_def_field, hF0, sub_zero, sub_zero]
  have hda : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ F w := by
    intro w hw
    by_cases h0 : w = 0
    · rw [h0]; exact hd0.differentiableAt
    · refine (h.hasDerivAt_invMap ha hw h0).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds h0] with u hu using hFw u hu
  refine ⟨fun w hw => (hda w hw).differentiableWithinAt, ?_, hF0, hd0.deriv⟩
  have hnz : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → F w ≠ 0 := fun w hw h0 => by
    rw [hFw w h0]; exact inv_ne_zero (h.sub_ne ha (one_lt_norm_inv hw h0))
  intro u hu v hv huv
  by_cases hu0 : u = 0
  · by_contra hne
    exact hnz v hv (fun h => hne (hu0.trans h.symm)) (by rw [← huv, hu0, hF0])
  · have hv0 : v ≠ 0 := fun h => hnz u hu hu0 (by rw [huv, h, hF0])
    rw [hFw u hu0, hFw v hv0, invMap, invMap, inv_inj, sub_left_inj] at huv
    exact inv_injective (h.inj (one_lt_norm_inv hu hu0) (one_lt_norm_inv hv hv0) huv)

/-- The gradient in terms of the normalized function. -/
lemma ExtMap.gradient (h : ExtMap x f) (hm : 0 < m) {a : ℂ} (ha : ‖prodFun 1 x a‖ ≤ 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (h0 : w ≠ 0) :
    ((1 / m : ℝ) : ℂ) * deriv (prodFun 1 x) (f w⁻¹) / prodFun 1 x (f w⁻¹) =
      invMap f a w ^ 2 / (w * deriv (invMap f a) w) := by
  have hζ := one_lt_norm_inv hw h0
  have hz : w⁻¹ ≠ 0 := inv_ne_zero h0
  have hfd := (h.hol.differentiableAt (isOpen_ext.mem_nhds hζ)).hasDerivAt
  have h1 := ((differentiable_prodFun 1 x) (f w⁻¹)).hasDerivAt.comp w⁻¹ hfd
  have h2 : HasDerivAt (prodFun 1 x ∘ f) (m * w⁻¹ ^ (m - 1)) w⁻¹ :=
    (hasDerivAt_pow m w⁻¹).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ext.mem_nhds hζ] with u hu using h.pow u hu)
  have h3 := h1.unique h2
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hf' : deriv f w⁻¹ ≠ 0 := by
    intro h4; rw [h4, mul_zero] at h3
    exact mul_ne_zero hmC (pow_ne_zero _ hz) h3.symm
  have hF : invMap f a w ≠ 0 := inv_ne_zero (h.sub_ne ha hζ)
  rw [(h.hasDerivAt_invMap ha hw h0).deriv, h.pow _ hζ, eq_div_of_mul_eq hf' h3]
  have h5 : w⁻¹ ^ m = w⁻¹ ^ (m - 1) * w⁻¹ := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have h6 : w⁻¹ ^ (m - 1) ≠ 0 := pow_ne_zero _ hz
  rw [h5]
  push_cast
  field_simp

/-- The constant of the gradient bound. -/
def gradConst : ℝ := 2 * (4096 * (weakConst * 256 ^ 4))

lemma gradConst_pos : 0 < gradConst := by have := weakConst_pos; unfold gradConst; positivity

/-- The part of the exterior far from one point `a` of `{|p| ≤ 1}`. -/
lemma ExtMap.volume_far (h : ExtMap x f) (hm : 0 < m) {a : ℂ} (ha : ‖prodFun 1 x a‖ ≤ 1) {L : ℝ}
    (hL : 256 ≤ L) :
    volume {z | (1 < ‖prodFun 1 x z‖ ∧
        L ≤ ‖((1 / m : ℝ) : ℂ) * deriv (prodFun 1 x) z / prodFun 1 x z‖) ∧ 1 / 8 ≤ ‖z - a‖} ≤
      ENNReal.ofReal (4096 * (weakConst * 256 ^ 4) / L ^ 4) := by
  have hL0 : 0 < L := by linarith
  set F := update (invMap f a) 0 0 with hF
  have hS : IsS F := h.isS ha
  have hD : Grinshpan.Flow.Radial.Loewner.DiskMap F 1 := ⟨hS.hol, hS.inj⟩
  set S := {ζ | (ζ ∈ F '' ball 0 1 ∧ L / 256 < ‖deriv (invFunOn F (ball 0 1)) ζ‖) ∧
    1 / 8 ≤ ‖ζ‖} with hSd
  have hSm : MeasurableSet S := (hD.image_open.measurableSet.inter
    (measurableSet_lt measurable_const (measurable_deriv _).norm)).inter
    (measurableSet_le measurable_const measurable_norm)
  have hsub : {z | (1 < ‖prodFun 1 x z‖ ∧
      L ≤ ‖((1 / m : ℝ) : ℂ) * deriv (prodFun 1 x) z / prodFun 1 x z‖) ∧ 1 / 8 ≤ ‖z - a‖} ⊆
      (fun ζ => a + ζ⁻¹) '' S := by
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    have hzr : z ∈ f '' {ζ | 1 < ‖ζ‖} := by rw [h.range]; exact hz1
    obtain ⟨ζ, hζ, rfl⟩ := hzr
    have hζ1 : 1 < ‖ζ‖ := hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    set w := ζ⁻¹ with hwd
    have hw0 : w ≠ 0 := inv_ne_zero hζ0
    have hwb : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hwd, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ1
    have hwζ : w⁻¹ = ζ := inv_inv ζ
    have hFw : F w = invMap f a w := by simp [hF, hw0]
    have hFd : deriv F w = deriv (invMap f a) w := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
      have hu0 : u ≠ 0 := hu
      simp [hF, hu0]
    have hgr := h.gradient hm ha hwb hw0
    rw [hwζ, ← hFw, ← hFd] at hgr
    rw [hgr, norm_div, norm_pow, norm_mul] at hz2
    set r := ‖w‖ with hr
    have hr1 : r < 1 := by simpa using hwb
    have hr0 : 0 < r := norm_pos_iff.2 hw0
    have hd0 : 0 < ‖deriv F w‖ := norm_pos_iff.2 (hD.regular hwb)
    rw [le_div_iff₀ (mul_pos hr0 hd0)] at hz2
    have hFn : ‖F w‖ = ‖f ζ - a‖⁻¹ := by rw [hFw, invMap, hwζ, norm_inv]
    have hF8 : ‖F w‖ ≤ 8 := by
      rw [hFn]; exact (inv_anti₀ (by norm_num) hz3).trans (by norm_num)
    have hr2 : 1 / 2 ≤ r := by
      by_contra hcon
      push Not at hcon
      have g1 := norm_le_growth hS hr1
      have g2 := deriv_lower hS hr1
      rw [← hr] at g1 g2
      have g3 : ‖F w‖ ≤ 4 * r := g1.trans (by
        have g0 : (1 / 2) ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left g0 hr0.le])
      have g4 : 1 / 16 ≤ ‖deriv F w‖ := by linarith
      have g5 : ‖F w‖ ^ 2 ≤ (4 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) g3 2
      have g6 : 256 * (r * (1 / 16)) ≤ L * (r * ‖deriv F w‖) := by gcongr
      nlinarith
    refine ⟨F w, ⟨⟨mem_image_of_mem F hwb, ?_⟩, ?_⟩, ?_⟩
    · rw [deriv_inverse hS hwb, norm_inv, lt_inv_comm₀ (by positivity) hd0, inv_div,
        lt_div_iff₀ hL0]
      have g5 : ‖F w‖ ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF8 2
      have g6 : L * (1 / 2 * ‖deriv F w‖) ≤ L * (r * ‖deriv F w‖) := by gcongr
      nlinarith
    · have := growth_lower hS hr1
      rw [← hr] at this
      linarith
    · simp only
      rw [hFw, invMap, hwζ, inv_inv, add_sub_cancel]
  refine (measure_mono hsub).trans ?_
  have hS0 : ∀ ζ ∈ S, ζ ≠ 0 := fun ζ hζ => norm_pos_iff.1 (by linarith [hζ.2])
  have hder : ∀ ζ ∈ S, HasFDerivWithinAt (fun ζ : ℂ => a + ζ⁻¹) (wirt (-(ζ ^ 2)⁻¹) 0) S ζ :=
    fun ζ hζ => HasFDerivAt.hasFDerivWithinAt ((hasDerivAt_inv (hS0 ζ hζ)).const_add a).hasWirt
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hSm hder).trans ?_
  calc _ ≤ ∫⁻ _ in S, ENNReal.ofReal 4096 := by
        refine setLIntegral_mono measurable_const fun ζ hζ => ENNReal.ofReal_le_ofReal ?_
        rw [det_wirt, norm_zero, zero_pow two_ne_zero, sub_zero, abs_of_nonneg (by positivity),
          norm_neg, norm_inv, norm_pow]
        have h8 : (1 / 8 : ℝ) ≤ ‖ζ‖ := hζ.2
        have : (‖ζ‖ ^ 2)⁻¹ ≤ ((1 / 8 : ℝ) ^ 2)⁻¹ := by gcongr
        calc ((‖ζ‖ ^ 2)⁻¹) ^ 2 ≤ (((1 / 8 : ℝ) ^ 2)⁻¹) ^ 2 := by gcongr
          _ = 4096 := by norm_num
    _ = ENNReal.ofReal 4096 * volume S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal 4096 * ENNReal.ofReal (weakConst / (L / 256) ^ 4) := by
        gcongr
        exact (measure_mono fun ζ hζ => hζ.1).trans (volume_inverse_deriv hS (by positivity))
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; field_simp

/-- **The weak fourth-power bound for the exterior gradient.** -/
theorem Encloses.volume_gradient (h : Encloses K x) {L : ℝ} (hL : 256 ≤ L) :
    volume {z | 1 < ‖prodFun 1 x z‖ ∧
        L ≤ ‖((1 / m : ℝ) : ℂ) * deriv (prodFun 1 x) z / prodFun 1 x z‖} ≤
      ENNReal.ofReal (gradConst / L ^ 4) := by
  obtain ⟨f, hf⟩ := h.exists_extMap
  have ha := h.mem ⟨0, h.pos⟩
  set a := x ⟨0, h.pos⟩ with had
  obtain ⟨b, hb, hb1⟩ := h.circle_meets ha (t := 1 / 4) (by norm_num) (by norm_num)
  have hc := weakConst_pos
  have hsub : {z | 1 < ‖prodFun 1 x z‖ ∧
      L ≤ ‖((1 / m : ℝ) : ℂ) * deriv (prodFun 1 x) z / prodFun 1 x z‖} ⊆
      {z | (1 < ‖prodFun 1 x z‖ ∧
        L ≤ ‖((1 / m : ℝ) : ℂ) * deriv (prodFun 1 x) z / prodFun 1 x z‖) ∧ 1 / 8 ≤ ‖z - a‖} ∪
      {z | (1 < ‖prodFun 1 x z‖ ∧
        L ≤ ‖((1 / m : ℝ) : ℂ) * deriv (prodFun 1 x) z / prodFun 1 x z‖) ∧ 1 / 8 ≤ ‖z - b‖} := by
    intro z hz
    by_cases h1 : 1 / 8 ≤ ‖z - a‖
    · exact Or.inl ⟨hz, h1⟩
    · refine Or.inr ⟨hz, ?_⟩
      push Not at h1
      have h2 : ‖b - a‖ = 1 / 4 := by rw [← dist_eq_norm]; exact mem_sphere.1 hb
      have h3 : ‖b - a‖ ≤ ‖z - a‖ + ‖z - b‖ := by
        calc ‖b - a‖ = ‖(z - a) - (z - b)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hf.volume_far h.pos (h.small a ha).le hL)
    (hf.volume_far h.pos hb1 hL)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), gradConst]
  congr 1; ring

end

end ErdosContinuumLemniscateArea
