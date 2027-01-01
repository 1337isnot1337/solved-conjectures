import Conjectures.ConstantinescuSewing.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# The Riemann mapping theorem

We prove the theorem for an open simply connected set that has an injective holomorphic map into
the unit disc. This is the only case needed here.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

/-- The Möbius automorphism of the unit disc that takes `a` to `0`. -/
noncomputable def mob (a z : ℂ) : ℂ := (z - a) / (1 - (starRingEnd ℂ) a * z)

lemma mob_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - (starRingEnd ℂ) a * z ≠ 0 := by
  intro h
  have h1 : (starRingEnd ℂ) a * z = 1 := (sub_eq_zero.1 h).symm
  have h2 : ‖a‖ * ‖z‖ = 1 := by
    have := congrArg norm h1
    simpa using this
  nlinarith [norm_nonneg a, norm_nonneg z]

lemma mob_norm {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  have h0 := mob_den ha hz
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 h0)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [← normSq_eq_norm_sq, normSq_apply] at ha2 hz2 ⊢
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]
  nlinarith [mul_pos (sub_pos.2 ha2) (sub_pos.2 hz2)]

lemma mob_self (a : ℂ) : mob a a = 0 := by simp [mob]

lemma mob_hasDerivAt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mob a) ((1 - (‖a‖ : ℂ) ^ 2) / (1 - (starRingEnd ℂ) a * z) ^ 2) z := by
  have h0 := mob_den ha hz
  have h1 : HasDerivAt (fun z => z - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun z => 1 - (starRingEnd ℂ) a * z) (-((starRingEnd ℂ) a * 1)) z :=
    ((hasDerivAt_id z).const_mul _).const_sub 1
  have h3 := h1.fun_div h2 h0
  have e : (‖a‖ : ℂ) ^ 2 = (starRingEnd ℂ) a * a := by rw [← conj_mul']
  rw [e]
  refine HasDerivAt.congr_deriv (f := mob a) h3 ?_
  congr 1
  ring

lemma mob_differentiableOn {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (mob a) (ball 0 1) :=
  fun _ hz => (mob_hasDerivAt ha (by simpa using hz)).differentiableAt.differentiableWithinAt

lemma mob_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (mob a) (ball 0 1) := by
  intro z hz w hw h
  have hz0 := mob_den ha (by simpa using hz : ‖z‖ < 1)
  have hw0 := mob_den ha (by simpa using hw : ‖w‖ < 1)
  rw [mob, mob, div_eq_div_iff hz0 hw0] at h
  have h1 : (1 - (‖a‖ : ℂ) ^ 2) * (z - w) = 0 := by
    have e : (‖a‖ : ℂ) ^ 2 = (starRingEnd ℂ) a * a := by rw [← conj_mul']
    rw [e]
    linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exfalso
    have : ‖a‖ ^ 2 = 1 := by
      have := (sub_eq_zero.1 h2).symm
      exact_mod_cast this
    nlinarith [norm_nonneg a]
  · exact sub_eq_zero.1 h2

section Montel

variable {U : Set ℂ}

/-- Montel's theorem for functions bounded by one, along an ultrafilter. -/
lemma exists_limit (hU : IsOpen U) {F : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (hb : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ 1) :
    ∃ f : ℂ → ℂ, (∀ z ∈ U, ‖f z‖ ≤ 1) ∧
      TendstoLocallyUniformlyOn F f (hyperfilter ℕ : Filter ℕ) U := by
  have h1 : ∀ z : ℂ, ∃ w : ℂ, z ∈ U →
      ‖w‖ ≤ 1 ∧ Tendsto (fun n => F n z) (hyperfilter ℕ : Filter ℕ) (𝓝 w) := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨w, hw, hw2⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds'
        ((hyperfilter ℕ).map (fun n => F n z))
        (Filter.Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ))
          (fun n => by simpa using hb n z hz))
      exact ⟨w, fun _ => ⟨by simpa using hw, hw2⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose f hf using h1
  refine ⟨f, fun z hz => (hf z hz).1, ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have lip : ∀ n, ∀ y ∈ ball x r, dist (F n y) (F n x) ≤ 2 / r * dist y x := by
    intro n y hy
    refine dist_le_div_mul_dist_of_mapsTo_ball ((hd n).mono hrU) ?_ hy
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    calc _ ≤ ‖F n w‖ + ‖F n x‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hb n w (hrU hw), hb n x hx]
  have lip' : ∀ y ∈ ball x r, dist (f y) (f x) ≤ 2 / r * dist y x := by
    intro y hy
    refine le_of_tendsto ((hf y (hrU hy)).2.dist (hf x hx).2) (Eventually.of_forall fun n => ?_)
    exact lip n y hy
  set δ := min r (ε / 3 * (r / 2)) with hδ
  have hδ0 : 0 < δ := lt_min hr (by positivity)
  have hδ1 : ∀ y ∈ ball x δ, 2 / r * dist y x < ε / 3 := by
    intro y hy
    have h2 : dist y x < ε / 3 * (r / 2) := lt_of_lt_of_le hy (min_le_right _ _)
    calc 2 / r * dist y x < 2 / r * (ε / 3 * (r / 2)) := by gcongr
      _ = ε / 3 := by field_simp
  refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ0), ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 (hf x hx).2) (ε / 3) (by positivity)] with n hn y hy
  have hy' : y ∈ ball x r := ball_subset_ball (min_le_left _ _) hy
  have h1 := lip n y hy'
  have h2 := lip' y hy'
  have h3 := hδ1 y hy
  have h4 := dist_triangle4 (f y) (f x) (F n x) (F n y)
  rw [dist_comm (f x), dist_comm (F n x) (F n y)] at h4
  linarith

/-- Hurwitz: a nonconstant locally uniform limit of injective holomorphic functions is injective. -/
lemma injOn_of_limit (hU : IsOpen U) (hUc : IsPreconnected U) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {𝒰 : Filter ℕ} [𝒰.NeBot] (hd : ∀ n, DifferentiableOn ℂ (F n) U) (hi : ∀ n, InjOn (F n) U)
    (hl : TendstoLocallyUniformlyOn F f 𝒰 U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h0 : deriv f z₀ ≠ 0) :
    InjOn f U := by
  have hfd : DifferentiableOn ℂ f U := hl.differentiableOn (Eventually.of_forall hd) hU
  intro a ha b hb hab
  by_contra hne
  -- `f` is not locally constant at `a`
  have hA : AnalyticAt ℂ f a := hfd.analyticAt (hU.mem_nhds ha)
  have hiso : ∀ᶠ z in 𝓝[≠] a, f z ≠ f b := by
    rcases hA.eventually_eq_or_eventually_ne (analyticAt_const (v := f b)) with h | h
    · exfalso
      have h1 : EqOn f (fun _ => f b) U :=
        (hfd.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc ha h
      have h2 : f =ᶠ[𝓝 z₀] fun _ => f b := by
        filter_upwards [hU.mem_nhds hz₀] with z hz using h1 hz
      exact h0 (by rw [h2.deriv_eq]; simp)
    · exact h
  have h1 : ∀ᶠ z in 𝓝 a, z ∈ U ∧ z ≠ b ∧ (z ≠ a → f z ≠ f b) :=
    Filter.Eventually.and (hU.mem_nhds ha)
      (Filter.Eventually.and (isOpen_ne.mem_nhds hne) (eventually_nhdsWithin_iff.1 hiso))
  obtain ⟨ρ, hρ, hρ2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  have hs : IsCompact (sphere a ρ) := isCompact_sphere a ρ
  have hsne : (sphere a ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
  have hsU : sphere a ρ ⊆ U := fun z hz => (hρ2 (sphere_subset_closedBall hz)).1
  obtain ⟨m, hm, hm2⟩ : ∃ m > 0, ∀ z ∈ sphere a ρ, m ≤ ‖f z - f b‖ := by
    obtain ⟨w, hw, hw2⟩ := hs.exists_isMinOn hsne
      ((hfd.continuousOn.mono hsU).sub continuousOn_const).norm
    refine ⟨‖f w - f b‖, norm_pos_iff.2 (sub_ne_zero.2 ?_), fun z hz => hw2 hz⟩
    refine (hρ2 (sphere_subset_closedBall hw)).2.2 ?_
    rintro rfl
    simp at hw; exact hρ.ne hw
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hl _ hsU hs
  have e1 := (Metric.tendstoUniformlyOn_iff.1 hunif) (m / 4) (by positivity)
  have e2 := (Metric.tendsto_nhds.1 (hl.tendsto_at hb)) (m / 4) (by positivity)
  have e3 := (Metric.tendsto_nhds.1 (hl.tendsto_at ha)) (m / 4) (by positivity)
  obtain ⟨n, h2, h3, h4⟩ := (e1.and (e2.and e3)).exists
  have hnz : ∀ z ∈ closedBall a ρ, F n z - F n b ≠ 0 := fun z hz h =>
    (hρ2 hz).2.1 (hi n (hρ2 hz).1 hb (sub_eq_zero.1 h))
  have hdc : DiffContOnCl ℂ (fun z => (F n z - F n b)⁻¹) (ball a ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball a hρ.ne']
    exact (((hd n).mono fun z hz => (hρ2 hz).1).sub_const _).fun_inv hnz
  have hbound := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (C := 2 / m) ?_
    (subset_closure (mem_ball_self hρ))
  · have h5 : ‖F n a - F n b‖ < m / 2 := by
      have := dist_triangle4 (F n a) (f a) (f b) (F n b)
      rw [hab, dist_self, dist_comm (f b)] at this
      rw [hab] at h4
      rw [← dist_eq_norm]; linarith
    rw [norm_inv] at hbound
    have h6 : 0 < ‖F n a - F n b‖ := norm_pos_iff.2 (hnz a (mem_closedBall_self hρ.le))
    have h7 : 2 / m < ‖F n a - F n b‖⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) h6]
      simpa using h5
    linarith
  · intro z hz
    rw [frontier_ball a hρ.ne'] at hz
    have h5 := h2 z hz
    have h6 := hm2 z hz
    have h7 : m / 2 ≤ ‖F n z - F n b‖ := by
      have := dist_triangle4 (f z) (F n z) (F n b) (f b)
      rw [← dist_eq_norm] at h6 ⊢
      linarith
    rw [norm_inv, inv_le_comm₀ (by linarith) (by positivity)]
    simpa using h7

end Montel

variable {U : Set ℂ}

/-- A holomorphic function without zeros on a simply connected open set has a holomorphic
logarithm. -/
lemma exists_log (hU : IsOpen U) (hs : IsSimplyConnected U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l U ∧ ∀ z ∈ U, exp (l z) = f z := by
  obtain ⟨l, hl, hl2⟩ := exists_continuousOn_eqOn_exp_comp hs hU hf.continuousOn
    (by rintro ⟨z, hz, h⟩; exact h0 z hz h)
  refine ⟨l, fun z hz => ?_, fun z hz => hl2 hz⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  refine HasDerivAt.differentiableAt (f' := deriv f z / exp (l z)) ?_
  refine HasDerivAt.of_comp_left (hl.continuousAt (hU.mem_nhds hz)) (Complex.hasDerivAt_exp _)
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt (exp_ne_zero _) ?_
  filter_upwards [hU.mem_nhds hz] with w hw using hl2 hw

/-- The Koebe step: if `f` is injective into the disc, vanishes at `z₀` and omits a value, then
there is a map of the same kind with a larger derivative. -/
lemma koebe_step (hU : IsOpen U) (hs : IsSimplyConnected U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) (hm : MapsTo f U (ball 0 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) (h0 : f z₀ = 0) {w : ℂ} (hw : ‖w‖ < 1) (hwU : ∀ z ∈ U, f z ≠ w) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ InjOn g U ∧ MapsTo g U (ball 0 1) ∧ g z₀ = 0 ∧
      ‖deriv f z₀‖ < ‖deriv g z₀‖ := by
  have hU₀ := hU.mem_nhds hz₀
  have hm' : ∀ z ∈ U, ‖f z‖ < 1 := fun z hz => by simpa using hm hz
  have hkd : DifferentiableOn ℂ (fun z => mob w (f z)) U := (mob_differentiableOn hw).comp hf hm
  obtain ⟨l, hl, hl2⟩ := exists_log hU hs hkd (by
    intro z hz h
    exact hwU z hz (mob_injOn hw (hm hz) (by simpa using hw) (by simpa [mob_self] using h)))
  set h : ℂ → ℂ := fun z => exp (l z / 2) with hh
  have hhd : DifferentiableOn ℂ h U := (hl.div_const 2).cexp
  have hsq : ∀ z ∈ U, h z * h z = mob w (f z) := by
    intro z hz
    rw [hh, ← hl2 z hz, ← Complex.exp_add]
    ring_nf
  have hh1 : ∀ z ∈ U, ‖h z‖ < 1 := by
    intro z hz
    have h1 := mob_norm hw (hm' z hz)
    rw [← hsq z hz, norm_mul] at h1
    nlinarith [norm_nonneg (h z)]
  have hhi : InjOn h U := by
    intro x hx y hy hxy
    refine hi hx hy (mob_injOn hw (hm hx) (hm hy) ?_)
    rw [← hsq x hx, ← hsq y hy, hxy]
  have hhm : MapsTo h U (ball 0 1) := fun z hz => by simpa using hh1 z hz
  have ha := hh1 z₀ hz₀
  refine ⟨fun z => mob (h z₀) (h z), (mob_differentiableOn ha).comp hhd hhm,
    fun x hx y hy hxy => hhi hx hy (mob_injOn ha (hhm hx) (hhm hy) hxy),
    fun z hz => by simpa using mob_norm ha (hh1 z hz), mob_self _, ?_⟩
  have hdh := (hhd.differentiableAt hU₀).hasDerivAt
  have hdf := (hf.differentiableAt hU₀).hasDerivAt
  have d1 : HasDerivAt (fun z => mob (h z₀) (h z)) _ z₀ := (mob_hasDerivAt ha ha).comp z₀ hdh
  have d2 : HasDerivAt (fun z => mob w (f z)) _ z₀ :=
    (mob_hasDerivAt hw (hm' z₀ hz₀)).comp z₀ hdf
  have d3 : HasDerivAt (fun z => mob w (f z))
      (deriv h z₀ * h z₀ + h z₀ * deriv h z₀) z₀ := by
    refine (hdh.fun_mul hdh).congr_of_eventuallyEq ?_
    filter_upwards [hU₀] with z hz using (hsq z hz).symm
  have e := d2.unique d3
  have hwh : ‖w‖ = ‖h z₀‖ * ‖h z₀‖ := by
    have := hsq z₀ hz₀
    rw [h0] at this
    rw [← norm_mul, this]; simp [mob]
  rw [d1.deriv, norm_mul]
  rw [h0] at e
  simp only [mul_zero, sub_zero, one_pow, div_one] at e
  have e' := congrArg norm e
  set s := ‖h z₀‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hw1 : ‖(1 - (‖w‖ : ℂ) ^ 2)‖ = 1 - (s * s) ^ 2 := by
    have : (1 - (‖w‖ : ℂ) ^ 2) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg w]), hwh]
  have hw2 : ‖(1 - (s : ℂ) ^ 2)‖ = 1 - s ^ 2 := by
    have : (1 - (s : ℂ) ^ 2) = ((1 - s ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  have hw3 : ‖(1 - (starRingEnd ℂ) (h z₀) * h z₀) ^ 2‖ = (1 - s ^ 2) ^ 2 := by
    rw [norm_pow, conj_mul', hw2]
  rw [norm_mul, hw1, mul_comm (deriv h z₀), ← two_mul, norm_mul, norm_mul] at e'
  rw [norm_div, hw2, hw3]
  simp only [Complex.norm_ofNat] at e'
  have hp : 0 < 1 - s ^ 2 := by nlinarith
  have hdh0 : deriv h z₀ ≠ 0 := deriv_ne_zero_of_injOn hU hhd hhi hz₀
  have hdp : 0 < ‖deriv h z₀‖ := norm_pos_iff.2 hdh0
  change _ = 2 * (s * _) at e'
  have e3 : (1 - s ^ 2) / (1 - s ^ 2) ^ 2 * ‖deriv h z₀‖ = ‖deriv h z₀‖ / (1 - s ^ 2) := by
    field_simp
  rw [e3, lt_div_iff₀ hp]
  have e4 : (1 + s ^ 2) * (‖deriv f z₀‖ * (1 - s ^ 2)) = 2 * s * ‖deriv h z₀‖ := by
    linear_combination e'
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hdp (pow_pos (sub_pos.2 ha) 2), mul_le_mul_of_nonneg_left hcon
    (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)]

/-- **Riemann mapping theorem**, for a simply connected open set that has an injective holomorphic
map into the disc. -/
theorem exists_riemann_map (hU : IsOpen U) (hs : IsSimplyConnected U) {e : ℂ → ℂ}
    (he : DifferentiableOn ℂ e U) (hei : InjOn e U) (hem : MapsTo e U (ball 0 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) :
    ∃ f g : ℂ → ℂ, DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      MapsTo f U (ball 0 1) ∧ MapsTo g (ball 0 1) U ∧ (∀ z ∈ U, g (f z) = z) ∧
      (∀ w ∈ ball (0 : ℂ) 1, f (g w) = w) ∧ f z₀ = 0 := by
  have hUc : IsPreconnected U := hs.isPathConnected.isConnected.isPreconnected
  let Fam : Set (ℂ → ℂ) :=
    {f | DifferentiableOn ℂ f U ∧ InjOn f U ∧ MapsTo f U (ball 0 1) ∧ f z₀ = 0}
  let V : Set ℝ := (fun f => ‖deriv f z₀‖) '' Fam
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  have hVb : BddAbove V := by
    refine ⟨1 / r, ?_⟩
    rintro _ ⟨f, ⟨h1, -, h3, h4⟩, rfl⟩
    refine norm_deriv_le_div_of_mapsTo_ball (h1.mono hrU) ?_ hr
    rw [h4]
    exact fun z hz => ball_subset_closedBall (h3 (hrU hz))
  have hen : ‖e z₀‖ < 1 := by simpa using hem hz₀
  have hE : (fun z => mob (e z₀) (e z)) ∈ Fam :=
    ⟨(mob_differentiableOn hen).comp he hem,
      fun x hx y hy hxy => hei hx hy (mob_injOn hen (hem hx) (hem hy) hxy),
      fun z hz => by simpa using mob_norm hen (by simpa using hem hz), mob_self _⟩
  have hVn : V.Nonempty := ⟨_, _, hE, rfl⟩
  obtain ⟨u, -, hu1, hu2⟩ := exists_seq_tendsto_sSup hVn hVb
  choose F hF hFu using hu2
  have hM : 0 < sSup V :=
    lt_of_lt_of_le (norm_pos_iff.2 (deriv_ne_zero_of_injOn hU hE.1 hE.2.1 hz₀))
      (le_csSup hVb ⟨_, hE, rfl⟩)
  obtain ⟨f, hf1, hfl⟩ := exists_limit hU (fun n => (hF n).1)
    (fun n z hz => by simpa using (ball_subset_closedBall ((hF n).2.2.1 hz)))
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hdl := (hfl.deriv (Eventually.of_forall fun n => (hF n).1) hU).tendsto_at hz₀
  have hfM : ‖deriv f z₀‖ = sSup V := by
    refine tendsto_nhds_unique hdl.norm ?_
    refine (hu1.mono_left hle).congr fun n => ?_
    exact (hFu n).symm
  have hf0 : deriv f z₀ ≠ 0 := norm_pos_iff.1 (hfM ▸ hM)
  have hfd : DifferentiableOn ℂ f U :=
    hfl.differentiableOn (Eventually.of_forall fun n => (hF n).1) hU
  have hfi : InjOn f U :=
    injOn_of_limit hU hUc (fun n => (hF n).1) (fun n => (hF n).2.1) hfl hz₀ hf0
  have hfz : f z₀ = 0 := by
    refine tendsto_nhds_unique (hfl.tendsto_at hz₀) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact (hF n).2.2.2.symm
  have hfm : MapsTo f U (ball 0 1) := by
    intro z hz
    have h1 : f '' U ⊆ interior (closedBall 0 1) :=
      interior_maximal (by rintro _ ⟨y, hy, rfl⟩; simpa using hf1 y hy)
        (isOpen_image_of_injOn hU hfd hfi)
    rw [interior_closedBall _ one_ne_zero] at h1
    exact h1 (mem_image_of_mem f hz)
  have hsurj : ∀ w ∈ ball (0 : ℂ) 1, ∃ z ∈ U, f z = w := by
    intro w hw
    by_contra hcon
    push Not at hcon
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := koebe_step hU hs hfd hfi hfm hz₀ hfz (by simpa using hw) hcon
    have := le_csSup hVb ⟨g, ⟨g1, g2, g3, g4⟩, rfl⟩
    rw [hfM] at g5
    exact absurd g5 (not_lt.2 this)
  let g := Function.invFunOn f U
  have hg : ∀ z ∈ U, g (f z) = z := fun z hz => hfi.leftInvOn_invFunOn hz
  refine ⟨f, g, hfd, ?_, hfm, ?_, hg, ?_, hfz⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hsurj w hw
    exact (differentiableAt_leftInv hU hfd hg hz).1.differentiableWithinAt
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hsurj w hw
    rwa [hg z hz]
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hsurj w hw
    rw [hg z hz]

end ConstantinescuSewing
