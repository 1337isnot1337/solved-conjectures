import Conjectures.ErdosContinuumLemniscateArea.Local
import Conjectures.ErdosContinuumLemniscateArea.Covering
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Summation of the local estimates

A Vitali covering and the maximal inequality turn the local estimates into a bound for the
integral of the negative part of the potential of `Q` against the smoothed equilibrium density.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate ENNReal

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {K : Set ℂ} {m n : ℕ} {x : Fin m → ℂ} {y : Fin n → ℂ} {c ε : ℝ}

/-- A bound for the first two derivatives of the smooth step. -/
def stepB : ℝ := exists_step_bounds.choose

lemma stepB_pos : 0 < stepB := exists_step_bounds.choose_spec.1

lemma stepB_spec : ∀ t, |deriv step t| ≤ stepB ∧ |deriv (deriv step) t| ≤ stepB :=
  exists_step_bounds.choose_spec.2

/-- The integral of the negative part of the potential of `Q`. -/
def negMass (c : ℝ) (y : Fin n → ℂ) (ε : ℝ) (x : Fin m → ℂ) : ℝ :=
  ∫ z, max 0 (-logp c y z) * dens (1 / m) ε (prodFun 1 x) z

/-- The part of the gradient of the potential of `Q` that the potential of `p` does not see. -/
def excess (c : ℝ) (y : Fin n → ℂ) (ε : ℝ) (x : Fin m → ℂ) (z : ℂ) : ℝ :=
  max 0 (lgrad (1 / n) (prodFun c y) z - 2 * ‖dpot (1 / m) ε (prodFun 1 x) z‖)

lemma exists_touching (hn : 0 < n) (hc : 0 < c) {o : ℂ} (ho : ‖prodFun c y o‖ < 1) :
    ∃ d, 0 < d ∧ (∀ z ∈ ball o d, ‖prodFun c y z‖ < 1) ∧
      ∃ y₀, ‖y₀ - o‖ = d ∧ ‖prodFun c y y₀‖ = 1 := by
  set Q := prodFun (c : ℂ) y
  have hQ : Continuous Q := (differentiable_prodFun _ y).continuous
  set S := {z | 1 ≤ ‖Q z‖} with hS
  have hSc : IsClosed S := isClosed_le continuous_const hQ.norm
  have hSn : S.Nonempty := by
    obtain ⟨ρ, hρ, h⟩ := exists_large (x := y) hn (c := (c : ℂ)) (by exact_mod_cast hc.ne') 1
    exact ⟨(ρ : ℂ), h _ (by simp [abs_of_pos (show 0 < ρ by linarith)])⟩
  obtain ⟨y₀, hy, hd⟩ := hSc.exists_infDist_eq_dist hSn o
  have hd0 : 0 < dist o y₀ := dist_pos.2 fun h => by
    have h1 : 1 ≤ ‖Q y₀‖ := hy
    rw [← h] at h1; linarith
  have hb : ∀ z ∈ ball o (dist o y₀), ‖Q z‖ < 1 := fun z hz => by
    by_contra hcon
    have h1 := infDist_le_dist_of_mem (x := o) (show z ∈ S from not_lt.1 hcon)
    rw [hd, dist_comm o z] at h1
    exact absurd (mem_ball.1 hz) (not_lt.2 h1)
  refine ⟨dist o y₀, hd0, hb, y₀, by rw [dist_comm, dist_eq_norm], le_antisymm ?_ hy⟩
  exact (pos_part_le hn hd0 hb).1 y₀ (by rw [mem_closedBall, dist_comm])

/-- The constant of the maximal inequality used below. -/
def maxConst : ℝ := 2 * Real.pi * 70 ^ 4

lemma maxConst_pos : 0 < maxConst := by have := Real.pi_pos; unfold maxConst; positivity

lemma sum_sq_le {ι : Type*} (s : Finset ι) {o : ι → ℂ} {d : ι → ℝ} (hd : ∀ i ∈ s, 0 < d i)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => ball (o i) (d i / 10)) {f : ℂ → ℝ}
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hfi : ∀ a ρ, IntegrableOn f (ball a ρ)) {M : ℝ}
    (hM : 0 ≤ M) (h : ∫⁻ z, ENNReal.ofReal (f z) ^ 2 ≤ ENNReal.ofReal M) :
    ∑ i ∈ s, ((∫ z in ball (o i) (7 * d i), f z) / d i) ^ 2 ≤ maxConst * M := by
  have hI : ∀ i, 0 ≤ ∫ z in ball (o i) (7 * d i), f z := fun i => integral_nonneg hf0
  have h1 := sum_averages_le (x := o) (r := fun i => d i / 10)
    (a := fun i => (∫ z in ball (o i) (7 * d i), f z) / (d i / 10) ^ 2) s
    (fun i hi => by have := hd i hi; positivity) (fun i _ => div_nonneg (hI i) (by positivity))
    (N := 70) (by norm_num) hdisj hf.ennreal_ofReal fun i hi => by
      have := hd i hi
      rw [div_mul_cancel₀ _ (by positivity), show 70 * (d i / 10) = 7 * d i by ring]
      exact (ofReal_integral_eq_lintegral_ofReal (hfi _ _) (Eventually.of_forall hf0)).le
  have hπ := Real.pi_pos
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _] at h1
  have h2 := h1.trans (mul_le_mul_right h _)
  rw [← ENNReal.ofReal_mul (by positivity)] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have h4 : ∑ i ∈ s, ((∫ z in ball (o i) (7 * d i), f z) / (d i / 10) ^ 2 * (d i / 10)) ^ 2 =
      100 * ∑ i ∈ s, ((∫ z in ball (o i) (7 * d i), f z) / d i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hd i hi
    field_simp; norm_num
  rw [h4] at h3
  unfold maxConst
  linarith

/-- The disjoint discs have total area at most that of the lemniscate. -/
lemma sum_radii_le {ι : Type*} (s : Finset ι) {o : ι → ℂ} {d : ι → ℝ} (hd : ∀ i ∈ s, 0 < d i)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => ball (o i) (d i / 10)) {S : Set ℂ}
    (hS : ∀ i ∈ s, ball (o i) (d i) ⊆ S) {A : ℝ} (hA : 0 ≤ A) (h : volume S ≤ ENNReal.ofReal A) :
    Real.pi * ∑ i ∈ s, d i ^ 2 ≤ 100 * A := by
  have hπ := Real.pi_pos
  have h1 : volume (⋃ i ∈ s, ball (o i) (d i / 10)) ≤ ENNReal.ofReal A :=
    (measure_mono (iUnion₂_subset fun i hi => (ball_subset_ball (by
      linarith [hd i hi])).trans (hS i hi))).trans h
  rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball,
    Finset.sum_congr rfl fun i hi => volume_ball_ofReal (o i) (by linarith [hd i hi]),
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity,
    ENNReal.ofReal_le_ofReal_iff hA] at h1
  have h2 : ∑ i ∈ s, Real.pi * (d i / 10) ^ 2 = Real.pi * (∑ i ∈ s, d i ^ 2) / 100 := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  linarith

/-- The constant of the global estimate. -/
def globConst : ℝ := 1764 * (5 * stepB + 2) *
  (maxConst + 2 * (maxConst * (8 * gradConst) + (49 * Real.pi) ^ 2 * (100 / Real.pi)))

lemma globConst_pos : 0 < globConst := by
  have h1 := stepB_pos
  have h2 := maxConst_pos
  have h3 := gradConst_pos
  have h4 := Real.pi_pos
  unfold globConst; positivity

lemma product_split {W E T κ : ℝ} (hκ : 0 < κ) :
    (W + (E + T)) * (E + T) ≤ κ * W ^ 2 + (1 + 1 / κ) * (2 * (E ^ 2 + T ^ 2)) := by
  have h1 : W * (E + T) ≤ κ * W ^ 2 + 1 / κ * (E + T) ^ 2 := by
    have h2 : κ * W ^ 2 + 1 / κ * (E + T) ^ 2 - W * (E + T) =
        (κ * W - (E + T) / 2) ^ 2 / κ + 3 / 4 * ((E + T) ^ 2 / κ) := by field_simp; ring
    have h3 : 0 ≤ (κ * W - (E + T) / 2) ^ 2 / κ + 3 / 4 * ((E + T) ^ 2 / κ) := by positivity
    linarith
  have h4 : (E + T) ^ 2 ≤ 2 * (E ^ 2 + T ^ 2) := by nlinarith [sq_nonneg (E - T)]
  have h5 : (1 + 1 / κ) * (E + T) ^ 2 ≤ (1 + 1 / κ) * (2 * (E ^ 2 + T ^ 2)) := by gcongr
  nlinarith

/-- **The global estimate.** The area of `{|Q| ≤ 1}` is at most `a ^ 4`. -/
theorem Encloses.negMass_le (h : Encloses K x) (hn : 0 < n) (hc : 0 < c) (hy : ∀ j, y j ∈ K)
    (hε : 0 < ε) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 256)
    (hA : volume {z | ‖prodFun c y z‖ ≤ 1} ≤ ENNReal.ofReal (a ^ 4)) {M : ℝ} (hM : 0 ≤ M)
    (hex : ∫⁻ z, ENNReal.ofReal (excess c y ε x z) ^ 2 ≤ ENNReal.ofReal M) {κ : ℝ} (hκ : 0 < κ) :
    negMass c y ε x ≤ globConst * (κ * M + (1 + 1 / κ) * a ^ 2) := by
  classical
  have hπ := Real.pi_pos
  set P := prodFun 1 x with hP
  set Q := prodFun (c : ℂ) y with hQ
  have hPd : Differentiable ℂ P := differentiable_prodFun 1 x
  have hQd : Differentiable ℂ Q := differentiable_prodFun _ y
  have hG : SmoothPot (pot (1 / m) ε P) (dpot (1 / m) ε P) (dens (1 / m) ε P) :=
    smoothPot_pot h.pos one_ne_zero hε _
  set w := dens (1 / m) ε P with hw
  have hw0 : ∀ z, 0 ≤ w z := dens_nonneg (by positivity) hε
  set f : ℂ → ℝ := fun z => max 0 (-logp c y z) * w z with hf
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (le_max_left _ _) (hw0 z)
  have hfi : Integrable f := integrable_mul_cont
    (fun a ρ => integrableOn_zero.sup (integrableOn_logp hc a ρ).neg) hG.cont hG.supp
  have hwi : Integrable w := hG.cont.integrable_of_hasCompactSupport hG.supp
  set Λ := 1 / a with hΛd
  have hΛ : 256 ≤ Λ := by rw [hΛd, le_div_iff₀ ha]; linarith
  -- the three parts of the averages
  set e := excess c y ε x with he
  have hem : Measurable e := measurable_const.max ((measurable_lgrad hQd).sub
    (measurable_const.mul hG.smooth'.continuous.measurable.norm))
  have hei : ∀ a ρ, IntegrableOn e (ball a ρ) := fun a ρ => integrableOn_zero.sup
    ((integrableOn_lgrad hQd a ρ).sub
      (integrableOn_ball (continuous_const.mul hG.smooth'.continuous.norm) a ρ))
  set u : ℂ → ℝ := fun z => max 0 (lgrad (1 / m) P z - Λ) with hu
  have hum : Measurable u := measurable_const.max ((measurable_lgrad hPd).sub_const Λ)
  have hui : ∀ a ρ, IntegrableOn u (ball a ρ) := fun a ρ => integrableOn_zero.sup
    ((integrableOn_lgrad hPd a ρ).sub (integrableOn_ball continuous_const a ρ))
  have huM : ∫⁻ z, ENNReal.ofReal (u z) ^ 2 ≤ ENNReal.ofReal (8 * gradConst * a ^ 2) := by
    have h1 := lintegral_excess_le (measurable_lgrad (k := 1 / m) hPd) gradConst_pos.le
      (show (0 : ℝ) < 256 by norm_num) hΛ fun L hL => by
        refine (measure_mono fun z hz => ?_).trans (h.volume_gradient hL)
        have hz' : L ≤ lgrad (1 / m) P z := hz
        by_cases h1 : 1 < ‖P z‖
        · rw [lgrad, indicator_of_mem (show z ∈ {z | 1 < ‖P z‖} from h1)] at hz'
          exact ⟨h1, hz'⟩
        · rw [lgrad, indicator_of_notMem (show z ∉ {z | 1 < ‖P z‖} from h1)] at hz'
          linarith
    have h2 : ∀ z, ENNReal.ofReal (u z) = ENNReal.ofReal (lgrad (1 / m) P z - Λ) := fun z => by
      rw [hu]; simp only
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
    simp only [h2]
    refine h1.trans (le_of_eq ?_)
    rw [hΛd]; congr 1; field_simp
  -- the compact set where the potential is not close to zero
  have hR0 : 0 ≤ globConst * (κ * M + (1 + 1 / κ) * a ^ 2) := by
    have := globConst_pos; positivity
  suffices hs : ∀ s : ℝ, 0 < s → ∫ z, f z ≤ globConst * (κ * M + (1 + 1 / κ) * a ^ 2) +
      s * ∫ z, w z by
    have hI : 0 ≤ ∫ z, w z := integral_nonneg hw0
    refine le_of_forall_pos_le_add fun t ht => (hs (t / ((∫ z, w z) + 1)) (by positivity)).trans ?_
    have : t / ((∫ z, w z) + 1) * ∫ z, w z ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  intro s hs
  set F := tsupport w ∩ {z | ‖Q z‖ ≤ Real.exp (-s)} with hF
  have hFc : IsCompact F := hG.supp.isCompact.inter_right
    (isClosed_le hQd.continuous.norm continuous_const)
  have hFQ : ∀ z ∈ F, ‖Q z‖ < 1 := fun z hz => hz.2.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have hFP : ∀ z ∈ F, 1 ≤ ‖P z‖ := fun z hz => by
    refine closure_minimal (fun u hu => ?_) (isClosed_le continuous_const hPd.continuous.norm) hz.1
    by_contra hcon
    have h1 : ‖P u‖ < 1 := not_le.1 hcon
    exact hu (dens_eq_zero hε (Or.inl (pow_le_one₀ (norm_nonneg _) h1.le)))
  have ht : ∀ o : F, ∃ d, 0 < d ∧ (∀ z ∈ ball (o : ℂ) d, ‖Q z‖ < 1) ∧
      ∃ y₀, ‖y₀ - (o : ℂ)‖ = d ∧ ‖Q y₀‖ = 1 := fun o => exists_touching hn hc (hFQ o o.2)
  choose d hd hdE y₀ hy₀ hQ₀ using ht
  have hd1 : ∀ o, 4 * d o ≤ 1 := fun o => by
    have h1 : volume (ball (o : ℂ) (d o)) ≤ ENNReal.ofReal (a ^ 4) :=
      (measure_mono fun z hz => (hdE o z hz).le).trans hA
    rw [volume_ball_ofReal _ (hd o).le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : a ^ 4 ≤ (1 / 256) ^ 4 := pow_le_pow_left₀ ha.le ha1 4
    by_contra hcon
    push Not at hcon
    nlinarith [Real.two_le_pi, hd o]
  obtain ⟨t, ht⟩ := hFc.elim_finite_subcover (fun o : F => ball (o : ℂ) (d o / 10))
    (fun _ => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (by
      have := hd ⟨z, hz⟩; positivity)⟩
  obtain ⟨v, hvt, hvd, hvc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (t : Set F) (fun o => (o : ℂ)) (fun o => d o / 10) 1 (fun o _ => by linarith [hd1 o]) 5
    (by norm_num)
  have hvf : v.Finite := t.finite_toSet.subset hvt
  set r := hvf.toFinset with hr
  have hrv : (r : Set F) = v := hvf.coe_toFinset
  have hdisj : (r : Set F).PairwiseDisjoint fun o => ball (o : ℂ) (d o / 10) := by
    rw [hrv]; exact hvd.mono fun o => ball_subset_closedBall
  have hcover : F ⊆ ⋃ o ∈ r, ball (o : ℂ) (d o) := by
    intro z hz
    obtain ⟨o, ho, hzo⟩ := mem_iUnion₂.1 (ht hz)
    obtain ⟨b, hb, hob⟩ := hvc o ho
    refine mem_iUnion₂.2 ⟨b, hvf.mem_toFinset.2 hb, ?_⟩
    have h1 := mem_closedBall.1 (hob (ball_subset_closedBall hzo))
    rw [mem_ball]; linarith [hd b]
  -- one disc
  set T : F → ℝ := fun o => 49 * Real.pi * Λ * d o with hT
  have hone : ∀ o : F, ∫ z in ball (o : ℂ) (d o), f z ≤ 1764 * (5 * stepB + 2) *
      (κ * ((∫ z in ball (o : ℂ) (7 * d o), e z) / d o) ^ 2 + (1 + 1 / κ) *
        (2 * (((∫ z in ball (o : ℂ) (7 * d o), u z) / d o) ^ 2 + T o ^ 2))) := by
    intro o
    have hdo := hd o
    have h1 := h.local_estimate hn hc hy hε stepB_pos stepB_spec hdo (hd1 o) (hFP o o.2)
      (hdE o) (hy₀ o) (hQ₀ o)
    have hc49 : ∫ z in ball (o : ℂ) (7 * d o), Λ = d o * T o := by
      rw [setIntegral_const, volume_real_ball' _ (by positivity), smul_eq_mul, hT]; ring
    have h2 : ∫ z in ball (o : ℂ) (7 * d o), lgrad (1 / m) P z ≤
        (∫ z in ball (o : ℂ) (7 * d o), u z) + d o * T o := by
      rw [← hc49, ← integral_add (hui _ _) (integrableOn_ball continuous_const _ _)]
      refine setIntegral_mono (integrableOn_lgrad hPd _ _)
        ((hui _ _).add (integrableOn_ball continuous_const _ _)) fun z => ?_
      have : lgrad (1 / m) P z - Λ ≤ u z := le_max_right _ _
      simp only; linarith
    have h3 : ∫ z in ball (o : ℂ) (7 * d o), lgrad (1 / n) Q z ≤
        (∫ z in ball (o : ℂ) (7 * d o), e z) + ∫ z in ball (o : ℂ) (7 * d o), lgrad (1 / m) P z := by
      rw [← integral_add (hei _ _) (integrableOn_lgrad hPd _ _)]
      refine setIntegral_mono (integrableOn_lgrad hQd _ _)
        ((hei _ _).add (integrableOn_lgrad hPd _ _)) fun z => ?_
      have h4 : lgrad (1 / n) Q z - 2 * ‖dpot (1 / m) ε P z‖ ≤ e z := le_max_right _ _
      have h5 := two_dpot_le (k := 1 / m) (q := P) hε z
      simp only; linarith
    have h4 : ∫ z in ball (o : ℂ) (4 * d o), lgrad (1 / m) P z ≤
        ∫ z in ball (o : ℂ) (7 * d o), lgrad (1 / m) P z :=
      setIntegral_mono_set (integrableOn_lgrad hPd _ _) (Eventually.of_forall lgrad_nonneg)
        (Eventually.of_forall (ball_subset_ball (by linarith)))
    set W := (∫ z in ball (o : ℂ) (7 * d o), e z) / d o
    set E := (∫ z in ball (o : ℂ) (7 * d o), u z) / d o
    have h5 : (∫ z in ball (o : ℂ) (4 * d o), lgrad (1 / m) P z) / d o ≤ E + T o := by
      rw [show E + T o = ((∫ z in ball (o : ℂ) (7 * d o), u z) + d o * T o) / d o by
        simp only [E]; field_simp]
      gcongr; linarith
    have h6 : (∫ z in ball (o : ℂ) (7 * d o), lgrad (1 / n) Q z) / d o ≤ W + (E + T o) := by
      rw [show W + (E + T o) = ((∫ z in ball (o : ℂ) (7 * d o), e z) +
        ((∫ z in ball (o : ℂ) (7 * d o), u z) + d o * T o)) / d o by
        simp only [W, E]; field_simp]
      gcongr; linarith
    have hB := stepB_pos
    have h7 : 0 ≤ (∫ z in ball (o : ℂ) (4 * d o), lgrad (1 / m) P z) / d o :=
      div_nonneg (integral_nonneg lgrad_nonneg) hdo.le
    have h8 : 0 ≤ (∫ z in ball (o : ℂ) (7 * d o), lgrad (1 / n) Q z) / d o :=
      div_nonneg (integral_nonneg lgrad_nonneg) hdo.le
    calc _ ≤ _ := h1
      _ ≤ 1764 * (5 * stepB + 2) * ((W + (E + T o)) * (E + T o)) := by
          rw [mul_assoc (1764 * (5 * stepB + 2))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h6 h5 h7 (h8.trans h6)) (by positivity)
      _ ≤ _ := by gcongr; exact product_split hκ
  -- the sum
  have hsW := sum_sq_le r (fun o _ => hd o) hdisj hem (fun _ => le_max_left _ _) hei hM hex
  have hsE := sum_sq_le r (fun o _ => hd o) hdisj hum (fun _ => le_max_left _ _) hui
    (by have := gradConst_pos; positivity) huM
  have hsT : ∑ o ∈ r, T o ^ 2 ≤ (49 * Real.pi) ^ 2 * (100 / Real.pi) * a ^ 2 := by
    have h1 := sum_radii_le r (fun o _ => hd o) hdisj (S := {z | ‖Q z‖ ≤ 1})
      (fun o _ z hz => (hdE o z hz).le) (by positivity) hA
    have h2 : ∑ o ∈ r, T o ^ 2 = (49 * Real.pi) ^ 2 / a ^ 2 * ∑ o ∈ r, d o ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [hT, hΛd]; simp only; field_simp
    have h3 : ∑ o ∈ r, d o ^ 2 ≤ 100 * a ^ 4 / Real.pi := by
      rw [le_div_iff₀ hπ]; linarith
    rw [h2]
    calc _ ≤ (49 * Real.pi) ^ 2 / a ^ 2 * (100 * a ^ 4 / Real.pi) := by gcongr
      _ = _ := by field_simp
  have hF1 : ∫ z in F, f z ≤ ∑ o ∈ r, ∫ z in ball (o : ℂ) (d o), f z := by
    simp only [← integral_indicator measurableSet_ball, ← integral_indicator hFc.measurableSet]
    rw [← integral_finsetSum _ fun o _ => hfi.indicator measurableSet_ball]
    refine integral_mono (hfi.indicator hFc.measurableSet)
      (integrable_finsetSum _ fun o _ => hfi.indicator measurableSet_ball) fun z => ?_
    have hnn : ∀ o ∈ r, 0 ≤ (ball (o : ℂ) (d o)).indicator f z := fun o _ =>
      indicator_nonneg (fun _ _ => hf0 _) z
    by_cases hz : z ∈ F
    · obtain ⟨o, ho, hzo⟩ := mem_iUnion₂.1 (hcover hz)
      simp only [indicator_of_mem hz]
      calc f z = (ball (o : ℂ) (d o)).indicator f z := (indicator_of_mem hzo f).symm
        _ ≤ _ := Finset.single_le_sum hnn ho
    · simp only [indicator_of_notMem hz]
      exact Finset.sum_nonneg hnn
  have hF2 : ∫ z in F, f z ≤ globConst * (κ * M + (1 + 1 / κ) * a ^ 2) := by
    refine hF1.trans ((Finset.sum_le_sum fun o _ => hone o).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, globConst, mul_assoc (1764 * (5 * stepB + 2))]
    have hB := stepB_pos
    have hG0 := gradConst_pos
    have hm := maxConst_pos
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set Z := maxConst * (8 * gradConst) + (49 * Real.pi) ^ 2 * (100 / Real.pi) with hZ
    have hZ0 : 0 ≤ Z := by positivity
    calc _ ≤ κ * (maxConst * M) + (1 + 1 / κ) * (2 * (maxConst * (8 * gradConst * a ^ 2) +
          (49 * Real.pi) ^ 2 * (100 / Real.pi) * a ^ 2)) := by gcongr
      _ = maxConst * (κ * M) + 2 * Z * ((1 + 1 / κ) * a ^ 2) := by rw [hZ]; ring
      _ ≤ (maxConst + 2 * Z) * (κ * M) + (maxConst + 2 * Z) * ((1 + 1 / κ) * a ^ 2) := by
          gcongr <;> linarith
      _ = _ := by ring
  have hF3 : ∫ z in Fᶜ, f z ≤ s * ∫ z, w z := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on hfi.integrableOn (hwi.const_mul s).integrableOn
      hFc.measurableSet.compl fun z hz => ?_).trans (setIntegral_le_integral (hwi.const_mul s)
        (Eventually.of_forall fun z => mul_nonneg hs.le (hw0 z)))
    by_cases hwz : w z = 0
    · simp only [hf, hwz, mul_zero, le_refl]
    · refine mul_le_mul_of_nonneg_right (max_le hs.le ?_) (hw0 z)
      have h1 : Real.exp (-s) < ‖Q z‖ := by
        by_contra hcon
        exact hz ⟨subset_tsupport w hwz, not_lt.1 hcon⟩
      have h2 : -s ≤ Real.log ‖Q z‖ := by
        rw [Real.le_log_iff_exp_le ((Real.exp_pos _).trans h1)]; exact h1.le
      have h3 : (1 : ℝ) / n ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
      have h4 : (0 : ℝ) ≤ 1 / n := by positivity
      change -(1 / (n : ℝ) * Real.log ‖Q z‖) ≤ s
      nlinarith
  rw [← integral_add_compl hFc.measurableSet hfi]
  exact add_le_add hF2 hF3

end

end ErdosContinuumLemniscateArea
