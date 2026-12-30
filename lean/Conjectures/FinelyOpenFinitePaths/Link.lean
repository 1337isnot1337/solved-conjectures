import Conjectures.FinelyOpenFinitePaths.Core
import Conjectures.FinelyOpenFinitePaths.Exit

/-!
# The Keldysh measure and the difference of two potentials

Let `V` be a finely open subset of `ball c R` and `B = ball c (2 * R)`.  The Green potential of the
Keldysh measure is the swept function of the Green function `G x` of `B` on the part of the base of
`Vᶜ` in `B`.  The difference `U` of `G x` and this function has the Laplacian `μ - δ_x`, and it is
small near all points of `Vᶜ` outside a polar set.
-/

open MeasureTheory Set Filter Metric Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace FinelyOpenFinitePaths

variable {n : ℕ} {c x : Eu n} {R : ℝ} {V : Set (Eu n)}

/-- The part of the base of the complement of `V` in the ball. -/
def baseIn (V : Set (Eu n)) (c : Eu n) (R : ℝ) : Set (Eu n) := base Vᶜ ∩ ball c (2 * R)

/-- The Green function of the ball, swept on the base of the complement of `V`. -/
noncomputable def sw (V : Set (Eu n)) (c : Eu n) (R : ℝ) (x : Eu n) : Eu n → ℝ≥0∞ :=
  swept (ball c (2 * R)) (baseIn V c R) (green c (2 * R) x)

/-- The difference of the Green function and its swept function, normalised and set to `0` outside
the smaller ball. -/
noncomputable def dif (V : Set (Eu n)) (c : Eu n) (R : ℝ) (x : Eu n) : Eu n → ℝ :=
  (ball c R).indicator fun y => (green c (2 * R) x y - sw V c R x y).toReal / kap n

/-- The points of the complement of `V` that need a separate argument. -/
def exc (V : Set (Eu n)) (c : Eu n) (R : ℝ) (x : Eu n) : Set (Eu n) :=
  Vᶜ \ base Vᶜ ∪ {y ∈ baseIn V c R | sw V c R x y < green c (2 * R) x y}

lemma sw_le (hn : 2 ≤ n) (hR : 0 < R) (hx : x ∈ ball c (2 * R)) (y : Eu n) :
    sw V c R x y ≤ green c (2 * R) x y :=
  (swept_le_reduced y).trans (reduced_le (superharmonicOn_green hn (by positivity) hx)
    (fun _ _ => le_rfl) y)

lemma isPolar_exc (hFC : FundamentalConvergence n) (hB : BaseTheorem n) : IsPolar (exc V c R x) := by
  refine (hB Vᶜ).2.union ((isPolar_exceptional hFC (isOpen_ball (x := c) (ε := 2 * R))
    (A := baseIn V c R) (g := green c (2 * R) x)).mono fun y hy => ⟨hy.1.2, ?_⟩)
  exact hy.2.trans_le (le_reduced hy.1)

lemma notMem_exc (hVo : FinelyOpen V) (hx : x ∈ V) : x ∉ exc V c R x := by
  rintro (h | h)
  · exact h.1 hx
  · exact base_subset_compl hVo h.1.1 hx

lemma sw_eq {y : Eu n} (hn : 2 ≤ n) (hR : 0 < R) (hx : x ∈ ball c (2 * R)) (hy : y ∈ Vᶜ)
    (hyB : y ∈ ball c (2 * R)) (hye : y ∉ exc V c R x) : sw V c R x y = green c (2 * R) x y := by
  have h1 : y ∈ base Vᶜ := by
    by_contra h; exact hye (Or.inl ⟨hy, h⟩)
  refine le_antisymm (sw_le hn hR hx y) ?_
  by_contra! h
  exact hye (Or.inr ⟨⟨h1, hyB⟩, h⟩)

/-- The difference is small near all other points of the complement of `V`. -/
lemma compl_subset (hn : 2 ≤ n) (hR : 0 < R) (hx : x ∈ V) (hV : V ⊆ ball c R) {y : Eu n}
    (hy : y ∈ Vᶜ) (hye : y ∉ exc V c R x) : y ∈ smallSet (dif V c R x) := by
  have hk := kap_pos hn
  have hxB : x ∈ ball c (2 * R) := ball_subset_ball (by linarith) (hV hx)
  intro t ht
  by_cases hyB : y ∈ ball c (2 * R)
  · have hyx : y ≠ x := fun h => hy (h ▸ hx)
    have h1 := sw_eq hn hR hxB hy hyB hye
    have hg : 0 < gr c (2 * R) x y := gr_pos hn (by positivity) hxB hyB hyx
    rw [green_of_ne hyx] at h1
    set δ : ℝ := min (gr c (2 * R) x y) (t * kap n / 2) with hδ
    have hδ0 : 0 < δ := lt_min hg (by positivity)
    have h2 : ENNReal.ofReal (gr c (2 * R) x y - δ) < sw V c R x y := by
      rw [h1]; exact (ENNReal.ofReal_lt_ofReal_iff hg).2 (by linarith)
    have h3 := eventually_le_swept h2
    have h4 : ∀ᶠ z in 𝓝 y, gr c (2 * R) x z < gr c (2 * R) x y + δ :=
      (continuousAt_gr (refl_pos (by positivity) hxB (ball_subset_closedBall hyB)) hyx).eventually
        (gt_mem_nhds (by linarith))
    obtain ⟨O, hO, hOo, hyO⟩ := _root_.eventually_nhds_iff.1 ((h3.and h4).and (eventually_ne_nhds hyx))
    refine ⟨O, hOo, hyO, Eventually.of_forall fun z hz => ?_⟩
    obtain ⟨⟨h5, h6⟩, h7⟩ := hO z hz
    rw [dif]
    refine indicator_apply_le' (fun _ => ?_) fun _ => ht.le
    rw [div_le_iff₀ hk, green_of_ne h7]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (tsub_le_tsub_left h5 _).trans ?_
    rw [← ENNReal.ofReal_sub _ (sub_nonneg.2 (min_le_left _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [min_le_right (gr c (2 * R) x y) (t * kap n / 2)]
  · refine ⟨(closedBall c R)ᶜ, isClosed_closedBall.isOpen_compl,
      fun h => hyB (closedBall_subset_ball (by linarith) h), Eventually.of_forall fun z hz => ?_⟩
    rw [dif, indicator_of_notMem fun h => hz (ball_subset_closedBall h)]
    exact ht.le

section brownian

variable {S : Type*} [MeasurableSpace S] {W : ℝ≥0 → S → Eu n} {P : Measure S}

lemma keldysh_eq [IsProbabilityMeasure P] (h : ∀ᵐ ω ∂P, hittingTime W Vᶜ ω =
      hittingTime W (baseIn V c R) ω ∧
      hittingTime W Vᶜ ω < hittingTime W (ball c (2 * R))ᶜ ω) :
    keldysh W P V = P.map (hittingPoint W (baseIn V c R)) := by
  have h1 : ∀ᵐ ω ∂P, ω ∈ {ω | hittingTime W Vᶜ ω < ∞} := h.mono fun ω hω => hω.2.trans_le le_top
  rw [keldysh, Measure.restrict_eq_self_of_ae_mem h1]
  exact Measure.map_congr (h.mono fun ω hω => by rw [hittingPoint, hittingPoint, hω.1])

/-- The Keldysh measure of a bounded set is carried by a Borel subset of the complement. -/
lemma exists_carrier.{u} (hP : HuntHittingPoint.{u} n) (hB : BaseTheorem n) (hVo : FinelyOpen V)
    {S : Type u} [MeasurableSpace S] {W : ℝ≥0 → S → Eu n} {P : Measure S} [IsProbabilityMeasure P]
    (hW : IsBrownianFrom x W P) (h : ∀ᵐ ω ∂P, hittingTime W Vᶜ ω =
      hittingTime W (baseIn V c R) ω ∧
      hittingTime W Vᶜ ω < hittingTime W (ball c (2 * R))ᶜ ω) :
    ∃ D ⊆ Vᶜ, MeasurableSet D ∧ ∀ᵐ y ∂keldysh W P V, y ∈ D := by
  have h1 := base_subset_compl hVo
  have hAm : MeasurableSet (baseIn V c R) := (hB Vᶜ).1.inter measurableSet_ball
  have hD : MeasurableSet (baseIn V c R ∪ base (baseIn V c R)) := hAm.union (hB _).1
  refine ⟨baseIn V c R ∪ base (baseIn V c R), union_subset (inter_subset_left.trans h1)
    ((base_mono (inter_subset_left.trans h1)).trans h1), hD, ?_⟩
  rw [keldysh_eq h]
  refine (ae_map_iff (aemeasurable_hittingPoint hW.measurable hW.continuous hAm) hD).2 ?_
  filter_upwards [hP _ hAm x S P W hW, h] with ω h2 h3
  exact h2 (h3.1 ▸ h3.2.trans_le le_top)

/-- The difference is a source function for the Keldysh measure. -/
theorem isSource_dif.{u} (hn : 2 ≤ n) (hFC : FundamentalConvergence n) (hB : BaseTheorem n)
    (hH : HuntSweeping.{u} n) (hR : 0 < R) (hVo : FinelyOpen V) (hV : V ⊆ ball c R) (hx : x ∈ V)
    {S : Type u} [MeasurableSpace S] {W : ℝ≥0 → S → Eu n} {P : Measure S} [IsProbabilityMeasure P]
    (hW : IsBrownianFrom x W P) :
    IsProbabilityMeasure (keldysh W P V) ∧ IsSource c R (dif V c R x) (keldysh W P V) x := by
  have hxB : x ∈ ball c (2 * R) := ball_subset_ball (by linarith) (hV hx)
  have hAm : MeasurableSet (baseIn V c R) := (hB Vᶜ).1.inter measurableSet_ball
  have h1 : ∀ᵐ ω ∂P, hittingTime W Vᶜ ω = hittingTime W (baseIn V c R) ω ∧
      hittingTime W Vᶜ ω < hittingTime W (ball c (2 * R))ᶜ ω := hW.ae_eq hn hH hB hR hVo hV hx
  have hpm := aemeasurable_hittingPoint (P := P) hW.measurable hW.continuous hAm
  have hK := keldysh_eq h1
  have hprob : IsProbabilityMeasure (keldysh W P V) := by
    rw [hK]; exact ⟨by rw [Measure.map_apply_of_aemeasurable hpm MeasurableSet.univ]; simp⟩
  refine ⟨hprob, isSource_of_potential hn hR (hV hx) ?_ (fun y hy => ?_)
    (fun y _ => sw_le hn hR hxB y) ?_⟩
  · rw [hK, Measure.map_apply_of_aemeasurable hpm measurableSet_closedBall.compl]
    refine ae_iff.1 (?_ : ∀ᵐ ω ∂P, hittingPoint W (baseIn V c R) ω ∈ closedBall c R)
    filter_upwards [h1] with ω h2
    have h3 := hittingPoint_mem_closedBall (hW.continuous ω) (by rw [hW.start]; exact hV hx) hV
      (h2.2.trans_le le_top)
    rwa [hittingPoint, h2.1] at h3
  · have h2 := hH _ _ isOpen_ball (isGreenFunction_green hn (by positivity : 0 < 2 * R))
      (baseIn V c R) inter_subset_right hAm x hxB S P W hW y hy
    rw [Measure.restrict_eq_self_of_ae_mem (h1.mono fun ω hω => ?_)] at h2
    · have h3 : Measurable fun w => green c (2 * R) w y :=
        (measurable_green c (2 * R)).comp measurable_prodMk_right
      rw [hK, lintegral_map' h3.aemeasurable hpm]
      exact h2
    · change hittingTime W (baseIn V c R) ω < _
      rw [← hω.1]; exact hω.2
  · have h2 := (isPolar_exc (V := V) (c := c) (R := R) (x := x) hFC hB).measure_zero
    filter_upwards [compl_mem_ae_iff.2 h2] with y h3 h4 h5
    exact sw_eq hn hR hxB (fun h => h5 (hV h)) h4 h3

end brownian

end FinelyOpenFinitePaths
