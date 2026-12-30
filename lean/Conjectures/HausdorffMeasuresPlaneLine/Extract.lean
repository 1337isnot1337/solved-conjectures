import Conjectures.HausdorffMeasuresPlaneLine.Hits
import Conjectures.HausdorffMeasuresPlaneLine.Build

/-!
# Good realizations of the construction

`Agrees g G` is the property of an arbitrary function `g` and a Borel function `G` that the
construction needs: in every set of realizations of positive probability there is one for which the
two functions agree at almost all limit points. Under this assumption we find realizations and sets
of branches with all almost sure properties.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- The function `g` agrees with `G` at the limit points of the construction: every measurable set
`𝒢` of realizations of positive probability, for which the selected limit points form a set of
finite length, contains a realization with `g = G` at almost all selected limit points. -/
def Agrees (g G : ℂ → ℝ) : Prop :=
  ∀ {ι : Type} (T : ι → Test) (S : Sys T),
    (∀ᵐ p ∂Sys.PP, UpperDensityLE (S.mu p.1) id unitSq 1 1 (S.pt p.1 p.2)) →
    ∀ Γ : Set ((List ℕ → U) × (ℕ → I)), MeasurableSet Γ →
    ∀ 𝒢 : Set (List ℕ → U), MeasurableSet 𝒢 → PO 𝒢 ≠ 0 →
    (∀ ω ∈ 𝒢, μH[1] (S.pt ω '' {z | (ω, z) ∈ Γ}) ≠ ∞) →
    ∃ ω ∈ 𝒢, ∀ᵐ z ∂PZ, (ω, z) ∈ Γ → g (S.pt ω z) = G (S.pt ω z)

/-- A function always agrees with itself. -/
theorem agrees_self (G : ℂ → ℝ) : Agrees G G := by
  intro ι T S _ Γ _ 𝒢 _ h _
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero h
  exact ⟨ω, hω, ae_of_all _ fun _ _ => rfl⟩

/-- The identity as a test. -/
noncomputable def idTest : Test where
  f := id
  Y := unitSq
  α := 1
  C := 100
  R := 2
  meas_f := measurable_id
  meas_Y := measurableSet_unitSq
  sub := Subset.rfl
  α_pos := one_pos
  C_pos := by norm_num
  bound x hx := by
    rw [mem_unitSq] at hx
    refine (Complex.norm_le_abs_re_add_abs_im x).trans ?_
    rw [abs_of_nonneg hx.1.1, abs_of_nonneg hx.2.1]
    linarith [hx.1.2, hx.2.2]
  growth y r hr := by
    have h1 : ar (Metric.closedBall y (5 * r)) = Real.pi * (5 * r) ^ 2 := by
      rw [ar, Measure.real, Complex.volume_closedBall]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi]
      rw [ENNReal.toReal_ofReal (by positivity), mul_comm]
    refine (ar_mono inter_subset_left measure_closedBall_lt_top.ne).trans ?_
    rw [h1, Real.rpow_one]
    nlinarith [Real.pi_lt_four, sq_nonneg r]

namespace Sys

variable {ι : Type*} {T : ι → Test} (S : Sys T)

theorem ae_mem_unitSq : ∀ᵐ p ∂PP, S.pt p.1 p.2 ∈ unitSq := by
  filter_upwards [S.ae_mem_cell] with p hp
  exact cell_subset_unitSq (S.sta_V p.1 p.2 0).1 (hp 0)

theorem ae_density_id {t : ι} (ht : T t = idTest) :
    ∀ᵐ p ∂PP, UpperDensityLE (S.mu p.1) id unitSq 1 1 (S.pt p.1 p.2) := by
  have h := S.ae_upperDensity t
  rw [ht] at h
  filter_upwards [h, S.ae_mem_unitSq] with p hp hY
  refine hp hY 1 zero_le_one (Eventually.of_forall fun i V hV d hd hVd => ?_)
  refine (measure_mono inter_subset_left).trans
    ((S.be_le_diam (S.sta_V p.1 p.2 i) hV.measurableSet hd hVd).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  change d ≤ (1 + (1 / 2) ^ i) * d ^ (1 : ℝ)
  rw [Real.rpow_one]
  have : (0 : ℝ) < (1 / 2) ^ i := by positivity
  nlinarith

/-- There is a realization with a measurable set of branches of full measure among the branches
that use infinitely many blocks, with prescribed almost sure properties and with `g = G`. -/
theorem exists_good {ι : Type} {T : ι → Test} (S : Sys T)
    (hid : ∀ᵐ p ∂PP, UpperDensityLE (S.mu p.1) id unitSq 1 1 (S.pt p.1 p.2))
    {g G : ℂ → ℝ} (hgG : Agrees g G) {J : Set ℕ} {X₁ : Set ℂ} (hX₁ : MeasurableSet X₁)
    {Q : (List ℕ → U) × (ℕ → I) → Prop} (hQ : ∀ᵐ p ∂PP, Q p)
    (hpos : PP {p | S.Hit J p.1 p.2 ∧ S.pt p.1 p.2 ∈ X₁} ≠ 0)
    (hfin : ∀ ω, ∀ Zs : Set (ℕ → I), (∀ z ∈ Zs, Q (ω, z) ∧ S.Hit J ω z) →
      μH[1] (S.pt ω '' Zs) ≠ ∞) :
    ∃ ω, ∃ Zs : Set (ℕ → I), MeasurableSet Zs ∧
      (∀ z ∈ Zs, Q (ω, z) ∧ S.Hit J ω z ∧ g (S.pt ω z) = G (S.pt ω z)) ∧
      PZ Zs = PZ {z | S.Hit J ω z} ∧ PZ (Zs ∩ {z | S.pt ω z ∈ X₁}) ≠ 0 := by
  obtain ⟨Q', hQ'sub, hQ'm, hQ'0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  set Γ : Set ((List ℕ → U) × (ℕ → I)) := Q'ᶜ ∩ {p | S.Hit J p.1 p.2}
  have hΓ : MeasurableSet Γ := hQ'm.compl.inter (S.measurableSet_hit J)
  have hΓQ : ∀ p ∈ Γ, Q p ∧ S.Hit J p.1 p.2 := fun p hp =>
    ⟨by by_contra hc; exact hp.1 (hQ'sub hc), hp.2⟩
  have hsec : ∀ᵐ ω ∂PO, ∀ᵐ z ∂PZ, (ω, z) ∉ Q' :=
    Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 hQ'0)
  have hPm : MeasurableSet {p : (List ℕ → U) × (ℕ → I) | S.Hit J p.1 p.2 ∧ S.pt p.1 p.2 ∈ X₁} :=
    (S.measurableSet_hit J).inter (S.measurable_pt hX₁)
  let 𝒢₀ : Set (List ℕ → U) := {ω | PZ {z | S.Hit J ω z ∧ S.pt ω z ∈ X₁} ≠ 0}
  have h𝒢₀ : MeasurableSet 𝒢₀ :=
    (measurable_measure_prodMk_left (ν := PZ) hPm) (measurableSet_singleton 0).compl
  obtain ⟨B, hBsub, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 hsec)
  have h𝒢pos : PO (𝒢₀ \ B) ≠ 0 := by
    rw [measure_sdiff_null hB0]
    intro h0
    refine hpos ?_
    rw [Measure.prod_apply hPm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hPm)]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    simpa [𝒢₀] using hω
  obtain ⟨ω, hω, hae⟩ := hgG T S hid Γ hΓ (𝒢₀ \ B) (h𝒢₀.diff hBm) h𝒢pos
    fun ω _ => hfin ω _ fun z hz => hΓQ _ hz
  have hωB : ∀ᵐ z ∂PZ, (ω, z) ∉ Q' := by
    by_contra hc; exact hω.2 (hBsub hc)
  obtain ⟨D, hDsub, hDm, hD0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hZm : MeasurableSet {z | (ω, z) ∈ Γ} := measurable_prodMk_left hΓ
  have hZe : ({z | (ω, z) ∈ Γ} \ D : Set (ℕ → I)) =ᵐ[PZ] {z | S.Hit J ω z} := by
    filter_upwards [hωB, measure_eq_zero_iff_ae_notMem.1 hD0] with z h1 h2
    refine propext ⟨fun h => h.1.2, fun h => ⟨⟨h1, h⟩, h2⟩⟩
  refine ⟨ω, {z | (ω, z) ∈ Γ} \ D, hZm.diff hDm, fun z hz => ?_, measure_congr hZe, ?_⟩
  · refine ⟨(hΓQ _ hz.1).1, (hΓQ _ hz.1).2, ?_⟩
    by_contra hc
    exact hz.2 (hDsub fun h => hc (h hz.1))
  · rw [measure_congr (hZe.inter (ae_eq_refl _))]
    exact hω.1

/-- The mass of a set of branches is at most the measure of the image of its limit points. -/
theorem measure_branches_le (ω : List ℕ → U) (Zs : Set (ℕ → I)) :
    PZ Zs ≤ S.mu ω (S.pt ω '' Zs) :=
  (measure_mono (subset_preimage_image _ _)).trans
    (Measure.le_map_apply (S.measurable_pt_right ω).aemeasurable _)

end Sys

end HausdorffMeasuresPlaneLine
