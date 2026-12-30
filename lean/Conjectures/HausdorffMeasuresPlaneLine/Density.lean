import Conjectures.HausdorffMeasuresPlaneLine.Deviation
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Densities of the measure on the limit set

At almost every limit point the upper density of the image of the measure under a test map is
controlled by the piece that contains the point.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- By Vitali's covering lemma the points near which `χ` has large density form a set of small
area. -/
theorem exists_heavy (τ : Test) (χ : Measure ℂ) (hχ : χ univ ≤ 1) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) : ∃ A, MeasurableSet A ∧ ar (unitSq ∩ A) ≤ τ.C * R ^ τ.α / ε ∧
      ∀ x ∈ τ.Y, ∀ y r, 0 < r → r ≤ R → τ.f x ∈ Metric.closedBall y r →
        ENNReal.ofReal (ε * r ^ τ.α) < χ (τ.f ⁻¹' Metric.closedBall y r ∩ τ.Y) → x ∈ A := by
  let t : Set (ℂ × ℝ) := {q | (0 < q.2 ∧ q.2 ≤ R) ∧
    ENNReal.ofReal (ε * q.2 ^ τ.α) < χ (τ.f ⁻¹' Metric.closedBall q.1 q.2 ∩ τ.Y)}
  obtain ⟨u, hut, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    t Prod.fst Prod.snd R (fun a ha => ha.1.2) 5 (by norm_num)
  have hcount : u.Countable := by
    refine hdisj.countable_of_nonempty_interior fun a ha => ?_
    exact ⟨a.1, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (hut ha).1.1)⟩
  have hmb : ∀ (a : ℂ) (r : ℝ), MeasurableSet (τ.f ⁻¹' Metric.closedBall a r ∩ τ.Y) := fun a r =>
    (τ.meas_f Metric.isClosed_closedBall.measurableSet).inter τ.meas_Y
  have hYf : ∀ s : Set ℂ, volume (s ∩ τ.Y) ≠ ∞ := fun s =>
    ne_top_of_le_ne_top volume_unitSq_ne_top (measure_mono (inter_subset_right.trans τ.sub))
  have hCR : 0 ≤ τ.C * R ^ τ.α / ε :=
    div_nonneg (mul_nonneg τ.C_pos.le (Real.rpow_nonneg hR.le _)) hε.le
  refine ⟨⋃ a ∈ u, τ.f ⁻¹' Metric.closedBall a.1 (5 * a.2) ∩ τ.Y,
    MeasurableSet.biUnion hcount fun a _ => hmb _ _, ?_, ?_⟩
  · refine ENNReal.toReal_le_of_le_ofReal hCR ?_
    calc volume (unitSq ∩ ⋃ a ∈ u, τ.f ⁻¹' Metric.closedBall a.1 (5 * a.2) ∩ τ.Y)
        ≤ ∑' a : u, volume (τ.f ⁻¹' Metric.closedBall a.1.1 (5 * a.1.2) ∩ τ.Y) :=
          (measure_mono inter_subset_right).trans (measure_biUnion_le _ hcount _)
      _ ≤ ∑' a : u, ENNReal.ofReal (τ.C * R ^ τ.α / ε) *
            χ (τ.f ⁻¹' Metric.closedBall a.1.1 a.1.2 ∩ τ.Y) := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          obtain ⟨⟨h1, h2⟩, h3⟩ := hut a.2
          rw [← ofReal_ar (hYf _)]
          refine le_trans ?_ (mul_le_mul_right h3.le _)
          rw [← ENNReal.ofReal_mul hCR]
          refine ENNReal.ofReal_le_ofReal ((τ.growth _ _ h1).trans ?_)
          have h4 : a.1.2 ^ τ.α ≤ R ^ τ.α := Real.rpow_le_rpow h1.le h2 τ.α_pos.le
          have h5 : 0 < a.1.2 ^ τ.α := Real.rpow_pos_of_pos h1 _
          have h6 : τ.C * R ^ τ.α / ε * (ε * a.1.2 ^ τ.α) = τ.C * (a.1.2 ^ τ.α * R ^ τ.α) := by
            field_simp
          rw [h6, sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h5.le) τ.C_pos.le
      _ = ENNReal.ofReal (τ.C * R ^ τ.α / ε) *
            χ (⋃ a ∈ u, τ.f ⁻¹' Metric.closedBall a.1 a.2 ∩ τ.Y) := by
          rw [ENNReal.tsum_mul_left, measure_biUnion hcount (fun a ha b hb hab =>
            ((hdisj ha hb hab).preimage τ.f).mono inter_subset_left inter_subset_left)
            fun a _ => hmb _ _]
      _ ≤ ENNReal.ofReal (τ.C * R ^ τ.α / ε) * 1 :=
          mul_le_mul_right ((measure_mono (subset_univ _)).trans hχ) _
      _ = _ := mul_one _
  · intro x hx y r hr hrR hxr hχr
    obtain ⟨b, hb, hsub⟩ := hcov (y, r) ⟨⟨hr, hrR⟩, hχr⟩
    exact mem_iUnion₂.2 ⟨b, hb, hsub hxr, hx⟩

/-- The upper density at `x` of the image under `f` of the restriction of `ν` to `Y` is at most
`φ` with respect to the gauge `d ^ α`. -/
def UpperDensityLE (ν : Measure ℂ) (f : ℂ → ℂ) (Y : Set ℂ) (α φ : ℝ) (x : ℂ) : Prop :=
  ∀ c > φ, ∃ r > 0, ∀ d, 0 < d → d ≤ r → ∀ V : Set ℂ, f x ∈ V → (∀ y ∈ V, ∀ y' ∈ V, dist y y' ≤ d) →
    ν (f ⁻¹' V ∩ Y) ≤ ENNReal.ofReal (c * d ^ α)

namespace Sys

variable {ι : Type*} {T : ι → Test} (S : Sys T)

open Classical in
/-- The exceptional set of `exists_heavy` for the parameters of level `i`. -/
noncomputable def heavy (t : ι) (i : ℕ) (χ : Measure ℂ) : Set ℂ :=
  if h : χ univ ≤ 1 then (exists_heavy (T t) χ h (mul_pos two_pos (S.θ_pos i))
    (by positivity : (0 : ℝ) < (1 / 2) ^ i)).choose else ∅

theorem heavy_spec (t : ι) (i : ℕ) (χ : Measure ℂ) :
    MeasurableSet (S.heavy t i χ) ∧
      ar (unitSq ∩ S.heavy t i χ) ≤ (T t).C * (2 * S.θ i) ^ (T t).α / (1 / 2) ^ i := by
  by_cases h : χ univ ≤ 1
  · have := (exists_heavy (T t) χ h (mul_pos two_pos (S.θ_pos i))
      (by positivity : (0 : ℝ) < (1 / 2) ^ i)).choose_spec
    simp only [heavy, h, dite_true]
    exact ⟨this.1, this.2.1⟩
  · simp only [heavy, h, dite_false, inter_empty]
    refine ⟨MeasurableSet.empty, ?_⟩
    rw [show ar ∅ = 0 by simp [ar]]
    exact div_nonneg (mul_nonneg (T t).C_pos.le
      (Real.rpow_nonneg (mul_pos two_pos (S.θ_pos i)).le _)) (by positivity)

/-- The approximation of level `i + 1` without the node `σ₀`. -/
noncomputable def chi (i : ℕ) (σ₀ : List ℕ) (ns : S.Nd i → St) : Measure ℂ :=
  ∑ k ∈ Finset.univ.filter (fun k : S.Nd i => k.1 ≠ σ₀), S.be (i + 1) (ns k)

theorem mui_eq (i : ℕ) (ω : List ℕ → U) (z : ℕ → I) :
    S.mui (i + 1) ω = S.chi i (S.pre z (i + 1)) (fun k => S.node ω k.1) +
      S.be (i + 1) (S.sta ω z (i + 1)) := by
  classical
  rw [mui, chi, ← Finset.sum_coe_sort (S.lev (i + 1)),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : S.Nd i => k.1 ≠ S.pre z (i + 1))]
  congr 1
  rw [Finset.sum_eq_single_of_mem (⟨S.pre z (i + 1), S.pre_mem_lev z _⟩ : S.Nd i) (by simp)]
  · rfl
  · intro b hb hb'
    simp only [ne_eq, not_not, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact absurd (Subtype.ext hb) hb'

theorem chi_univ_le (i : ℕ) (σ₀ : List ℕ) (ns : S.Nd i → St) : S.chi i σ₀ ns univ ≤ 1 := by
  rw [chi, Measure.finsetSum_apply]
  calc _ ≤ ∑ k : S.Nd i, S.be (i + 1) (ns k) univ :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ _k : S.Nd i, ENNReal.ofReal (S.w (i + 1)) :=
        Finset.sum_le_sum fun k _ => S.be_univ_le _ _
    _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), S.card_lev,
          ENNReal.ofReal_one]

/-- Almost surely the limit point is not in the exceptional sets. -/
theorem ae_notMem_heavy (t : ι) : ∀ᵐ p ∂PP, ∀ᶠ i in atTop, S.pt p.1 p.2 ∉
    S.heavy t i (S.chi i (S.pre p.2 (i + 1)) fun k => S.node p.1 k.1) := by
  classical
  suffices h : ∀ i, PP {p | S.pt p.1 p.2 ∈
      S.heavy t i (S.chi i (S.pre p.2 (i + 1)) fun k => S.node p.1 k.1)} ≤
      2 * ENNReal.ofReal ((1 / 2) ^ i) by
    filter_upwards [ae_eventually_of_le 2 (by norm_num) h] with p hp
    filter_upwards [hp] with i hi using hi
  intro i
  let A : List ℕ × (S.Nd i → St) → Set ℂ := fun b => S.heavy t i (S.chi i b.1 b.2)
  have hA : ∀ b, MeasurableSet (A b) := fun b => (S.heavy_spec t i _).1
  have hm : MeasurableSet {p : (List ℕ → U) × (ℕ → I) | S.pt p.1 p.2 ∈
      S.heavy t i (S.chi i (S.pre p.2 (i + 1)) fun k => S.node p.1 k.1)} := by
    have h1 : Measurable fun p : (List ℕ → U) × (ℕ → I) =>
        ((S.pre p.2 (i + 1), fun k : S.Nd i => S.node p.1 k.1) : List ℕ × (S.Nd i → St)) := by
      refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun k => ?_)
      · exact (S.measurable_pre (i + 1)).comp measurable_snd
      · exact (S.measurable_node k.1).comp measurable_fst
    have h2 : Measurable fun p : (List ℕ × (S.Nd i → St)) × ℂ =>
        (A p.1).indicator (1 : ℂ → ℝ≥0∞) p.2 :=
      measurable_from_prod_countable_right fun b => measurable_one.indicator (hA b)
    have h3 := (h2.comp (h1.prodMk S.measurable_pt)) (measurableSet_singleton 1)
    convert h3 using 1
    ext p
    by_cases h : S.pt p.1 p.2 ∈ S.heavy t i (S.chi i (S.pre p.2 (i + 1))
      fun k => S.node p.1 k.1) <;> simp [h, A]
  refine prob_prod_le hm fun z => ?_
  let Q : (List ℕ → U) → S.Nd i → St := fun ω k =>
    if k.1 = S.pre z (i + 1) then Core.st0 else S.node ω k.1
  have hQeq : ∀ ω, S.chi i (S.pre z (i + 1)) (fun k => S.node ω k.1) =
      S.chi i (S.pre z (i + 1)) (Q ω) := fun ω => by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := (Finset.mem_filter.1 hk).2
    simp only [Q, hk', ite_false]
  have hQ : Measurable Q := measurable_pi_iff.2 fun k => by
    by_cases h : k.1 = S.pre z (i + 1)
    · simp only [Q, h, ite_true]; exact measurable_const
    · simp only [Q, h, ite_false]; exact S.measurable_node _
  have h1 := S.prob_split i z hQ (fun ω ω' h => by
      ext1 k
      by_cases hk : k.1 = S.pre z (i + 1)
      · simp only [Q, hk, ite_true]
      · simp only [Q, hk, ite_false]
        refine S.node_congr _ fun ρ _ hρ => h ρ fun j hj => hk ?_
        have h2 := hρ.length_le
        rw [S.length_of_mem_lev k.2, ← hj, length_pre] at h2
        have hj0 : j = 0 := by omega
        subst hj0
        refine (hρ.eq_of_length ?_).symm.trans hj.symm
        rw [S.length_of_mem_lev k.2, ← hj, length_pre])
    (A := fun ns => A (S.pre z (i + 1), ns)) fun ns => hA _
  simp only [mem_ofPred_eq, hQeq]
  refine h1.trans ?_
  calc _ ≤ ∫⁻ _, 2 * ENNReal.ofReal ((1 / 2) ^ i) ∂PO := by
        refine lintegral_mono fun ω => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        have hV := S.sta_V ω z i
        have hP : 0 < ar (S.P i (S.sta ω z i)) := hV.2.2
        have hPm : Real.pi / 4 * (S.F i).m ^ 2 ≤ ar (S.P i (S.sta ω z i)) :=
          (S.valid i).le_area hV.1 hV.2.1 hP
        obtain ⟨h3, h4⟩ := S.heavy_spec t i (S.chi i (S.pre z (i + 1)) (Q ω))
        refine (S.Psi_le h3).trans ?_
        rw [div_le_iff₀ hP]
        refine h4.trans ?_
        rw [div_le_iff₀ (by positivity)]
        refine (S.θ_small t i).trans ?_
        have h5 : (1 / 4 : ℝ) ^ i = (1 / 2) ^ i * (1 / 2) ^ i := by rw [← mul_pow]; norm_num
        rw [h5]
        have h6 : (0 : ℝ) < (1 / 2) ^ i := by positivity
        have := mul_le_mul_of_nonneg_left hPm (mul_pos h6 h6).le
        linarith
    _ = _ := by simp

/-- The mass that the measure on the limit set gives to a set is bounded by the approximation of
level `i + 1` of a slightly larger set. -/
def Controlled (t : ι) (ω : List ℕ → U) (i : ℕ) : Prop :=
  ∀ V : Set ℂ, S.mu ω ((T t).f ⁻¹' V ∩ (T t).Y) ≤
    ENNReal.ofReal (1 - (1 / 4) ^ (i + 1))⁻¹ *
      (S.mui i ω ((T t).f ⁻¹' Metric.cthickening ((1 / 2) ^ i * S.θ i) V ∩ (T t).Y) +
        ENNReal.ofReal (S.γ i)) + 2 * ENNReal.ofReal (S.γ i)

theorem ae_controlled (t : ι) : ∀ᵐ ω ∂PO, ∀ᶠ i in atTop, S.Controlled t ω i := by
  choose B hBm hBa hB using S.approx t
  filter_upwards [S.ae_small_error hBm hBa, S.ae_mass_le, Measure.ae_ae_of_ae_prod S.ae_mem_cell]
    with ω h1 h2 h3
  filter_upwards [h1, h2] with i a b V
  obtain ⟨J, hJ, hV1, hV2⟩ := hB i V
  have hun : S.mu ω (S.un i J) ≤ PZ {z | (S.sta ω z (i + 1)).1 ∈ J} := by
    rw [S.mu_apply ω (S.measurableSet_un i J)]
    refine measure_mono_ae ?_
    filter_upwards [h3] with z hz hzJ
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hzJ
    have : c = (S.sta ω z (i + 1)).1 := by
      by_contra hne
      exact Set.disjoint_left.1 (cell_disjoint hne) hzc (hz (i + 1))
    exact this ▸ hc
  have hun2 : S.mui i ω (S.un i J) ≤
      S.mui i ω ((T t).f ⁻¹' Metric.cthickening ((1 / 2) ^ i * S.θ i) V ∩ (T t).Y) +
        ENNReal.ofReal (S.γ i) := by
    refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ (B i)).trans
      (add_le_add le_rfl a.2.le))
    rcases hV2 x hx with h | ⟨h, v, hv, hd⟩
    · exact Or.inr h
    · exact Or.inl ⟨Metric.mem_cthickening_of_dist_le _ v _ _ hv hd, h⟩
  calc _ ≤ S.mu ω (S.un i J) + S.mu ω (B i) := (measure_mono hV1).trans (measure_union_le _ _)
    _ ≤ (ENNReal.ofReal (1 - (1 / 4) ^ (i + 1))⁻¹ * S.mui i ω (S.un i J) + ENNReal.ofReal (S.γ i)) +
          ENNReal.ofReal (S.γ i) := add_le_add (hun.trans (b J hJ)) a.1.le
    _ = ENNReal.ofReal (1 - (1 / 4) ^ (i + 1))⁻¹ * S.mui i ω (S.un i J) +
          2 * ENNReal.ofReal (S.γ i) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_right hun2 _) le_rfl

theorem tendsto_half : Tendsto (fun i : ℕ => (1 / 2 : ℝ) ^ i) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem ofReal_aux {E a g : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ a) (hg : 0 ≤ g) :
    ENNReal.ofReal E * (ENNReal.ofReal a + ENNReal.ofReal g) + 2 * ENNReal.ofReal g =
      ENNReal.ofReal (E * (a + g) + 2 * g) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hE,
    ENNReal.ofReal_add ha hg, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- At almost every limit point the upper density is controlled by the pieces of the branch. -/
theorem ae_upperDensity (t : ι) : ∀ᵐ p ∂PP, S.pt p.1 p.2 ∈ (T t).Y → ∀ φ : ℝ, 0 ≤ φ →
    (∀ᶠ i in atTop, ∀ V : Set ℂ, IsClosed V → ∀ d, 0 < d →
      (∀ y ∈ V, ∀ y' ∈ V, dist y y' ≤ d) →
      S.be i (S.sta p.1 p.2 i) ((T t).f ⁻¹' V ∩ (T t).Y) ≤
        ENNReal.ofReal ((φ + (1 / 2) ^ i) * d ^ (T t).α)) →
    UpperDensityLE (S.mu p.1) (T t).f (T t).Y (T t).α φ (S.pt p.1 p.2) := by
  have hc := S.ae_controlled t
  have hc' : ∀ᵐ p ∂PP, ∀ᶠ i in atTop, S.Controlled t p.1 i :=
    (Measure.quasiMeasurePreserving_fst (μ := PO) (ν := PZ)).ae hc
  filter_upwards [hc', S.ae_notMem_heavy t] with p h1 h2 hxY φ hφ h3 c hcφ
  set x := S.pt p.1 p.2
  set τ := T t
  have hα := τ.α_pos
  -- the constant obtained at stage `i`
  let K : ℕ → ℝ := fun i => (1 + 2 * (1 / 2) ^ (i + 1)) ^ τ.α
  let κ : ℕ → ℝ := fun i => (1 - (1 / 4) ^ (i + 1 + 1))⁻¹ *
    ((1 / 2) ^ i * K i + (φ + (1 / 2) ^ (i + 1)) * K i + (1 / 2) ^ (i + 1)) +
      2 * (1 / 2) ^ (i + 1)
  have hκ : Tendsto κ atTop (𝓝 φ) := by
    have e0 := tendsto_half
    have e1 := e0.comp (tendsto_add_atTop_nat 1)
    have e2 : Tendsto (fun i : ℕ => (1 / 4 : ℝ) ^ (i + 1 + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 2)
    have e3 : Tendsto K atTop (𝓝 1) := by
      have := ((e1.const_mul 2).const_add 1).rpow_const (p := τ.α) (Or.inl (by norm_num))
      simp only [mul_zero, add_zero, Real.one_rpow] at this
      exact this
    have e4 : Tendsto (fun i : ℕ => (1 - (1 / 4 : ℝ) ^ (i + 1 + 1))⁻¹) atTop (𝓝 1) := by
      simpa using (e2.const_sub 1).inv₀ (by norm_num)
    have := (e4.mul (((e0.mul e3).add ((e1.const_add φ).mul e3)).add e1)).add (e1.const_mul 2)
    simpa [κ] using this
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (((tendsto_add_atTop_nat 1).eventually h1).and
    (h2.and (((tendsto_add_atTop_nat 1).eventually h3).and (hκ.eventually (gt_mem_nhds hcφ)))))
  refine ⟨S.θ i₀, S.θ_pos i₀, fun d hd hdr V hxV hVd => ?_⟩
  -- the stage that belongs to `d`
  obtain ⟨i, hi, hi1, hi2⟩ : ∃ i, i₀ ≤ i ∧ S.θ (i + 1) ≤ d ∧ d ≤ S.θ i := by
    have hlim : ∃ j, S.θ j ≤ d := by
      obtain ⟨j, hj⟩ := (tendsto_half.eventually (gt_mem_nhds hd)).exists
      exact ⟨j, (S.θ_le j).trans hj.le⟩
    classical
    have hj := Nat.find_spec hlim
    by_cases hle : Nat.find hlim ≤ i₀
    · exact ⟨i₀, le_rfl, (S.θ_anti (hle.trans (Nat.le_succ _))).trans hj, hdr⟩
    · obtain ⟨j, hj'⟩ : ∃ j, Nat.find hlim = j + 1 := ⟨Nat.find hlim - 1, by omega⟩
      refine ⟨j, by omega, hj' ▸ hj, ?_⟩
      exact (not_le.1 (Nat.find_min hlim (by omega : j < Nat.find hlim))).le
  obtain ⟨g1, g2, g3, g4⟩ := hi₀ i hi
  set e : ℝ := (1 / 2) ^ (i + 1)
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := by
    simp only [e, pow_succ]
    linarith [pow_le_one₀ (n := i) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  set h : ℝ := e * S.θ (i + 1)
  have hh0 : 0 ≤ h := (mul_pos he0 (S.θ_pos _)).le
  have hhd : h ≤ e * d := mul_le_mul_of_nonneg_left hi1 he0.le
  set V' := Metric.cthickening h V
  have hVd' : ∀ y ∈ V', ∀ y' ∈ V', dist y y' ≤ (1 + 2 * e) * d := by
    intro y hy y' hy'
    have hb : Bornology.IsBounded V := Metric.isBounded_iff.2 ⟨d, fun a ha b hb => hVd a ha b hb⟩
    have h1 := Metric.dist_le_diam_of_mem hb.cthickening hy hy'
    have h2 := Metric.diam_cthickening_le V hh0
    have h3 := Metric.diam_le_of_forall_dist_le hd.le hVd
    linarith
  have hKd : ((1 + 2 * e) * d) ^ τ.α = K i * d ^ τ.α :=
    Real.mul_rpow (by positivity) hd.le
  have hdα : 0 < d ^ τ.α := Real.rpow_pos_of_pos hd _
  have hK0 : 0 ≤ K i := Real.rpow_nonneg (by positivity) _
  have hγ : S.γ (i + 1) ≤ e * d ^ τ.α := (S.γ_le t (i + 1)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (S.θ_pos _).le hi1 hα.le) he0.le)
  have hball : V' ⊆ Metric.closedBall (τ.f x) ((1 + e) * d) := by
    intro y hy
    refine Metric.mem_closedBall.2 (le_of_forall_pos_le_add fun δ hδ => ?_)
    have hy' : y ∈ Metric.thickening (h + δ) V :=
      Metric.cthickening_subset_thickening' (by linarith) (by linarith) V hy
    obtain ⟨v, hv, hyv⟩ := Metric.mem_thickening_iff.1 hy'
    have := dist_triangle y v (τ.f x)
    have := hVd v hv _ hxV
    linarith
  have hchi : S.chi i (S.pre p.2 (i + 1)) (fun k => S.node p.1 k.1) (τ.f ⁻¹' V' ∩ τ.Y) ≤
      ENNReal.ofReal ((1 / 2) ^ i * K i * d ^ τ.α) := by
    have hr : 0 < (1 + e) * d := by positivity
    have hno : ¬ ENNReal.ofReal ((1 / 2) ^ i * ((1 + e) * d) ^ τ.α) <
        S.chi i (S.pre p.2 (i + 1)) (fun k => S.node p.1 k.1)
          (τ.f ⁻¹' Metric.closedBall (τ.f x) ((1 + e) * d) ∩ τ.Y) := by
      intro hlt
      refine g2 ?_
      have hχ := S.chi_univ_le i (S.pre p.2 (i + 1)) (fun k => S.node p.1 k.1)
      have hsp := (exists_heavy (T t) _ hχ (mul_pos two_pos (S.θ_pos i))
        (by positivity : (0 : ℝ) < (1 / 2) ^ i)).choose_spec.2.2
      simp only [heavy, hχ, dite_true]
      exact hsp x hxY _ _ hr (by nlinarith) (Metric.mem_closedBall_self hr.le) hlt
    refine (measure_mono (inter_subset_inter_left _ (preimage_mono hball))).trans
      ((not_lt.1 hno).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_assoc, ← hKd]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le ?_ hα.le) (by positivity)
    nlinarith
  have hbe : S.be (i + 1) (S.sta p.1 p.2 (i + 1)) (τ.f ⁻¹' V' ∩ τ.Y) ≤
      ENNReal.ofReal ((φ + e) * K i * d ^ τ.α) := by
    have := g3 V' Metric.isClosed_cthickening ((1 + 2 * e) * d) (by positivity) hVd'
    rwa [hKd, ← mul_assoc] at this
  have hE : 0 < (1 - (1 / 4 : ℝ) ^ (i + 1 + 1))⁻¹ := inv_pos.2 (by linarith [Core.eps_lt (i + 1)])
  have hγ0 := (S.γ_pos (i + 1)).le
  refine (g1 V).trans ?_
  have hmui : S.mui (i + 1) p.1 (τ.f ⁻¹' V' ∩ τ.Y) ≤
      ENNReal.ofReal ((1 / 2) ^ i * K i * d ^ τ.α + (φ + e) * K i * d ^ τ.α) := by
    rw [S.mui_eq i p.1 p.2, Measure.add_apply, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hchi hbe
  calc _ ≤ ENNReal.ofReal (1 - (1 / 4) ^ (i + 1 + 1))⁻¹ *
        (ENNReal.ofReal ((1 / 2) ^ i * K i * d ^ τ.α + (φ + e) * K i * d ^ τ.α) +
          ENNReal.ofReal (S.γ (i + 1))) + 2 * ENNReal.ofReal (S.γ (i + 1)) :=
        add_le_add (mul_le_mul_right (add_le_add hmui le_rfl) _) le_rfl
    _ = ENNReal.ofReal ((1 - (1 / 4) ^ (i + 1 + 1))⁻¹ *
        ((1 / 2) ^ i * K i * d ^ τ.α + (φ + e) * K i * d ^ τ.α + S.γ (i + 1)) +
          2 * S.γ (i + 1)) := by
        exact ofReal_aux hE.le (by positivity) hγ0
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ (1 - (1 / 4) ^ (i + 1 + 1))⁻¹ *
              ((1 / 2) ^ i * K i * d ^ τ.α + (φ + e) * K i * d ^ τ.α + e * d ^ τ.α) +
                2 * (e * d ^ τ.α) := by gcongr
          _ = κ i * d ^ τ.α := by simp only [κ, e]; ring
          _ ≤ c * d ^ τ.α := mul_le_mul_of_nonneg_right g4.le hdα.le

end Sys

end HausdorffMeasuresPlaneLine
