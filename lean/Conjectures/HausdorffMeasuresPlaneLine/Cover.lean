import Conjectures.HausdorffMeasuresPlaneLine.Density
import Conjectures.HausdorffMeasuresPlaneLine.Isodiametric
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Hausdorff measures of the limit set and of its images

Upper densities give lower bounds for Hausdorff measures, and the blocks give upper bounds.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- A measure with upper density at most `φ` is at most `φ` times the Hausdorff measure. -/
theorem le_hausdorff_of_density {ν : Measure ℂ} {f : ℂ → ℂ} {Y E : Set ℂ} {α φ : ℝ} (hα : 0 < α)
    (hφ : 0 < φ) (hEY : E ⊆ Y) (h : ∀ x ∈ E, UpperDensityLE ν f Y α φ x) :
    ν E ≤ ENNReal.ofReal φ * μH[α] (f '' E) := by
  have key : ∀ c > φ, ν E ≤ ENNReal.ofReal c * μH[α] (f '' E) := by
    intro c hc
    have hc0 : 0 < c := hφ.trans hc
    let En : ℕ → Set ℂ := fun n => {x | x ∈ E ∧ ∀ d, 0 < d → d ≤ 1 / (n + 1 : ℝ) → ∀ V : Set ℂ,
      f x ∈ V → (∀ y ∈ V, ∀ y' ∈ V, dist y y' ≤ d) → ν (f ⁻¹' V ∩ Y) ≤ ENNReal.ofReal (c * d ^ α)}
    have hmono : Monotone En := fun m n hmn x hx => ⟨hx.1, fun d hd hdn => hx.2 d hd (hdn.trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)))⟩
    have hU : E = ⋃ n, En n := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n x hx => hx.1)
      obtain ⟨r, hr, hr'⟩ := h x hx c hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact mem_iUnion.2 ⟨n, hx, fun d hd hdn => hr' d hd (hdn.trans hn.le)⟩
    have hEn : ∀ n, ν (En n) ≤ ENNReal.ofReal c * μH[α] (f '' E) := by
      intro n
      set δ : ℝ := 1 / (n + 1 : ℝ)
      have hδ : 0 < δ := by positivity
      rw [Measure.hausdorffMeasure_apply]
      refine le_trans ?_ (mul_le_mul_right (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
        ⨅ (t : ℕ → Set ℂ) (_ : f '' E ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
          ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ α)
        (ENNReal.ofReal (δ / 2)) (by simpa using hδ)) _)
      rw [ENNReal.mul_iInf_of_ne (by simpa using hc0) ENNReal.ofReal_ne_top]
      refine le_iInf fun t => ?_
      rw [ENNReal.mul_iInf_of_ne (by simpa using hc0) ENNReal.ofReal_ne_top]
      refine le_iInf fun ht => ?_
      rw [ENNReal.mul_iInf_of_ne (by simpa using hc0) ENNReal.ofReal_ne_top]
      refine le_iInf fun htd => ?_
      calc ν (En n) ≤ ν (⋃ k, En n ∩ f ⁻¹' t k) := by
            refine measure_mono fun x hx => ?_
            obtain ⟨k, hk⟩ := mem_iUnion.1 (ht ⟨x, hx.1, rfl⟩)
            exact mem_iUnion.2 ⟨k, hx, hk⟩
        _ ≤ ∑' k, ν (En n ∩ f ⁻¹' t k) := measure_iUnion_le _
        _ ≤ ∑' k, ENNReal.ofReal c * ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ α := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            rcases (En n ∩ f ⁻¹' t k).eq_empty_or_nonempty with h0 | ⟨x, hx, hxk⟩
            · rw [h0, measure_empty]; exact zero_le
            have hne : (t k).Nonempty := ⟨f x, hxk⟩
            have hfin : Metric.ediam (t k) ≠ ∞ :=
              ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htd k)
            set D := (Metric.ediam (t k)).toReal
            have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
            have hDδ : D < δ :=
              (ENNReal.toReal_le_of_le_ofReal (half_pos hδ).le (htd k)).trans_lt (half_lt_self hδ)
            have hD : ∀ d, D < d → d ≤ δ → ν (En n ∩ f ⁻¹' t k) ≤ ENNReal.ofReal (c * d ^ α) := by
              intro d hd hdδ
              refine (measure_mono fun y hy => ?_).trans (hx.2 d (hD0.trans_lt hd) hdδ (t k) hxk
                fun y hy y' hy' => ?_)
              · exact ⟨hy.2, hEY hy.1.1⟩
              · refine le_trans ?_ hd.le
                rw [dist_edist]
                exact ENNReal.toReal_mono hfin (Metric.edist_le_ediam_of_mem hy hy')
            have hlim : Tendsto (fun d => ENNReal.ofReal (c * d ^ α)) (𝓝[>] D)
                (𝓝 (ENNReal.ofReal (c * D ^ α))) := by
              refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
              exact (((Real.continuous_rpow_const hα.le).tendsto D).const_mul c).mono_left
                nhdsWithin_le_nhds
            have h1 : ν (En n ∩ f ⁻¹' t k) ≤ ENNReal.ofReal (c * D ^ α) := by
              refine ge_of_tendsto hlim ?_
              filter_upwards [Ioc_mem_nhdsGT hDδ] with d hd using hD d hd.1 hd.2
            refine h1.trans_eq ?_
            rw [iSup_pos hne, ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_rpow_of_nonneg hD0 hα.le,
              ENNReal.ofReal_toReal hfin]
        _ = _ := ENNReal.tsum_mul_left
    calc ν E = ν (⋃ n, En n) := by rw [← hU]
      _ = ⨆ n, ν (En n) := hmono.measure_iUnion
      _ ≤ _ := iSup_le hEn
  by_cases htop : μH[α] (f '' E) = ∞
  · rw [htop, ENNReal.mul_top (by simpa using hφ)]; exact le_top
  · have hlim : Tendsto (fun c => ENNReal.ofReal c * μH[α] (f '' E)) (𝓝[>] φ)
        (𝓝 (ENNReal.ofReal φ * μH[α] (f '' E))) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto φ).mono_left
        nhdsWithin_le_nhds) (Or.inr htop)
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun c hc => key c hc)

namespace Sys

variable {ι : Type*} {T : ι → Test} (S : Sys T)

/-- The uniform mass on a piece of level `i` gives every set at most the mass of its diameter. -/
theorem be_le_diam {i : ℕ} {st : St} (h : S.V i st) {V : Set ℂ} (hV : MeasurableSet V) {d : ℝ}
    (hd : 0 < d) (hVd : ∀ y ∈ V, ∀ y' ∈ V, dist y y' ≤ d) : S.be i st V ≤ ENNReal.ofReal d := by
  rw [S.be_apply i st hV]
  refine ENNReal.ofReal_le_ofReal ?_
  have hP : 0 < ar (S.P i st) := h.2.2
  have hPm : Real.pi / 4 * (S.F i).m ^ 2 ≤ ar (S.P i st) := (S.valid i).le_area h.1 h.2.1 hP
  have hw := S.w_pos i
  have hwm := S.w_le i
  have hpi := Real.pi_pos
  have h1 : ar (V ∩ S.P i st) ≤ ar (S.P i st) := ar_mono inter_subset_right (Fam.piece_finite _ _)
  have h2 : ar (V ∩ S.P i st) ≤ Real.pi / 4 * d ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono inter_subset_left).trans (isodiametric V hVd))
  have h3 : Real.pi / 4 * S.w i ^ 2 ≤ ar (S.P i st) := by
    refine le_trans ?_ hPm; gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ hP]
  rcases le_total (S.w i) d with hwd | hwd
  · exact mul_le_mul hwd h1 (ar_nonneg _) hd.le
  · calc S.w i * ar (V ∩ S.P i st) ≤ S.w i * (Real.pi / 4 * d ^ 2) := by gcongr
      _ = d * (Real.pi / 4 * (S.w i * d)) := by ring
      _ ≤ d * (Real.pi / 4 * (S.w i * S.w i)) := by gcongr
      _ ≤ d * ar (S.P i st) := by rw [← sq]; gcongr

theorem w_le_one (i : ℕ) : S.w i ≤ 1 := by
  have h := S.card_lev i
  have hw := S.w_pos i
  have h0 : (S.lev i).card ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  have h1 : (1 : ℝ) ≤ (S.lev i).card := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  nlinarith

theorem m_le_pow (i : ℕ) : (S.F i).m ≤ (1 / 2) ^ i := by
  cases i with
  | zero => rw [S.m_zero]; simp
  | succ i =>
    exact (S.m_succ_le i).trans (mul_le_of_le_one_right (by positivity) (S.w_le_one i))

/-- The branch `z` uses a block at level `i`. -/
def Blk (ω : List ℕ → U) (z : ℕ → I) (i : ℕ) : Prop := (S.sta ω z i).2 < (S.F i).K

theorem measurableSet_blk (i : ℕ) :
    MeasurableSet {p : (List ℕ → U) × (ℕ → I) | S.Blk p.1 p.2 i} :=
  (S.measurable_sta i) (Set.to_countable {st : St | st.2 < (S.F i).K}).measurableSet

/-- The branches that use blocks at infinitely many levels in `J`. -/
def Hit (J : Set ℕ) (ω : List ℕ → U) (z : ℕ → I) : Prop := ∃ᶠ i in atTop, i ∈ J ∧ S.Blk ω z i

theorem prob_pre {i : ℕ} {σ : List ℕ} (h : σ ∈ S.lev i) :
    PZ {z | S.pre z i = σ} = ENNReal.ofReal (S.w i) := by
  have hm : MeasurableSet {z | S.pre z i = σ} := (S.measurable_pre i) (measurableSet_singleton σ)
  have h1 := S.lintegral_pre i (({σ} : Set (List ℕ)).indicator 1)
  rw [Finset.sum_eq_single_of_mem σ h (fun b _ hb => by simp [hb])] at h1
  rw [indicator_of_mem (mem_singleton σ), Pi.one_apply, mul_one] at h1
  rw [← lintegral_indicator_one hm, ← h1]
  rfl

/-- If the images of the blocks of the levels in `J` have small diameter, then the image of the
limit set has small Hausdorff measure. -/
theorem image_hausdorff_le {f : ℂ → ℂ} {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) {J : Set ℕ}
    (hD : ∀ i ∈ J, ∃ D : ℝ, 0 ≤ D ∧ D ^ α ≤ c * (S.F i).m ∧
      ∀ p < (S.F i).K, ∀ x ∈ (S.F i).set p, ∀ y ∈ (S.F i).set p, dist (f x) (f y) ≤ D)
    (ω : List ℕ → U) {Zs : Set (ℕ → I)}
    (h1 : ∀ z ∈ Zs, ∀ᶠ i in atTop, S.pt ω z ∈ S.P i (S.sta ω z i))
    (h2 : ∀ z ∈ Zs, S.Hit J ω z) :
    μH[α] (f '' (S.pt ω '' Zs)) ≤ ENNReal.ofReal c * PZ {z | S.Hit J ω z} := by
  classical
  let Zj : ℕ → Set (ℕ → I) := fun j => {z | z ∈ Zs ∧ ∀ i ≥ j, S.pt ω z ∈ S.P i (S.sta ω z i)}
  have hmono : Monotone fun j => f '' (S.pt ω '' Zj j) := fun a b hab =>
    image_mono (image_mono fun z hz => ⟨hz.1, fun i hi => hz.2 i (hab.trans hi)⟩)
  have hU : f '' (S.pt ω '' Zs) = ⋃ j, f '' (S.pt ω '' Zj j) := by
    rw [← image_iUnion, ← image_iUnion]
    congr 2
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun j z hz => hz.1)
    obtain ⟨j, hj⟩ := eventually_atTop.1 (h1 z hz)
    exact mem_iUnion.2 ⟨j, hz, hj⟩
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun j => ?_
  let bad : ℕ → List ℕ → Prop := fun k σ =>
    k ≤ σ.length ∧ σ.length ∈ J ∧ (S.node ω σ).2 < (S.F σ.length).K
  let good : ℕ → List ℕ → Prop := fun k σ => σ ∈ S.lev σ.length ∧ bad k σ ∧
    ∀ ρ, ρ <:+ σ → ρ.length < σ.length → ¬ bad k ρ
  let t : ℕ → List ℕ → Set ℂ := fun k σ =>
    if good k σ then f '' S.P σ.length (S.node ω σ) else ∅
  let A : ℕ → Set (ℕ → I) := fun k => {z | ∃ i ≥ k, i ∈ J ∧ S.Blk ω z i}
  have hAm : ∀ k, MeasurableSet (A k) := fun k => by
    have : A k = ⋃ i ∈ {i | k ≤ i ∧ i ∈ J}, {z | S.Blk ω z i} := by
      ext z; simp only [A, mem_ofPred_eq, mem_iUnion, exists_prop, and_assoc, ge_iff_le]
    rw [this]
    refine MeasurableSet.biUnion (Set.to_countable _) fun i _ => ?_
    exact measurable_prodMk_left (x := ω) (S.measurableSet_blk i)
  -- diameters of the covering sets
  have hdiam : ∀ k σ, good k σ → Metric.ediam (t k σ) ^ α ≤
      ENNReal.ofReal (c * (S.F σ.length).m) := by
    intro k σ hg
    obtain ⟨D, hD0, hDα, hD⟩ := hD σ.length hg.2.1.2.1
    have hV := S.node_V ω σ
    have hP : S.P σ.length (S.node ω σ) = (S.F σ.length).set (S.node ω σ).2 :=
      (S.valid _).piece_eq hg.2.1.2.2 hV.2.2
    have h3 : Metric.ediam (t k σ) ≤ ENNReal.ofReal D := by
      simp only [t, hg, ite_true, hP]
      refine Metric.ediam_le ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hD _ hg.2.1.2.2 x hx y hy)
    refine (ENNReal.rpow_le_rpow h3 hα.le).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hD0 hα.le]
    exact ENNReal.ofReal_le_ofReal hDα
  let r : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (c * (1 / 2) ^ k) ^ (1 / α)
  have hr : Tendsto r atTop (𝓝 0) := by
    have e1 : Tendsto (fun k : ℕ => ENNReal.ofReal (c * (1 / 2) ^ k)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_half.const_mul c)
      simp only [mul_zero, ENNReal.ofReal_zero] at this
      exact this
    have := ((ENNReal.continuous_rpow_const (y := 1 / α)).tendsto 0).comp e1
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
  have hcov : ∀ k, j ≤ k → f '' (S.pt ω '' Zj j) ⊆ ⋃ σ, t k σ := by
    rintro k hjk _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hex : ∃ i, k ≤ i ∧ i ∈ J ∧ S.Blk ω z i := by
      obtain ⟨i, hi, hi'⟩ := (frequently_atTop.1 (h2 z hz.1)) k
      exact ⟨i, hi, hi'⟩
    have hsp := Nat.find_spec hex
    refine mem_iUnion.2 ⟨S.pre z (Nat.find hex), ?_⟩
    have hg : good k (S.pre z (Nat.find hex)) := by
      refine ⟨by rw [length_pre]; exact S.pre_mem_lev z _, ⟨?_, ?_, ?_⟩, fun ρ hρ hl hb => ?_⟩
      · rw [length_pre]; exact hsp.1
      · rw [length_pre]; exact hsp.2.1
      · rw [length_pre]; exact hsp.2.2
      · rw [length_pre] at hl
        have hρ' : ρ = S.pre z ρ.length := S.eq_pre_of_suffix hρ
        refine Nat.find_min hex hl ⟨hb.1, hb.2.1, ?_⟩
        have := hb.2.2
        rw [hρ', length_pre] at this
        exact this
    simp only [t, hg, ite_true, length_pre]
    exact ⟨_, hz.2 _ (hjk.trans hsp.1), rfl⟩
  have hsum : ∀ k, 1 ≤ k → ∑' σ, Metric.ediam (t k σ) ^ α ≤
      ENNReal.ofReal (c * (1 - (1 / 2) ^ k)⁻¹) * PZ (A k) := by
    intro k hk
    have hk' : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hk0 : 0 < (1 - (1 / 2 : ℝ) ^ k)⁻¹ := inv_pos.2 (by linarith)
    let B : List ℕ → Set (ℕ → I) := fun σ => if good k σ then {z | S.pre z σ.length = σ} else ∅
    have hBm : ∀ σ, MeasurableSet (B σ) := fun σ => by
      by_cases hg : good k σ
      · simp only [B, hg, ite_true]
        exact (S.measurable_pre _) (measurableSet_singleton σ)
      · simp only [B, hg, ite_false]; exact MeasurableSet.empty
    have hBd : Pairwise fun σ ρ => Disjoint (B σ) (B ρ) := by
      have aux : ∀ σ ρ z, good k σ → good k ρ → S.pre z σ.length = σ → S.pre z ρ.length = ρ →
          ¬ σ.length < ρ.length := fun σ ρ z hσ hρ h3 h4 hl =>
        hρ.2.2 σ (by rw [← h3, ← h4]; exact S.pre_suffix z hl.le) hl hσ.2.1
      intro σ ρ hne
      refine Set.disjoint_left.2 fun z hz hz' => ?_
      by_cases hg : good k σ
      swap
      · simp [B, hg] at hz
      by_cases hg' : good k ρ
      swap
      · simp [B, hg'] at hz'
      simp only [B, hg, hg', ite_true, mem_ofPred_eq] at hz hz'
      have hl : σ.length = ρ.length :=
        le_antisymm (not_lt.1 (aux ρ σ z hg' hg hz' hz)) (not_lt.1 (aux σ ρ z hg hg' hz hz'))
      exact hne (by rw [← hz, ← hz', hl])
    calc _ ≤ ∑' σ, ENNReal.ofReal (c * (1 - (1 / 2) ^ k)⁻¹) * PZ (B σ) := by
          refine ENNReal.tsum_le_tsum fun σ => ?_
          by_cases hg : good k σ
          · refine (hdiam k σ hg).trans ?_
            simp only [B, hg, ite_true]
            rw [S.prob_pre hg.1, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hc
            rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
            have hm := (S.valid σ.length).m_pos
            have h5 := S.le_w σ.length
            have h6 : (1 / 2 : ℝ) ^ σ.length ≤ (1 / 2) ^ k :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hg.2.1.1
            nlinarith
          · simp only [t, hg, ite_false, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hα]
            exact zero_le
      _ = ENNReal.ofReal (c * (1 - (1 / 2) ^ k)⁻¹) * PZ (⋃ σ, B σ) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hBd hBm]
      _ ≤ _ := by
          refine mul_le_mul_right (measure_mono (iUnion_subset fun σ z hz => ?_)) _
          by_cases hg : good k σ
          · simp only [B, hg, ite_true, mem_ofPred_eq] at hz
            refine ⟨σ.length, hg.2.1.1, hg.2.1.2.1, ?_⟩
            have := hg.2.1.2.2
            rw [Blk, sta, hz]; exact this
          · simp [B, hg] at hz
  have hlim : Tendsto (fun k => ENNReal.ofReal (c * (1 - (1 / 2) ^ k)⁻¹) * PZ (A k)) atTop
      (𝓝 (ENNReal.ofReal c * PZ {z | S.Hit J ω z})) := by
    have e1 : Tendsto (fun k : ℕ => c * (1 - (1 / 2 : ℝ) ^ k)⁻¹) atTop (𝓝 c) := by
      simpa using ((tendsto_half.const_sub 1).inv₀ (by norm_num)).const_mul c
    have hAi : ⋂ k, A k = {z | S.Hit J ω z} := by
      ext z
      simp only [mem_iInter, A, mem_ofPred_eq, Hit, frequently_atTop]
    have e2 : Tendsto (fun k => PZ (A k)) atTop (𝓝 (PZ {z | S.Hit J ω z})) := by
      rw [← hAi]
      exact tendsto_measure_iInter_atTop (fun k => (hAm k).nullMeasurableSet)
        (fun a b hab z ⟨i, hi, h⟩ => ⟨i, le_trans hab hi, h⟩) ⟨0, measure_ne_top _ _⟩
    exact ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.tendsto c).comp e1)
      (Or.inr (measure_ne_top _ _)) e2 (Or.inr ENNReal.ofReal_ne_top)
  refine (Measure.hausdorffMeasure_le_liminf_tsum α _ (l := atTop) r hr t ?_ ?_).trans ?_
  · refine Eventually.of_forall fun k σ => ?_
    by_cases hg : good k σ
    · have h3 : ENNReal.ofReal (c * (S.F σ.length).m) ≤ ENNReal.ofReal (c * (1 / 2) ^ k) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((S.m_le_pow _).trans ?_) hc)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hg.2.1.1
      have h4 := ENNReal.rpow_le_rpow ((hdiam k σ hg).trans h3) (by positivity : 0 ≤ 1 / α)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hα.ne', ENNReal.rpow_one] at h4
    · simp only [t, hg, ite_false, Metric.ediam_empty]; exact zero_le
  · exact (eventually_ge_atTop j).mono fun k hk => hcov k hk
  · refine (liminf_le_liminf ((eventually_ge_atTop 1).mono fun k hk => hsum k hk)).trans_eq ?_
    exact hlim.liminf_eq

end Sys

end HausdorffMeasuresPlaneLine
