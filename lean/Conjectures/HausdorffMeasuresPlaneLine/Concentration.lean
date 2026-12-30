import Conjectures.HausdorffMeasuresPlaneLine.Extract
import Conjectures.HausdorffMeasuresPlaneLine.Rich
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The function does not concentrate area

If `g` maps `μH[1]` to `μH[1/2]` and agrees with the Borel function `G` in the construction, then
for fine dyadic squares almost all of the unit square is mapped by `G` without concentration of
area beyond the factor `π / 4`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

/-- The line is split into a set where `ν` is at least `c` times Lebesgue measure and a set where
it is at most `c` times Lebesgue measure. -/
theorem exists_heavy_part (ν : Measure ℝ) [IsFiniteMeasure ν] (c : ℝ≥0∞) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧ (∀ S ⊆ Y, MeasurableSet S → c * volume S ≤ ν S) ∧
      ∀ S ⊆ Yᶜ, MeasurableSet S → ν S ≤ c * volume S := by
  obtain ⟨s, hs, hs1, hs2⟩ := Measure.mutuallySingular_singularPart ν volume
  have hd := Measure.haveLebesgueDecomposition_add ν (volume : Measure ℝ)
  have hr := Measure.measurable_rnDeriv ν (volume : Measure ℝ)
  have hc : MeasurableSet {x | c ≤ ν.rnDeriv volume x} := measurableSet_le measurable_const hr
  refine ⟨sᶜ ∪ {x | c ≤ ν.rnDeriv volume x}, hs.compl.union hc, fun S hS hSm => ?_,
    fun S hS hSm => ?_⟩
  · have h1 : volume S ≤ volume (S ∩ s) := by
      calc volume S ≤ volume ((S ∩ s) ∪ sᶜ) := measure_mono fun x hx => by
            by_cases h : x ∈ s
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr h
        _ ≤ volume (S ∩ s) + volume sᶜ := measure_union_le _ _
        _ = _ := by rw [hs2, add_zero]
    calc c * volume S ≤ c * volume (S ∩ s) := mul_le_mul_right h1 _
      _ = ∫⁻ _ in S ∩ s, c := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in S ∩ s, ν.rnDeriv volume x := setLIntegral_mono hr fun x hx =>
          (hS hx.1).resolve_left fun h => h hx.2
      _ = volume.withDensity (ν.rnDeriv volume) (S ∩ s) := (withDensity_apply _ (hSm.inter hs)).symm
      _ ≤ ν (S ∩ s) := Measure.withDensity_rnDeriv_le _ _ _
      _ ≤ ν S := measure_mono inter_subset_left
  · have h1 : ν.singularPart volume S = 0 := measure_mono_null (fun x hx => by
      by_contra h; exact hS hx (Or.inl h)) hs1
    calc ν S = ν.singularPart volume S + volume.withDensity (ν.rnDeriv volume) S := by
          conv_lhs => rw [hd]
          rfl
      _ = ∫⁻ x in S, ν.rnDeriv volume x := by rw [h1, zero_add, withDensity_apply _ hSm]
      _ ≤ ∫⁻ _ in S, c := setLIntegral_mono measurable_const fun x hx => by
          by_contra h; exact hS hx (Or.inr (not_le.1 h).le)
      _ = c * volume S := setLIntegral_const _ _

theorem hausdorff_image_ofReal (G : ℂ → ℝ) (A : Set ℂ) :
    μH[1 / 2] ((fun x => (G x : ℂ)) '' A) = μH[1 / 2] (G '' A) := by
  rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num)), image_image]

variable {g G : ℂ → ℝ}

/-- The heavy parts for the factor `π / 4 (1 + ε)` cannot carry a fixed area for all dyadic
partitions. -/
theorem exists_small_heavy (hG : Measurable G) (hH : ∀ A : Set ℂ, μH[1 / 2] (g '' A) = μH[1] A)
    (hgG : Agrees g G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {Y : ℕ → ℕ × ℕ → Set ℝ}
    (hY : ∀ n c, MeasurableSet (Y n c))
    (hνY : ∀ n c, ∀ S ⊆ Y n c, MeasurableSet S →
      ENNReal.ofReal (Real.pi / 4 * (1 + ε)) * volume S ≤ volume (cell n c ∩ G ⁻¹' S))
    {η : ℝ} (hη : 0 < η) : ∃ n, ∑ c ∈ cells n, ar (cell n c ∩ G ⁻¹' Y n c) < η := by
  by_contra hcon
  push Not at hcon
  let Good : ℕ → ℕ → Fam → Prop := fun i _ F =>
    (Odd i → ε / 16 * η ≤ F.total + 2 * (1 / 2) ^ i ∧
      ∀ p < F.K, ∀ x ∈ F.set p, ∀ y ∈ F.set p, dist (G x) (G y) ≤ F.m ^ 2 / (1 + ε / 2)) ∧
    (Even i → 1 ≤ F.total + 2 * (1 / 2) ^ i ∧
      ∀ p < F.K, ∀ x ∈ F.set p, ∀ y ∈ F.set p, dist x y ≤ 2 * F.m)
  obtain ⟨S, hS⟩ := exists_sys (fun _ : Unit => idTest) Good 0 fun i _ n _ δ hδ => by
    rcases Nat.even_or_odd i with hi | hi
    · obtain ⟨F, h1, h2, h3⟩ := exists_square_fam i n hδ
      exact ⟨F, h1, h2, fun h => absurd hi (Nat.not_even_iff_odd.2 h), fun _ => h3⟩
    · obtain ⟨F, h1, h2, h3⟩ := exists_rich_fam hG hε hε1 i n (hY n) (hνY n) hη (hcon n) hδ
      exact ⟨F, h1, h2, fun _ => h3, fun h => absurd h (Nat.not_even_iff_odd.2 hi)⟩
  have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hid := S.ae_density_id (t := ()) rfl
  set J : Set ℕ := {i | Odd i}
  set J' : Set ℕ := {i | Even i ∧ 1 ≤ i}
  have hJ'f : ∃ᶠ i in atTop, i ∈ J' := frequently_atTop.2 fun a =>
    ⟨2 * a + 2, by omega, ⟨a + 1, by omega⟩, by omega⟩
  have hhit' : ∀ᵐ p ∂Sys.PP, S.Hit J' p.1 p.2 :=
    S.ae_hit hJ'f fun i hi => (((hS i hi.2).1.2 hi.1).1)
  have hodd : ∀ i ∈ J, 1 ≤ i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd hi (by decide)
    · exact h
  have hpos : Sys.PP {p | S.Hit J p.1 p.2 ∧ S.pt p.1 p.2 ∈ (univ : Set ℂ)} ≠ 0 := by
    have h1 : ENNReal.ofReal (1 / 2 * (ε / 32 * η)) ≤ Sys.PP {p | S.Hit J p.1 p.2} := by
      refine S.le_prob_hit ?_
      have h2 : ∀ᶠ i in atTop, 2 * (1 / 2 : ℝ) ^ i < ε / 32 * η := by
        have := hhalf.const_mul 2
        rw [mul_zero] at this
        exact this.eventually (gt_mem_nhds (by positivity))
      have h3 : ∃ᶠ i in atTop, i ∈ J := frequently_atTop.2 fun a => ⟨2 * a + 1, by omega, a, rfl⟩
      refine (h3.and_eventually h2).mono fun i hi => ⟨hi.1, ?_⟩
      have := ((hS i (hodd i hi.1)).1.1 hi.1).1
      linarith [hi.2]
    simp only [mem_univ, and_true]
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) h1).ne'
  obtain ⟨ω, Zs, hZm, hZ, hZp, hZ0⟩ := S.exists_good hid hgG MeasurableSet.univ
    (Q := fun p => S.Hit J' p.1 p.2 ∧ (∀ᶠ i in atTop, S.pt p.1 p.2 ∈ S.P i (S.sta p.1 p.2 i)) ∧
      UpperDensityLE (S.mu p.1) id unitSq 1 1 (S.pt p.1 p.2) ∧ S.pt p.1 p.2 ∈ unitSq)
    (by filter_upwards [hhit', S.ae_mem_piece, hid, S.ae_mem_unitSq] with p h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩) hpos fun ω Zs hZ => by
      have h1 := S.image_hausdorff_le (f := id) one_pos zero_le_two (J := J') (fun i hi =>
        ⟨2 * (S.F i).m, by have := (S.valid i).m_pos; positivity, by rw [Real.rpow_one],
          ((hS i hi.2).1.2 hi.1).2⟩) ω (fun z hz => (hZ z hz).1.2.1) fun z hz => (hZ z hz).1.1
      rw [image_id] at h1
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
  simp only [mem_univ, ofPred_true, inter_univ] at hZ0
  set c : ℝ := (1 + ε / 2) ^ (-(1 / 2) : ℝ)
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hup := S.image_hausdorff_le (f := fun x => (G x : ℂ)) (α := 1 / 2) (by norm_num) hc0.le
    (J := J) (fun i hi => by
      have hm := (S.valid i).m_pos
      refine ⟨(S.F i).m ^ 2 / (1 + ε / 2), by positivity, le_of_eq ?_, fun p hp x hx y hy => ?_⟩
      · rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hm.le, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), mul_comm]
      · rw [Complex.isometry_ofReal.dist_eq]
        exact ((hS i (hodd i hi)).1.1 hi).2 p hp x hx y hy)
    ω (fun z hz => (hZ z hz).1.2.1) fun z hz => (hZ z hz).2.1
  rw [hausdorff_image_ofReal, ← hZp] at hup
  have hlow := (S.measure_branches_le ω Zs).trans (le_hausdorff_of_density (f := id)
    (Y := unitSq) one_pos one_pos
    (image_subset_iff.2 fun z hz => (hZ z hz).1.2.2.2)
    (forall_mem_image.2 fun z hz => (hZ z hz).1.2.2.1))
  have himg : g '' (S.pt ω '' Zs) = G '' (S.pt ω '' Zs) :=
    image_congr (forall_mem_image.2 fun z hz => (hZ z hz).2.2)
  rw [ENNReal.ofReal_one, one_mul, image_id, ← hH, himg] at hlow
  have h1 : PZ Zs < PZ Zs := by
    calc PZ Zs ≤ ENNReal.ofReal c * PZ Zs := hlow.trans hup
      _ < 1 * PZ Zs := by
          rw [ENNReal.mul_lt_mul_iff_left hZ0 (measure_ne_top _ _)]
          rwa [ENNReal.ofReal_lt_one]
      _ = _ := one_mul _
  exact lt_irrefl _ h1

/-- There is a large part `X₁` of the unit square on which `G` is bounded and does not concentrate
area inside the squares of one dyadic partition. -/
theorem exists_part (hG : Measurable G) (hH : ∀ A : Set ℂ, μH[1 / 2] (g '' A) = μH[1] A)
    (hgG : Agrees g G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (L : ℝ) (X₁ : Set ℂ), MeasurableSet X₁ ∧ X₁ ⊆ unitSq ∧ ar (unitSq \ X₁) < η ∧
      (∀ x ∈ X₁, |G x| ≤ L) ∧ ∀ c ∈ cells n, ∀ S : Set ℝ, MeasurableSet S →
        volume (cell n c ∩ G ⁻¹' S ∩ X₁) ≤ ENNReal.ofReal (Real.pi / 4 * (1 + ε)) * volume S := by
  have hfin : ∀ n c, IsFiniteMeasure ((volume.restrict (cell n c)).map G) := fun n c => by
    have : IsFiniteMeasure (volume.restrict (cell n c)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_cell_ne_top n c).lt_top⟩
    exact Measure.isFiniteMeasure_map _ _
  have hν : ∀ n c, ∀ S : Set ℝ, MeasurableSet S →
      (volume.restrict (cell n c)).map G S = volume (cell n c ∩ G ⁻¹' S) := fun n c S hS => by
    rw [Measure.map_apply hG hS, Measure.restrict_apply (hG hS), inter_comm]
  choose Y hY hY1 hY2 using fun n c => exists_heavy_part ((volume.restrict (cell n c)).map G)
    (ENNReal.ofReal (Real.pi / 4 * (1 + ε)))
  obtain ⟨n, hn⟩ := exists_small_heavy hG hH hgG hε hε1 hY
    (fun n c S hS hSm => (hY1 n c S hS hSm).trans_eq (hν n c S hSm)) hη
  set A : Set ℂ := ⋃ c ∈ cells n, cell n c ∩ G ⁻¹' Y n c
  have hAm : MeasurableSet A := Finset.measurableSet_biUnion _ fun c _ =>
    (measurableSet_cell n c).inter (hG (hY n c))
  have hA : ar A < η := lt_of_le_of_lt (measureReal_biUnion_finset_le _ _) hn
  let D : ℕ → Set ℂ := fun k => unitSq ∩ {x | (k : ℝ) < |G x|}
  have hDm : ∀ k, MeasurableSet (D k) := fun k =>
    measurableSet_unitSq.inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hG))
  have hD : Tendsto (fun k => ar (D k)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := (volume : Measure ℂ)) (s := D)
      (fun k => (hDm k).nullMeasurableSet)
      (fun a b hab x hx => ⟨hx.1, show (a : ℝ) < |G x| from
        lt_of_le_of_lt (Nat.cast_le.2 hab) hx.2⟩)
      ⟨0, ne_top_of_le_ne_top volume_unitSq_ne_top (measure_mono inter_subset_left)⟩
    have h2 : ⋂ k, D k = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge |G x|
      exact absurd (mem_iInter.1 hx k).2 (not_lt.2 hk)
    rw [h2, measure_empty] at h1
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨k, hk⟩ := (hD.eventually (gt_mem_nhds (sub_pos.2 hA))).exists
  have hAu : A ⊆ unitSq := iUnion₂_subset fun c hc => inter_subset_left.trans (cell_subset_unitSq hc)
  refine ⟨n, k, unitSq \ (A ∪ D k), measurableSet_unitSq.diff (hAm.union (hDm k)), sdiff_subset, ?_,
    fun x hx => ?_, fun c hc S hS => ?_⟩
  · rw [Set.sdiff_sdiff_right_self]
    calc ar (unitSq ∩ (A ∪ D k)) ≤ ar (A ∪ D k) := ar_mono inter_subset_right
          (ne_top_of_le_ne_top volume_unitSq_ne_top
            (measure_mono (union_subset hAu inter_subset_left)))
      _ ≤ ar A + ar (D k) := measureReal_union_le _ _
      _ < η := by linarith
  · by_contra h
    exact hx.2 (Or.inr ⟨hx.1, not_le.1 h⟩)
  · calc volume (cell n c ∩ G ⁻¹' S ∩ (unitSq \ (A ∪ D k)))
        ≤ volume (cell n c ∩ G ⁻¹' (S \ Y n c)) := measure_mono fun x hx =>
          ⟨hx.1.1, hx.1.2, fun h => hx.2.2 (Or.inl (mem_iUnion₂.2 ⟨c, hc, hx.1.1, h⟩))⟩
      _ ≤ ENNReal.ofReal (Real.pi / 4 * (1 + ε)) * volume (S \ Y n c) := by
          rw [← hν n c _ (hS.diff (hY n c))]
          exact hY2 n c _ (fun x hx => hx.2) (hS.diff (hY n c))
      _ ≤ _ := mul_le_mul_right (measure_mono sdiff_subset) _

end HausdorffMeasuresPlaneLine
