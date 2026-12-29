import Conjectures.MauldinMatrixSubrings.ContentDim
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Frostman's lemma for analytic sets

If an analytic subset of a finite power of the line has Hausdorff dimension above `d`, then it
carries a compactly supported probability measure giving mass `O(2^(-dℓ))` to each dyadic cube of
level `ℓ`. The mass of a cube is split among its children in proportion to their content.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

variable {ι : Type*}

/-- The position of the parent cube. -/
def par (k : ι → ℤ) : ι → ℤ := fun i => k i / 2

theorem idx_eq_par (ℓ : ℕ) (x : ι → ℝ) : idx ℓ x = par (idx (ℓ + 1) x) := by
  funext i
  have h := Int.floor_div_natCast (x i * 2 ^ (ℓ + 1)) 2
  simp only [idx, par]
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← h]
  congr 1
  push_cast; rw [pow_succ]; ring

theorem idx_eq_iterate (ℓ j : ℕ) (x : ι → ℝ) : idx ℓ x = par^[j] (idx (ℓ + j) x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ih, idx_eq_par (ℓ + j) x, Function.iterate_succ_apply]; rfl

open Classical in
/-- The total value of the children. -/
def kids (v : ℕ → (ι → ℤ) → ℝ≥0∞) (ℓ : ℕ) (k : ι → ℤ) : ℝ≥0∞ :=
  ∑' k', if par k' = k then v (ℓ + 1) k' else 0

open Classical in
/-- Mass one at `k₀` in level zero, split among children in proportion to `v`. -/
def mass (v : ℕ → (ι → ℤ) → ℝ≥0∞) (k₀ : ι → ℤ) : ℕ → (ι → ℤ) → ℝ≥0∞
  | 0, k => if k = k₀ then 1 else 0
  | ℓ + 1, k => mass v k₀ ℓ (par k) * (v (ℓ + 1) k / kids v ℓ (par k))

section mass

variable {v : ℕ → (ι → ℤ) → ℝ≥0∞} {k₀ : ι → ℤ}

theorem mass_le (hv : ∀ ℓ k, v ℓ k ≤ kids v ℓ k) (h0 : v 0 k₀ ≠ 0) (ht : v 0 k₀ ≠ ∞) (ℓ : ℕ)
    (k : ι → ℤ) : mass v k₀ ℓ k ≤ v ℓ k / v 0 k₀ := by
  induction ℓ generalizing k with
  | zero =>
    rw [mass]; split_ifs with h
    · rw [h, ENNReal.div_self h0 ht]
    · exact zero_le
  | succ ℓ ih =>
    rw [mass]
    calc _ ≤ v ℓ (par k) / v 0 k₀ * (v (ℓ + 1) k / kids v ℓ (par k)) := by gcongr; exact ih _
      _ = (v ℓ (par k) / kids v ℓ (par k)) * (v (ℓ + 1) k / v 0 k₀) := by
          simp only [div_eq_mul_inv]; ring
      _ ≤ 1 * (v (ℓ + 1) k / v 0 k₀) := by
          gcongr; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hv _ _)
      _ = _ := one_mul _

theorem mass_kids (hv : ∀ ℓ k, v ℓ k ≤ kids v ℓ k) (hf : ∀ ℓ k, kids v ℓ k ≠ ∞) (h0 : v 0 k₀ ≠ 0)
    (ht : v 0 k₀ ≠ ∞) (ℓ : ℕ) (k : ι → ℤ) : kids (mass v k₀) ℓ k = mass v k₀ ℓ k := by
  classical
  have h1 : kids (mass v k₀) ℓ k = mass v k₀ ℓ k * (kids v ℓ k * (kids v ℓ k)⁻¹) := by
    conv_rhs => rw [kids, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [kids]
    refine tsum_congr fun k' => ?_
    split_ifs with h
    · rw [mass, h, div_eq_mul_inv]; rfl
    · simp
  rw [h1]
  rcases eq_or_ne (kids v ℓ k) 0 with h | h
  · have : mass v k₀ ℓ k = 0 := by
      have h2 : v ℓ k = 0 := nonpos_iff_eq_zero.1 ((hv ℓ k).trans h.le)
      have := mass_le hv h0 ht ℓ k
      rwa [h2, ENNReal.zero_div, nonpos_iff_eq_zero] at this
    rw [this, zero_mul]
  · rw [ENNReal.mul_inv_cancel h (hf ℓ k), mul_one]

open Classical in
theorem mass_iterate (hv : ∀ ℓ k, v ℓ k ≤ kids v ℓ k) (hf : ∀ ℓ k, kids v ℓ k ≠ ∞)
    (h0 : v 0 k₀ ≠ 0) (ht : v 0 k₀ ≠ ∞) (ℓ j : ℕ) (k : ι → ℤ) :
    (∑' k', if par^[j] k' = k then mass v k₀ (ℓ + j) k' else 0) = mass v k₀ ℓ k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have h1 : ∀ k', (if par^[j] k' = k then mass v k₀ (ℓ + j) k' else 0) =
        ∑' k'', if par k'' = k' then (if par^[j] k' = k then mass v k₀ (ℓ + j + 1) k'' else 0)
          else 0 := by
      intro k'
      split_ifs with h
      · exact (mass_kids hv hf h0 ht (ℓ + j) k').symm
      · simp
    simp_rw [h1]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun k'' => ?_
    rw [tsum_eq_single (par k'')]
    · rw [ite_eq_left rfl, Function.iterate_succ_apply, add_assoc]
    · intro b hb; simp [hb.symm]

theorem mass_total (hv : ∀ ℓ k, v ℓ k ≤ kids v ℓ k) (hf : ∀ ℓ k, kids v ℓ k ≠ ∞)
    (h0 : v 0 k₀ ≠ 0) (ht : v 0 k₀ ≠ ∞) (ℓ : ℕ) : ∑' k, mass v k₀ ℓ k = 1 := by
  classical
  induction ℓ with
  | zero => simp [mass]
  | succ ℓ ih =>
    rw [← ih]
    have h1 : ∀ k, mass v k₀ ℓ k = ∑' k', if par k' = k then mass v k₀ (ℓ + 1) k' else 0 :=
      fun k => (mass_kids hv hf h0 ht ℓ k).symm
    simp_rw [h1 _]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun k => ?_
    rw [tsum_eq_single (par k)]
    · simp
    · intro b hb; simp [hb.symm]

end mass

variable [Fintype ι]

omit [Fintype ι] in
theorem content_iUnion_le' {β : Type*} [Countable β] (d : ℝ) (E : β → Set (ι → ℝ)) :
    content d (⋃ n, E n) ≤ ∑' n, content d (E n) := by
  let m : OuterMeasure (ι → ℝ) :=
    { measureOf := content d
      empty := nonpos_iff_eq_zero.1 ((content_le d (C := ∅) (by simp)).trans (by simp))
      mono := content_mono d
      iUnion_nat := fun s _ => content_iUnion_le d s }
  exact measure_iUnion_le (μ := m) E

/-- **Frostman's lemma** for analytic subsets of a finite power of the line. -/
theorem exists_frostman {A : Set (ι → ℝ)} (hA : AnalyticSet A) {d : ℝ} (hd : 0 < d)
    (h : ENNReal.ofReal d < dimH A) : ∃ K ⊆ A, IsCompact K ∧ ∃ μ : Measure (ι → ℝ),
      IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ q, μ (cset q) ≤ C * wt d q.1 := by
  classical
  obtain ⟨K, hKA, hK, hpos⟩ := exists_compact_content_pos (d := d) hA
    fun h0 => (dimH_le_of_content_eq_zero hd h0).not_gt h
  refine ⟨K, hKA, hK, ?_⟩
  set v : ℕ → (ι → ℤ) → ℝ≥0∞ := fun ℓ k => content d (K ∩ cset (ℓ, k)) with hv
  have hvle : ∀ ℓ k, v ℓ k ≤ wt d ℓ := fun ℓ k =>
    (content_mono d inter_subset_right).trans (content_cset_le d (ℓ, k))
  have hsub : ∀ ℓ k, v ℓ k ≤ kids v ℓ k := by
    intro ℓ k
    calc v ℓ k ≤ content d (⋃ k', if par k' = k then K ∩ cset (ℓ + 1, k') else ∅) := by
          refine content_mono d fun x hx => mem_iUnion.2 ⟨idx (ℓ + 1) x, ?_⟩
          rw [ite_eq_left (by rw [← idx_eq_par]; exact hx.2)]
          exact ⟨hx.1, rfl⟩
      _ ≤ _ := content_iUnion_le' d _
      _ = kids v ℓ k := by
          refine tsum_congr fun k' => ?_
          split_ifs
          · rfl
          · exact nonpos_iff_eq_zero.1 ((content_le d (C := ∅) (by simp)).trans (by simp))
  have hf : ∀ ℓ k, kids v ℓ k ≠ ∞ := by
    intro ℓ k
    have hfin : {k' : ι → ℤ | par k' = k}.Finite := by
      refine (Finite.pi fun i => finite_Icc (2 * k i) (2 * k i + 1)).subset fun k' hk' i _ => ?_
      rw [← show par k' = k from hk']
      constructor <;> simp only [par] <;> omega
    rw [kids, tsum_eq_sum (s := hfin.toFinset) (fun k' hk' => by
      split_ifs with h
      · exact absurd (hfin.mem_toFinset.2 h) hk'
      · rfl)]
    refine ENNReal.sum_ne_top.2 fun k' _ => ?_
    split_ifs
    · exact ne_top_of_le_ne_top (wt_ne_top d _) (hvle _ _)
    · simp
  obtain ⟨k₀, h0⟩ : ∃ k₀, v 0 k₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hpos (nonpos_iff_eq_zero.1 ?_)
    calc content d K ≤ content d (⋃ k, K ∩ cset (0, k)) :=
          content_mono d fun x hx => mem_iUnion.2 ⟨idx 0 x, hx, rfl⟩
      _ ≤ ∑' k, v 0 k := content_iUnion_le' d _
      _ = 0 := by simp [hcon]
  have ht : v 0 k₀ ≠ ∞ := ne_top_of_le_ne_top (wt_ne_top d _) (hvle _ _)
  set m := mass v k₀ with hm
  have hne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    exact hpos (nonpos_iff_eq_zero.1 ((content_le d (C := ∅) (by simp)).trans (by simp)))
  obtain ⟨x₀, hx₀⟩ := hne
  have hpt : ∀ ℓ k, ∃ x : K, v ℓ k ≠ 0 → (x : ι → ℝ) ∈ cset (ℓ, k) := by
    intro ℓ k
    by_cases h : (K ∩ cset (ℓ, k)).Nonempty
    · exact ⟨⟨h.some, h.some_mem.1⟩, fun _ => h.some_mem.2⟩
    · refine ⟨⟨x₀, hx₀⟩, fun h' => absurd ?_ h'⟩
      rw [hv]; simp only; rw [not_nonempty_iff_eq_empty.1 h]
      exact nonpos_iff_eq_zero.1 ((content_le d (C := ∅) (by simp)).trans (by simp))
  choose x hx using hpt
  have hmx : ∀ ℓ k, m ℓ k ≠ 0 → idx ℓ (x ℓ k : ι → ℝ) = k := by
    intro ℓ k h
    refine hx ℓ k fun h' => h (nonpos_iff_eq_zero.1 ?_)
    simpa [h'] using mass_le hsub h0 ht ℓ k
  let ρ : ℕ → Measure K := fun n => Measure.sum fun k => m n k • Measure.dirac (x n k)
  have hρ : ∀ n (S : Set K), MeasurableSet S → ρ n S = ∑' k, if x n k ∈ S then m n k else 0 := by
    intro n S hS
    rw [Measure.sum_apply _ hS]
    refine tsum_congr fun k => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS]
    by_cases h : x n k ∈ S <;> simp [h]
  have hprob : ∀ n, IsProbabilityMeasure (ρ n) := fun n =>
    ⟨by rw [hρ n _ MeasurableSet.univ]; simpa using mass_total hsub hf h0 ht n⟩
  let P : ℕ → ProbabilityMeasure K := fun n => ⟨ρ n, hprob n⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨μ, -, hμ⟩ := (isCompact_univ (X := ProbabilityMeasure K)).ultrafilter_le_nhds
    (Ultrafilter.map (fun n => P n) (hyperfilter ℕ)) (by simp)
  have hlim : Tendsto (fun n => P n) (hyperfilter ℕ) (𝓝 μ) :=
    hμ
  refine ⟨(μ : Measure K).map Subtype.val, ?_, ?_, 3 ^ Fintype.card ι / v 0 k₀, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  · rw [Measure.map_apply measurable_subtype_coe hK.measurableSet.compl]
    convert measure_empty (μ := (μ : Measure K)) using 2
    ext y; simp
  · exact ENNReal.div_ne_top (by simp) h0
  · rintro ⟨ℓ, k⟩
    set O : Set (ι → ℝ) := thickening ((2 ^ ℓ : ℝ)⁻¹) (cset (ℓ, k)) with hO
    have hOo : IsOpen O := isOpen_thickening
    have hopen : IsOpen ((↑) ⁻¹' O : Set K) := hOo.preimage continuous_subtype_val
    set N : Set (ι → ℤ) := {k' | (ℓ, k') ∈ nbr ℓ k} with hN
    have hbound : ∀ n ≥ ℓ, ρ n ((↑) ⁻¹' O) ≤ 3 ^ Fintype.card ι / v 0 k₀ * wt d ℓ := by
      intro n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      calc ρ (ℓ + j) ((↑) ⁻¹' O)
          = ∑' k'', if x (ℓ + j) k'' ∈ ((↑) ⁻¹' O : Set K) then m (ℓ + j) k'' else 0 :=
            hρ _ _ hopen.measurableSet
        _ ≤ ∑' k'', ∑' k' : N, if par^[j] k'' = (k' : ι → ℤ) then m (ℓ + j) k'' else 0 := by
            refine ENNReal.tsum_le_tsum fun k'' => ?_
            split_ifs with hxO
            swap
            · exact zero_le
            rcases eq_or_ne (m (ℓ + j) k'') 0 with hz | hz
            · rw [hz]; exact zero_le
            obtain ⟨y, hy, hdist⟩ := mem_thickening_iff.1 hxO
            have h1 : idx ℓ (x (ℓ + j) k'' : ι → ℝ) = par^[j] k'' := by
              rw [idx_eq_iterate ℓ j, hmx _ _ hz]
            have h2 : (ℓ, par^[j] k'') ∈ nbr ℓ k := by
              rw [← h1, ← show idx ℓ y = k from hy]
              refine mem_nbr fun i => ?_
              rw [abs_sub_comm]
              exact (dist_le_pi_dist _ y i).trans hdist.le
            refine le_trans (by simp) (ENNReal.le_tsum (⟨par^[j] k'', h2⟩ : N))
        _ = ∑' k' : N, m ℓ k' := by
            rw [ENNReal.tsum_comm]
            refine tsum_congr fun k' => ?_
            convert mass_iterate hsub hf h0 ht ℓ j k'
        _ ≤ ∑' k' : N, wt d ℓ * (v 0 k₀)⁻¹ := ENNReal.tsum_le_tsum fun k' =>
            (mass_le hsub h0 ht ℓ k').trans (by rw [div_eq_mul_inv]; gcongr; exact hvle _ _)
        _ = (∑' k' : N, wt d ℓ) * (v 0 k₀)⁻¹ := ENNReal.tsum_mul_right
        _ ≤ (3 ^ Fintype.card ι * wt d ℓ) * (v 0 k₀)⁻¹ := by
            gcongr
            refine le_trans ?_ (W_nbr_le d ℓ k)
            rw [W_eq_tsum]
            let g : N → nbr ℓ k := fun k' => ⟨(ℓ, k'), k'.2⟩
            have hg : Function.Injective g := fun a b hab => by
              have := congrArg (fun q : nbr ℓ k => q.1.2) hab
              exact Subtype.ext this
            exact ENNReal.tsum_comp_le_tsum_of_injective hg fun q => wt d q.1.1
        _ = _ := by rw [div_eq_mul_inv]; ring
    calc (μ : Measure K).map Subtype.val (cset (ℓ, k))
        ≤ (μ : Measure K).map Subtype.val O :=
          measure_mono (self_subset_thickening (by positivity) _)
      _ = (μ : Measure K) ((↑) ⁻¹' O) := Measure.map_apply measurable_subtype_coe hOo.measurableSet
      _ ≤ liminf (fun n => ρ n ((↑) ⁻¹' O)) (hyperfilter ℕ) :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
      _ ≤ limsup (fun n => ρ n ((↑) ⁻¹' O)) (hyperfilter ℕ) := liminf_le_limsup
      _ ≤ _ := by
          refine limsup_le_of_le (by isBoundedDefault) ?_
          filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ℓ)] with n hn using hbound n hn

end

end MauldinMatrixSubrings
