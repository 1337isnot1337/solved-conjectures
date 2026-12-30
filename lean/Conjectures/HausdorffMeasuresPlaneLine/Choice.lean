import Conjectures.HausdorffMeasuresPlaneLine.Tree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The choices in one step of the construction

For all large orders there are balanced labellings, and preimages under the test maps are close to
unions of dyadic squares.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

/-- Balanced labellings exist for all large orders. -/
theorem eventually_balanced {F : Fam} {n : ℕ} {r e : ℝ} (hF : F.Valid n r) (he : 0 < e) :
    ∀ᶠ d in atTop, ∃ sh, Balanced F n d sh e := by
  classical
  have key : ∀ c ∈ cells n, ∀ᶠ d in atTop, ∃ s : ℕ → ℕ, ∀ p ≤ F.K, 0 < ar (F.piece n c p) →
      ∀ t < 2 ^ d, |∑ l ∈ Finset.range (2 ^ d),
        ar (cell (n + d) (child (2 ^ d) c ((t + s l) % 2 ^ d) l) ∩ F.piece n c p) -
          ar (F.piece n c p) / 2 ^ d| ≤ e * (ar (F.piece n c p) / 2 ^ d) := by
    intro c hc
    let J := (Finset.range (F.K + 1)).filter fun p => 0 < ar (F.piece n c p)
    have hlim : Tendsto (fun d : ℕ => ∑ p ∈ J, 2 * ((2 : ℝ) ^ d *
        Real.exp (-(2 * e ^ 2 * ar (F.piece n c p) ^ 2 * 16 ^ n) * 2 ^ d))) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ p ∈ J, 2 * 0 by simp]
      refine tendsto_finsetSum _ fun p hp => ?_
      have hpos := (Finset.mem_filter.1 hp).2
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1
        (2 * e ^ 2 * ar (F.piece n c p) ^ 2 * 16 ^ n) (by positivity)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num))
      simp only [Function.comp_def, Real.rpow_one] at h1
      exact h1.const_mul 2
    filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with d hd
    have hb0 : (0 : ℝ) < 2 ^ d := by positivity
    obtain ⟨s, hs⟩ := exists_shift J (b := 2 ^ d) (Nat.two_pow_pos d) (M := (1 / 4) ^ (n + d))
      (by positivity) (fun p k l => ar (cell (n + d) (child (2 ^ d) c k l) ∩ F.piece n c p))
      (fun p _ k l => ⟨ar_nonneg _, (ar_mono inter_subset_left (volume_cell_ne_top _ _)).trans_eq
        (ar_cell _ _)⟩) (fun p => e * (ar (F.piece n c p) / 2 ^ d))
      (fun p _ => mul_nonneg he.le (div_nonneg (ar_nonneg _) hb0.le)) (by
        refine lt_of_le_of_lt (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) hd
        push_cast
        rw [mul_assoc]
        congr 4
        have h16 : (16 : ℝ) ^ d = 2 ^ d * 2 ^ d * (2 ^ d * 2 ^ d) := by
          rw [← mul_pow, ← mul_pow]; norm_num
        have h4 : ((1 / 4 : ℝ) ^ (n + d)) ^ 2 = 1 / (16 ^ n * 16 ^ d) := by
          rw [← pow_mul, mul_comm, pow_mul, pow_add]; norm_num [div_pow, mul_comm]
        rw [h4, h16]
        field_simp)
    refine ⟨s, fun p hp hpos t ht => ?_⟩
    have h1 := hs p (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpos⟩) t ht
    have h2 : ∑ k ∈ Finset.range (2 ^ d), ∑ l ∈ Finset.range (2 ^ d),
        ar (cell (n + d) (child (2 ^ d) c k l) ∩ F.piece n c p) = ar (F.piece n c p) := by
      rw [← sum_children hc (fun c' => ar (cell (n + d) c' ∩ F.piece n c p)) fun c' _ h => by
        rw [(h.mono_right (Fam.piece_subset c p)).inter_eq]; simp [ar],
        sum_ar_cell (hF.measurableSet_piece hp),
        inter_eq_right.2 ((Fam.piece_subset c p).trans (cell_subset_unitSq hc))]
    simp only [h2] at h1
    push_cast at h1
    exact h1
  have h2 := (Finset.eventually_all (cells n)).2 key
  filter_upwards [h2] with d hd
  choose! sh hsh using hd
  refine ⟨sh, fun st hst t ht => ?_⟩
  have h3 := abs_le.1 (hsh st.1 hst.1 st.2 hst.2.1 hst.2.2 t ht)
  simp only [rowSum, Fam.pc]
  constructor <;> linarith [h3.1, h3.2]

/-- The pieces are eventually almost unions of dyadic squares. -/
theorem eventually_split {F : Fam} {n : ℕ} {r e : ℝ} (hF : F.Valid n r) (he : 0 < e) :
    ∀ᶠ N in atTop, ∑ st ∈ cells n ×ˢ Finset.range (F.K + 1), defect N (F.pc n st) ≤ e := by
  have h1 : Tendsto (fun N => ∑ st ∈ cells n ×ˢ Finset.range (F.K + 1), defect N (F.pc n st)) atTop
      (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ st ∈ cells n ×ˢ Finset.range (F.K + 1), 0 by simp]
    exact tendsto_finsetSum _ fun st hst => tendsto_defect (hF.measurableSet_piece
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hst).2)))
  exact (h1.eventually (gt_mem_nhds he)).mono fun N h => h.le

/-- A subset of the unit square differs from a union of dyadic squares by a set of area
`defect n A`. -/
theorem exists_union (n : ℕ) {A : Set ℂ} (hA : MeasurableSet A) (hAX : A ⊆ unitSq) :
    ∃ J ⊆ cells n, ar ((A \ ⋃ c ∈ J, cell n c) ∪ ((⋃ c ∈ J, cell n c) \ A)) ≤ defect n A := by
  classical
  let J := (cells n).filter fun c => ar (cell n c \ A) ≤ ar (cell n c ∩ A)
  refine ⟨J, Finset.filter_subset _ _, ?_⟩
  set W : Set ℂ := ⋃ c ∈ J, cell n c
  have hW : MeasurableSet W := Finset.measurableSet_biUnion _ fun c _ => measurableSet_cell n c
  have hWX : W ⊆ unitSq :=
    iUnion₂_subset fun c hc => cell_subset_unitSq (Finset.filter_subset _ _ hc)
  have hB : MeasurableSet ((A \ W) ∪ (W \ A)) := (hA.diff hW).union (hW.diff hA)
  have hBX : (A \ W) ∪ (W \ A) ⊆ unitSq :=
    union_subset (sdiff_subset.trans hAX) (sdiff_subset.trans hWX)
  have h1 := sum_ar_cell hB n
  rw [inter_eq_right.2 hBX] at h1
  rw [← h1, defect]
  refine Finset.sum_le_sum fun c hc => ?_
  have hf := volume_cell_ne_top n c
  by_cases hcJ : c ∈ J
  · have hcW : cell n c ⊆ W := fun x hx => mem_iUnion₂.2 ⟨c, hcJ, hx⟩
    rw [min_eq_right (Finset.mem_filter.1 hcJ).2]
    refine ar_mono ?_ (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))
    rintro x ⟨hx, h | h⟩
    · exact absurd (hcW hx) h.2
    · exact ⟨hx, h.2⟩
  · have hcW : Disjoint (cell n c) W := by
      refine Set.disjoint_left.2 fun x hx hxW => ?_
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hxW
      by_cases h : c = d
      · exact hcJ (h ▸ hd)
      · exact Set.disjoint_left.1 (cell_disjoint h) hx hxd
    have h2 : ar (cell n c ∩ A) ≤ ar (cell n c \ A) := by
      by_contra h
      exact hcJ (Finset.mem_filter.2 ⟨hc, (not_le.1 h).le⟩)
    rw [min_eq_left h2]
    refine ar_mono ?_ (ne_top_of_le_ne_top hf (measure_mono inter_subset_left))
    rintro x ⟨hx, h | h⟩
    · exact ⟨hx, h.1⟩
    · exact absurd h.1 (Set.disjoint_left.1 hcW hx)

/-- Preimages under a test map are close to unions of dyadic squares of a large order. -/
theorem eventually_approx (τ : Test) {h e : ℝ} (hh : 0 < h) (he : 0 < e) :
    ∀ᶠ N in atTop, ∃ B, MeasurableSet B ∧ ar (unitSq ∩ B) ≤ e ∧
      ∀ V : Set ℂ, ∃ J ⊆ cells N, τ.f ⁻¹' V ∩ τ.Y ⊆ (⋃ c ∈ J, cell N c) ∪ B ∧
        ∀ x ∈ ⋃ c ∈ J, cell N c, x ∈ B ∨ (x ∈ τ.Y ∧ ∃ v ∈ V, dist (τ.f x) v ≤ h) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Finset ℂ, Metric.closedBall (0 : ℂ) τ.R ⊆ ⋃ y ∈ t, Metric.ball y (h / 2) := by
    obtain ⟨t, -, ht, h1⟩ := (isCompact_closedBall (0 : ℂ) τ.R).finite_cover_balls (half_pos hh)
    exact ⟨ht.toFinset, by simpa using h1⟩
  let A : ℂ → Set ℂ := fun y => τ.f ⁻¹' Metric.ball y (h / 2) ∩ τ.Y
  have hA : ∀ y, MeasurableSet (A y) := fun y =>
    (τ.meas_f Metric.isOpen_ball.measurableSet).inter τ.meas_Y
  have hAX : ∀ y, A y ⊆ unitSq := fun y => inter_subset_right.trans τ.sub
  have h1 : Tendsto (fun N => ∑ y ∈ t, defect N (A y)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ y ∈ t, 0 by simp]
    exact tendsto_finsetSum _ fun y _ => tendsto_defect (hA y)
  filter_upwards [h1.eventually (gt_mem_nhds he)] with N hN
  choose J hJ hJa using fun y => exists_union N (hA y) (hAX y)
  let W : ℂ → Set ℂ := fun y => ⋃ c ∈ J y, cell N c
  have hW : ∀ y, MeasurableSet (W y) := fun y =>
    Finset.measurableSet_biUnion _ fun c _ => measurableSet_cell N c
  let B : ℂ → Set ℂ := fun y => (A y \ W y) ∪ (W y \ A y)
  have hWX : ∀ y, W y ⊆ unitSq := fun y => iUnion₂_subset fun c hc => cell_subset_unitSq (hJ y hc)
  have hBX : ∀ y, B y ⊆ unitSq := fun y =>
    union_subset (sdiff_subset.trans (hAX y)) (sdiff_subset.trans (hWX y))
  refine ⟨⋃ y ∈ t, B y, Finset.measurableSet_biUnion _ fun y _ =>
    ((hA y).diff (hW y)).union ((hW y).diff (hA y)), ?_, fun V => ?_⟩
  · refine (ar_mono inter_subset_right ?_).trans ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun y _ => hJa y).trans hN.le))
    exact ne_top_of_le_ne_top volume_unitSq_ne_top (measure_mono (iUnion₂_subset fun y _ => hBX y))
  · let Q := t.filter fun y => (Metric.ball y (h / 2) ∩ V).Nonempty
    refine ⟨Q.biUnion J, Finset.biUnion_subset.2 fun y _ => hJ y, ?_, ?_⟩
    · rintro x ⟨hxV, hxY⟩
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 (τ.bound x hxY)))
      have hyQ : y ∈ Q := Finset.mem_filter.2 ⟨hy, _, hxy, hxV⟩
      by_cases hxW : x ∈ W y
      · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxW
        exact Or.inl (mem_iUnion₂.2 ⟨c, Finset.mem_biUnion.2 ⟨y, hyQ, hc⟩, hxc⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨y, hy, Or.inl ⟨⟨hxy, hxY⟩, hxW⟩⟩)
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
      obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨hyt, v, hvy, hvV⟩ := Finset.mem_filter.1 hy
      have hxW : x ∈ W y := mem_iUnion₂.2 ⟨c, hcy, hxc⟩
      by_cases hxA : x ∈ A y
      · refine Or.inr ⟨hxA.2, v, hvV, ?_⟩
        have h2 := Metric.mem_ball.1 hxA.1
        have h3 := Metric.mem_ball.1 hvy
        linarith [dist_triangle_right (τ.f x) v y]
      · exact Or.inl (mem_iUnion₂.2 ⟨y, hyt, Or.inr ⟨hxW, hxA⟩⟩)

end HausdorffMeasuresPlaneLine
