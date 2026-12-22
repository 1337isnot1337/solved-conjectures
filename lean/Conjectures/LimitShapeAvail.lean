import Conjectures.LimitShapeCert
import Conjectures.LimitShapeNorm
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Every admissible law has a certificate

At a large scale the shape theorem makes bad tiles unlikely. In each direction finitely many
paths have an expected minimal cost close to the time constant.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal

theorem coe_coe_nnrat (q : ℚ≥0) : ((q : ℝ≥0) : ℝ) = q := map_nnratCast NNReal.toRealHom q

theorem norm_toPlane_le (z : ℤ × ℤ) : ‖toPlane z‖ ≤ 2 * supNorm z := by
  have h1 : toPlane z = (z.1 : ℝ) • EuclideanSpace.single 0 1 + (z.2 : ℝ) •
      EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [toPlane]
  have h2 : |(z.1 : ℝ)| ≤ supNorm z := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast le_max_left _ _
  have h3 : |(z.2 : ℝ)| ≤ supNorm z := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast le_max_right _ _
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have h4 : ∀ i : Fin 2, ‖(EuclideanSpace.single i 1 : Plane)‖ = 1 := fun i => by simp
  rw [norm_smul, norm_smul, h4, h4, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem planeNorm_le (μ : PlaneNorm) (z : ℤ × ℤ) : μ.1 (toPlane z) ≤
    (μ.1 (EuclideanSpace.single 0 1) + μ.1 (EuclideanSpace.single 1 1)) * supNorm z := by
  have h1 : toPlane z = (z.1 : ℝ) • EuclideanSpace.single 0 1 + (z.2 : ℝ) •
      EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [toPlane]
  have h2 : |(z.1 : ℝ)| ≤ supNorm z := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast le_max_left _ _
  have h3 : |(z.2 : ℝ)| ≤ supNorm z := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast le_max_right _ _
  rw [h1]
  refine (map_add_le_add μ.1 _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul,
    mul_comm (μ.1 (EuclideanSpace.single 0 1)), mul_comm (μ.1 (EuclideanSpace.single 1 1))]
  gcongr

/-! ### The lower test -/

section Lower

variable {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- For almost every configuration, all passage times from the origin to a large box are close to
the norm on the scale of the box. -/
theorem ae_uniform {μ : PlaneNorm} (hμ : IsShapeNorm (law ν) μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂law ν, ∀ᶠ R : ℕ in atTop, ∀ y : ℤ × ℤ, supNorm y ≤ R →
      |(passageTime ω 0 y : ℝ) - μ.1 (toPlane y)| ≤ ε * R := by
  filter_upwards [hμ] with ω hω
  have h1 := hω.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
  rw [eventually_cofinite] at h1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y ∈ {y | ¬ |(passageTime ω 0 y : ℝ) - μ.1 (toPlane y)| / ‖toPlane y‖
      < ε / 2}, |(passageTime ω 0 y : ℝ) - μ.1 (toPlane y)| ≤ C := by
    obtain ⟨C, hC⟩ := (h1.image fun y => |(passageTime ω 0 y : ℝ) - μ.1 (toPlane y)|).bddAbove
    exact ⟨C, fun y hy => hC (Set.mem_image_of_mem _ hy)⟩
  have h2 : ∀ᶠ R : ℕ in atTop, C ≤ ε * R :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop C
  filter_upwards [h2] with R hR y hy
  by_cases hb : |(passageTime ω 0 y : ℝ) - μ.1 (toPlane y)| / ‖toPlane y‖ < ε / 2
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp only [passageTime_self, toPlane_zero, map_zero, NNReal.coe_zero, sub_self, abs_zero]
      positivity
    · rw [div_lt_iff₀ (norm_pos_iff.2 (toPlane_ne_zero hy0))] at hb
      have h3 := norm_toPlane_le y
      have h4 : (supNorm y : ℝ) ≤ R := by exact_mod_cast hy
      nlinarith
  · exact (hC y hb).trans hR

/-- **Availability of the lower test.** -/
theorem exists_low {μ : PlaneNorm} (hμ : IsShapeNorm (law ν) μ) {h : ℤ × ℤ → ℚ≥0} {a b : ℚ≥0}
    (hg : IsGauge h a b) (ha : 0 < a) {r : ℕ}
    (hle : ∀ z, (1 - (prec r : ℝ) / 8) * (h z : ℚ≥0) ≤ μ.1 (toPlane z)) :
    ∃ M m L : ℕ, 0 < M ∧ 0 < L ∧ b * (2 * M + 1) ^ 2 ≤ m * (prec r / 4) * a ∧
      lowProb ν (lowList h (shrink r) L M) < toE (((4 * (2 * (M : ℚ≥0) + 1) ^ 2)⁻¹) ^ m) := by
  set δ : ℝ := ((prec r : ℚ≥0) : ℝ) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact_mod_cast prec_pos r
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact_mod_cast prec_le_one r
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set K : ℝ := μ.1 (EuclideanSpace.single 0 1) + μ.1 (EuclideanSpace.single 1 1)
  have hK : 0 ≤ K := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  obtain ⟨M, hM⟩ := exists_nat_gt ((K + b) / (δ * a / 4))
  have hc : 0 < δ * a / 4 := by positivity
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  rw [div_lt_iff₀ hc] at hM
  have hM1 : 0 < M := by exact_mod_cast hM0
  obtain ⟨m, hm⟩ := exists_nat_ge (b * (2 * M + 1) ^ 2 / (prec r / 4 * a))
  have hpa : 0 < prec r / 4 * a := by have := prec_pos r; positivity
  rw [div_le_iff₀ hpa, ← mul_assoc] at hm
  set p := toE (((4 * (2 * (M : ℚ≥0) + 1) ^ 2)⁻¹) ^ m)
  have hp : 0 < p := by
    have : (0 : ℚ≥0) < ((4 * (2 * (M : ℚ≥0) + 1) ^ 2)⁻¹) ^ m := by positivity
    exact ENNReal.coe_pos.2 (NNRat.cast_pos.2 this)
  set ε : ℝ := δ * a / 16 with hε
  have hε0 : 0 < ε := by positivity
  have hae : ∀ᵐ ω ∂law ν, ∀ᶠ L : ℕ in atTop,
      (ω ∈ {ω | Low (castList (lowList h (shrink r) L M)) (coord ω)} ↔ ω ∈ (∅ : Set Config)) := by
    filter_upwards [ae_uniform hμ hε0] with ω hω
    have ht : Tendsto (fun L : ℕ => M * L) atTop atTop :=
      tendsto_atTop_mono (fun L => Nat.le_mul_of_pos_left L hM1) tendsto_id
    filter_upwards [ht.eventually hω, eventually_gt_atTop 0] with L hL hL0
    refine iff_of_false (fun hlow => ?_) (Set.notMem_empty _)
    obtain ⟨y, hy, hcost⟩ := low_castList_iff.1 hlow
    obtain ⟨x, l, hx, hv, he, rfl⟩ := mem_lowList hy
    simp only at hcost
    set y := pathEnd x l
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
    have hxn : supNorm x ≤ L := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] at h1 h2 h3 h4
      simp only [supNorm]; omega
    have hxML : supNorm x ≤ M * L := hxn.trans (Nat.le_mul_of_pos_left L hM1)
    have e1 := (abs_le.1 (hL x hxML)).2
    have e2 := (abs_le.1 (hL y he.le)).1
    push_cast at e1 e2
    have e3 : (passageTime ω 0 y : ℝ) ≤ passageTime ω 0 x + passageTime ω x y := by
      exact_mod_cast passageTime_triangle ω 0 x y
    have e4 : (passageTime ω x y : ℝ) ≤ (1 - δ / 2) * L * (h (tile L y) : ℚ≥0) := by
      have h1 := NNReal.coe_le_coe.2 ((passageTime_le_pathCost ω x l).trans hcost)
      refine h1.trans (le_of_eq ?_)
      have h2 : (((shrink r * L * h (tile L y) : ℚ≥0) : ℝ≥0) : ℝ) =
          ((shrink r : ℚ≥0) : ℝ) * L * (h (tile L y) : ℚ≥0) := by
        rw [coe_coe_nnrat]; push_cast; rfl
      rw [h2, cast_shrink]
    have e5 : (L : ℝ) * (h (tile L y) : ℚ≥0) ≤ (h y : ℚ≥0) + b * L := by
      have h1 := hg.add_le y (L • tile L y - y)
      rw [add_sub_cancel, hg.nsmul] at h1
      have h2 := hg.upper (L • tile L y - y)
      have h3 : supNorm (L • tile L y - y) ≤ L := by
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := inTile_tile hL0 y
        simp only [supNorm, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
        simp only [nsmul_eq_mul]
        omega
      have h4 : b * (supNorm (L • tile L y - y) : ℚ≥0) ≤ b * L := by gcongr
      exact_mod_cast h1.trans (add_le_add_right (h2.trans h4) _)
    have e6 : μ.1 (toPlane x) ≤ K * L := (planeNorm_le μ x).trans (by gcongr)
    have e7 := hle y
    have e8 : (a : ℝ) * (M * L) ≤ (h y : ℚ≥0) := by
      have h1 := hg.lower y
      rw [he] at h1
      exact_mod_cast h1
    have e9 : (1 - δ / 2) * (L * (h (tile L y) : ℚ≥0)) ≤ (1 - δ / 2) * ((h y : ℚ≥0) + b * L) := by
      gcongr
      linarith
    have e10 : (1 - δ / 2) * ((b : ℝ) * L) ≤ b * L := by
      have : (0 : ℝ) ≤ b * L := by positivity
      nlinarith
    have e11 : 3 * δ / 8 * (a * (M * L)) ≤ 3 * δ / 8 * (h y : ℚ≥0) := by gcongr
    have e12 : (K + b) * L < M * (δ * a / 4) * L := by gcongr
    rw [hε] at e1 e2
    linarith
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (L := atTop)
    (μ := law ν) MeasurableSet.empty (fun L => measurableSet_low (lowList h (shrink r) L M)) hae
  rw [measure_empty] at hlim
  obtain ⟨L, hL, hL0⟩ := ((hlim.eventually (gt_mem_nhds hp)).and (eventually_gt_atTop 0)).exists
  exact ⟨M, m, L, hM1, hL0, hm, hL⟩

end Lower

/-! ### The upper test -/

section Upper

variable {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]

theorem upCost_mono (ω : Config) {l₀ : List Step} {ls ls' : List (List Step)} (h : ls ⊆ ls') :
    (upCost l₀ ls').eval (coord ω) ≤ (upCost l₀ ls).eval (coord ω) := by
  induction ls with
  | nil => exact upCost_le_thick ω l₀ ls'
  | cons l ls ih =>
    exact le_min (upCost_le_path ω (h List.mem_cons_self))
      (ih fun x hx => h (List.mem_cons_of_mem _ hx))

/-- The first paths to a point in an enumeration of all lists of steps. -/
def pathsTo (z : ℤ × ℤ) (i : ℕ) : List (List Step) :=
  ((List.range i).filterMap fun n => Encodable.decode (α := List Step) n).filter
    fun l => decide (pathEnd 0 l = z)

theorem mem_pathsTo {z : ℤ × ℤ} {i : ℕ} {l : List Step} (h : l ∈ pathsTo z i) :
    pathEnd 0 l = z := of_decide_eq_true (List.mem_filter.1 h).2

theorem mem_pathsTo_of_lt {l : List Step} {i : ℕ} (h : Encodable.encode l < i) :
    l ∈ pathsTo (pathEnd 0 l) i :=
  List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨_, List.mem_range.2 h, Encodable.encodek l⟩, by simp⟩

theorem pathsTo_subset (z : ℤ × ℤ) {i i' : ℕ} (h : i ≤ i') : pathsTo z i ⊆ pathsTo z i' := by
  intro l hl
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hl
  obtain ⟨n, hn, h3⟩ := List.mem_filterMap.1 h1
  exact List.mem_filter.2 ⟨List.mem_filterMap.2
    ⟨n, List.mem_range.2 ((List.mem_range.1 hn).trans_le h), h3⟩, h2⟩

theorem tendsto_upCost (ω : Config) (l₀ : List Step) :
    Tendsto (fun i => (upCost l₀ (pathsTo (pathEnd 0 l₀) i)).eval (coord ω)) atTop
      (𝓝 (passageTime ω 0 (pathEnd 0 l₀))) := by
  refine tendsto_atTop_isGLB (fun i i' h => upCost_mono ω (pathsTo_subset _ h)) ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact passageTime_le_upCost ω fun l hl => mem_pathsTo hl
  · intro c hc
    have : Nonempty (grid.Walk 0 (pathEnd 0 l₀)) := nonempty_walk _ _
    refine le_ciInf fun p => ?_
    obtain ⟨l, h1, -, -, h2⟩ := exists_steps p
    refine (hc ⟨Encodable.encode l + 1, rfl⟩).trans ?_
    rw [← h2 ω]
    refine upCost_le_path ω ?_
    rw [← h1]
    exact mem_pathsTo_of_lt (Nat.lt_succ_self _)

theorem lintegral_thick_lt_top (hm : moment ν < ∞) (l : List Step) :
    ∫⁻ ω, (((thick 0 l).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ∂law ν < ∞ := by
  have h1 : ∫⁻ ω, (((thick 0 l).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂law ν < ∞ :=
    (moment_thick ν l 0).trans_lt (ENNReal.mul_lt_top (by finiteness)
      (ENNReal.mul_lt_top (by finiteness) hm))
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_)
    (show ∫⁻ ω, (1 + (((thick 0 l).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ^ 2) ∂law ν < ∞ by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h1⟩)
  rcases le_total (((thick 0 l).eval (coord ω) : ℝ≥0) : ℝ≥0∞) 1 with h | h
  · exact h.trans le_self_add
  · exact (le_self_pow₀ h two_ne_zero).trans le_add_self

/-- **Availability of the upper test.** -/
theorem exists_up {μ : PlaneNorm} (hμ : IsTimeConstant ν μ) {j : ℕ} (hm : moment ν ≤ j) (r : ℕ)
    {v : ℚ × ℚ} (hv : v ≠ 0)
    (hlt : μ.1 (WithLp.toLp 2 ![(v.1 : ℝ), (v.2 : ℝ)]) < 1 + (prec r : ℝ)) :
    ∃ w, ValidUp v w ∧ capMean ν (upEntry j r w).1 (upEntry j r w).2.1 +
      toE (upEntry j r w).2.2.1 < toE (upEntry j r w).2.2.2 := by
  have hm' : moment ν < ∞ := hm.trans_lt (ENNReal.natCast_lt_top j)
  set n₀ : ℕ := v.1.den * v.2.den with hn₀
  have hn₀0 : 0 < n₀ := Nat.mul_pos v.1.den_pos v.2.den_pos
  set z₀ : ℤ × ℤ := (v.1.num * v.2.den, v.2.num * v.1.den) with hz₀
  have h1 : (z₀.1 : ℚ) = n₀ * v.1 := by
    simp only [hz₀, hn₀]; push_cast
    nth_rewrite 3 [← Rat.num_div_den v.1]
    field_simp
  have h2 : (z₀.2 : ℚ) = n₀ * v.2 := by
    simp only [hz₀, hn₀]; push_cast
    nth_rewrite 3 [← Rat.num_div_den v.2]
    field_simp
  have hz0 : z₀ ≠ 0 := by
    intro h
    have hq : (n₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn₀0.ne'
    rw [h] at h1 h2
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero] at h1 h2
    exact hv (Prod.ext ((mul_eq_zero.1 h1.symm).resolve_left hq)
      ((mul_eq_zero.1 h2.symm).resolve_left hq))
  have hplane : toPlane z₀ = (n₀ : ℝ) • WithLp.toLp 2 ![(v.1 : ℝ), (v.2 : ℝ)] := by
    have e1 : (z₀.1 : ℝ) = n₀ * v.1 := by exact_mod_cast h1
    have e2 : (z₀.2 : ℝ) = n₀ * v.2 := by exact_mod_cast h2
    ext i
    fin_cases i <;> simp [toPlane, e1, e2]
  have hμz : μ.1 (toPlane z₀) < n₀ * (1 + (prec r : ℝ)) := by
    rw [hplane, map_smul_eq_mul, Real.norm_natCast]
    exact mul_lt_mul_of_pos_left hlt (Nat.cast_pos.2 hn₀0)
  rw [hμ.eq_iInf hm' hz0] at hμz
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hμz
  rw [div_lt_iff₀ (by positivity), integral_passageTime] at hk
  obtain ⟨l₀, hl₀⟩ := exists_pathEnd ((k + 1) • z₀)
  set n := (k + 1) * n₀ with hn
  have hn0 : 0 < n := by positivity
  have hfin : ∫⁻ ω, (passageTime ω 0 (pathEnd 0 l₀) : ℝ≥0∞) ∂law ν < ∞ :=
    (lintegral_mono fun ω => ENNReal.coe_le_coe.2 (passageTime_le_thick ω l₀ 0)).trans_lt
      (lintegral_thick_lt_top hm' l₀)
  have hT : ∫⁻ ω, (passageTime ω 0 (pathEnd 0 l₀) : ℝ≥0∞) ∂law ν < toE (n * (1 + prec r)) := by
    rw [← ENNReal.toReal_lt_toReal hfin.ne (toE_ne_top _), hl₀, toE_toReal]
    refine hk.trans_eq ?_
    rw [hn]; push_cast; ring
  have hlim : Tendsto (fun i => ∫⁻ ω,
      (((upCost l₀ (pathsTo (pathEnd 0 l₀) i)).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ∂law ν) atTop
      (𝓝 (∫⁻ ω, (passageTime ω 0 (pathEnd 0 l₀) : ℝ≥0∞) ∂law ν)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun i => (measurable_eval _).coe_nnreal_ennreal.aemeasurable)
      (ae_of_all _ fun ω i i' h => ENNReal.coe_le_coe.2 (upCost_mono ω (pathsTo_subset _ h)))
      (ne_top_of_le_ne_top (lintegral_thick_lt_top hm' l₀).ne
        (lintegral_mono fun ω => ENNReal.coe_le_coe.2 (upCost_le_thick ω l₀ _)))
      (ae_of_all _ fun ω => (ENNReal.continuous_coe.tendsto _).comp (tendsto_upCost ω l₀))
  obtain ⟨i, hi⟩ := (hlim.eventually (gt_mem_nhds hT)).exists
  set c : ℚ≥0 := (l₀.length : ℚ≥0) ^ 2 * (9 ^ 6 * j)
  have hA : Tendsto (fun A : ℕ => ∫⁻ ω,
      (((upCost l₀ (pathsTo (pathEnd 0 l₀) i)).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ∂law ν +
        toE (c / A)) atTop (𝓝 (∫⁻ ω,
      (((upCost l₀ (pathsTo (pathEnd 0 l₀) i)).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ∂law ν + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h3 : Tendsto (fun A : ℕ => (c : ℝ≥0) * ((A : ℝ≥0))⁻¹) atTop (𝓝 ((c : ℝ≥0) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rw [mul_zero] at h3
    refine ((ENNReal.continuous_coe.tendsto _).comp h3).congr fun A => ?_
    simp [toE, div_eq_mul_inv]
  rw [add_zero] at hA
  obtain ⟨A, hA1, hA0⟩ := ((hA.eventually (gt_mem_nhds hi)).and (eventually_gt_atTop 0)).exists
  refine ⟨(n, l₀, pathsTo (pathEnd 0 l₀) i, A), ⟨hn0, hA0, ?_, ?_, fun l hl => mem_pathsTo hl⟩, ?_⟩
  · simp only [hl₀, Prod.smul_fst, hn]
    rw [nsmul_eq_mul]; push_cast; rw [h1]; ring
  · simp only [hl₀, Prod.smul_snd, hn]
    rw [nsmul_eq_mul]; push_cast; rw [h2]; ring
  · refine lt_of_le_of_lt (add_le_add_left (lintegral_mono fun ω => ?_) _) hA1
    exact ENNReal.coe_le_coe.2 (min_le_left _ _)

end Upper

end LimitShapes
