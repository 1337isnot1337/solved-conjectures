import Conjectures.SphereFiveInterval
import Conjectures.SphereFiveHopf
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A two-sphere of measurable chromatic number five

Join two points of the round two-sphere of radius `r` when their distance is one. For all radii
in an interval that ends at `1/√3` the least number of colours with measurable classes is five.
At every radius at least `1/√3` other than `1/√2`, four measurable classes leave a set of positive
area uncovered.
-/

open MeasureTheory Set Topology Filter Metric
open scoped Quaternion

namespace SphereFive

/-- Surface area on the sphere of radius `r` about the origin. -/
noncomputable def area (r : ℝ) : Measure E3 :=
  ENNReal.ofReal (r^2) •
    (volume : Measure E3).toSphere.map fun x : sphere (0:E3) 1 => r • (x : E3)

/-- No two points of the set are a unit apart. -/
def UnitFree (A : Set E3) : Prop := ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1

/-- The sphere of radius `r` has a colouring with `k` colours in which points a unit apart
get different colours and each colour class is measurable for the completed surface area. -/
def MeasColourable (r : ℝ) (k : ℕ) : Prop :=
  ∃ c : E3 → Fin k, (∀ i, NullMeasurableSet {x | x ∈ sphere (0:E3) r ∧ c x = i} (area r)) ∧
    ∀ x ∈ sphere (0:E3) r, ∀ y ∈ sphere (0:E3) r, dist x y = 1 → c x ≠ c y

/-- The measurable chromatic number of the sphere of radius `r` for unit distance. -/
noncomputable def measChromatic (r : ℝ) : ℕ := sInf {k | MeasColourable r k}

theorem dist_sphere {r : ℝ} (hr : 0 < r) {p q : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    dist (r • p) (r • q) = 1 ↔ inner ℝ p q = 1-1/(2*r^2) := by
  have h1 : dist (r • p) (r • q)^2 = r^2*(2-2*inner ℝ p q) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, mul_pow, Real.norm_of_nonneg hr.le, norm_sub_sq_real,
      hp, hq]
    ring
  have h2 : dist (r • p) (r • q) = 1 ↔ dist (r • p) (r • q)^2 = 1 := by
    rw [pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero]
  rw [h2, h1]
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

theorem smul_mem {r : ℝ} (hr : 0 < r) (x : sphere (0:E3) 1) : r • (x:E3) ∈ sphere (0:E3) r := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le]
  simp

/-- The surface area is the classical one. -/
theorem area_sphere {r : ℝ} (hr : 0 < r) :
    area r (sphere 0 r) = ENNReal.ofReal (4*Real.pi*r^2) := by
  have hφ : Measurable fun x : sphere (0:E3) 1 => r • (x:E3) :=
    measurable_subtype_coe.const_smul r
  have e : (fun x : sphere (0:E3) 1 => r • (x:E3)) ⁻¹' sphere (0:E3) r = univ :=
    eq_univ_of_forall fun x => smul_mem hr x
  rw [area, Measure.smul_apply, smul_eq_mul, Measure.map_apply hφ isClosed_sphere.measurableSet, e,
    Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three,
    show ((3:ℕ):ENNReal) = ENNReal.ofReal 3 by simp, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Four classes that cover almost all of the sphere lift to the quaternions. -/
theorem lift_colouring {r m : ℝ} (hr : 0 < r) (hmr : m^2*(4*r^2-1) = 1) {A : Fin 4 → Set E3}
    (hA : ∀ i, NullMeasurableSet (A i) (area r)) (hu : ∀ i, UnitFree (A i))
    (hcov : area r (sphere 0 r \ ⋃ i, A i) = 0) : ∃ A' : Fin 4 → Set ℍ[ℝ], Col m A' := by
  choose U hUA hUm hUe using fun i => (hA i).exists_measurable_subset_ae_eq
  have hcov2 : area r (sphere 0 r \ ⋃ i, U i) = 0 := by
    have h1 : area r (⋃ i, A i \ U i) = 0 :=
      measure_iUnion_null fun i => ae_le_set.mp (hUe i).symm.le
    refine measure_mono_null ?_ (measure_union_null hcov h1)
    rintro x ⟨hx, hx2⟩
    by_cases h : x ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i, hi, fun h3 => hx2 (mem_iUnion.mpr ⟨i, h3⟩)⟩)
    · exact Or.inl ⟨hx, h⟩
  have hφ : Measurable fun x : sphere (0:E3) 1 => r • (x:E3) :=
    measurable_subtype_coe.const_smul r
  let N : Set (sphere (0:E3) 1) := {x | r • (x:E3) ∉ ⋃ i, U i}
  have hN : (volume : Measure E3).toSphere N = 0 := by
    have hM : MeasurableSet (sphere (0:E3) r \ ⋃ i, U i) :=
      isClosed_sphere.measurableSet.diff (MeasurableSet.iUnion hUm)
    rw [area, Measure.smul_apply, smul_eq_mul, mul_eq_zero, Measure.map_apply hφ hM] at hcov2
    refine measure_mono_null (fun x hx => ?_) (hcov2.resolve_left ?_)
    · exact ⟨smul_mem hr x, hx⟩
    · rw [ENNReal.ofReal_eq_zero, not_le]; positivity
  have hnull := lift_null hN
  let D' : Fin 4 → Set E3 := fun i => U i \ ⋃ j : {j // j < i}, U j
  have Dm (i : Fin 4) : MeasurableSet (D' i) :=
    (hUm i).diff (MeasurableSet.iUnion fun j : {j // j < i} => hUm j)
  let A' : Fin 4 → Set ℍ[ℝ] := fun i => {g | g ≠ 0 ∧ r • pt g ∈ D' i}
  refine ⟨A', fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i g hg h hh hf => ?_, ?_⟩
  · exact (measurableSet_singleton (0:ℍ[ℝ])).compl.inter ((measurable_pt.const_smul r) (Dm i))
  · rintro g ⟨h0, hg⟩ z hz
    exact ⟨mul_ne_zero h0 (coe_ne hz), by rw [pt_mul g hz]; exact hg⟩
  · have key {i j : Fin 4} (hij : i < j) : Disjoint (A' i) (A' j) :=
      disjoint_left.mpr fun g h1 h2 => h2.2.2 (mem_iUnion.mpr ⟨⟨i, hij⟩, h1.2.1⟩)
    rcases lt_or_gt_of_ne hij with h | h
    · exact key h
    · exact (key h).symm
  · refine hu i _ (hUA i hg.2.1) _ (hUA i hh.2.1)
      ((dist_sphere hr (norm_pt hg.1) (norm_pt hh.1)).mpr ?_)
    rw [pt_dot hg.1 hh.1 hf]
    have p : (1:ℝ)+m^2 ≠ 0 := by positivity
    field_simp
    linear_combination (-1:ℝ)*hmr
  · refine measure_mono_null (fun g hg => ?_) (measure_union_null hnull (measure_singleton 0))
    by_cases h0 : g = 0
    · exact Or.inr h0
    refine Or.inl ⟨⟨pt g, mem_sphere_zero_iff_norm.mpr (norm_pt h0)⟩, fun h1 => hg ?_, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp h1
    obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min {i | r • pt g ∈ U i} ⟨i, hi⟩
    refine mem_iUnion.mpr ⟨j, h0, hj, fun h2 => ?_⟩
    obtain ⟨⟨k, hk⟩, h3⟩ := mem_iUnion.mp h2
    exact hmin k h3 hk

theorem root_three : (√3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)

theorem four_r {r : ℝ} (h : 1/√3 ≤ r) : 1/3 ≤ 4*r^2-1 := by
  have p : (0:ℝ) < 1/√3 := by positivity
  have h1 : (1/√3)^2 ≤ r^2 := pow_le_pow_left₀ p.le h 2
  rw [div_pow, root_three] at h1
  linarith

/-- At every radius at least `1/√3`, other than `1/√2`, four measurable sets without unit
distances leave a set of positive area uncovered. -/
theorem four_leave_area {r : ℝ} (h1 : 1/√3 ≤ r) (h2 : r ≠ 1/√2) {A : Fin 4 → Set E3}
    (hA : ∀ i, NullMeasurableSet (A i) (area r)) (hu : ∀ i, UnitFree (A i)) :
    0 < area r (sphere 0 r \ ⋃ i, A i) := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  have q := four_r h1
  have q0 : 0 < 4*r^2-1 := by linarith
  let m := √(1/(4*r^2-1))
  have hm : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have hm2 : m^2 = 1/(4*r^2-1) := Real.sq_sqrt (by positivity)
  refine pos_iff_ne_zero.mpr fun h => ?_
  obtain ⟨A', hc⟩ := lift_colouring (m := m) hr (by rw [hm2]; field_simp) hA hu h
  refine no_four hc hm ?_ fun h3 => h2 ?_
  · rw [hm2, div_le_iff₀ q0]; linarith
  · rw [h3, one_pow, eq_div_iff q0.ne'] at hm2
    have h4 : r^2 = (1/√2)^2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; linarith
    exact (pow_left_inj₀ hr.le (by positivity) two_ne_zero).mp h4

/-- The same just below `1/√3`. -/
theorem four_leave_area_near : ∃ ε > 0, ∀ r : ℝ, 1/√3-ε < r → r ≤ 1/√3 →
    ∀ A : Fin 4 → Set E3, (∀ i, NullMeasurableSet (A i) (area r)) → (∀ i, UnitFree (A i)) →
      0 < area r (sphere 0 r \ ⋃ i, A i) := by
  obtain ⟨ε, hε, h⟩ := interval
  have p : (0:ℝ) < 1/√3 := by positivity
  have e : √(1/(4*(1/√3)^2-1)) = √3 := by
    rw [div_pow, root_three]; norm_num
  have hc : ContinuousAt (fun r : ℝ => √(1/(4*r^2-1))) (1/√3) := by
    refine Real.continuous_sqrt.continuousAt.comp (ContinuousAt.div continuousAt_const
      (by fun_prop) ?_)
    rw [div_pow, root_three]; norm_num
  have ev : ∀ᶠ r in 𝓝 (1/√3:ℝ), √(1/(4*r^2-1)) < √3+ε ∧ 1/2 < r := by
    refine (hc.eventually_lt_const ?_).and (lt_mem_nhds ?_)
    · simp only; rw [e]; linarith
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [root_three, Real.sqrt_nonneg 3]
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ, hδ, fun r h1 h2 A hA hu => ?_⟩
  obtain ⟨h3, h4⟩ := hb (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hr : 0 < r := by linarith
  have q0 : 0 < 4*r^2-1 := by nlinarith
  have q1 : 4*r^2-1 ≤ 1/3 := by
    have h5 : r^2 ≤ (1/√3)^2 := pow_le_pow_left₀ hr.le h2 2
    rw [div_pow, root_three] at h5
    linarith
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨A', hc⟩ := lift_colouring (m := √(1/(4*r^2-1))) hr
    (by rw [Real.sq_sqrt (by positivity)]; field_simp) hA hu h0
  refine h _ (Real.sqrt_le_sqrt ?_) h3 A' hc
  rw [le_div_iff₀ q0]; linarith

/-- Five Borel colours suffice at every radius up to `1/√3`. -/
theorem five_suffice {r : ℝ} (hr : 0 < r) (h : r ≤ 1/√3) : ∃ c : E3 → Fin 5, Measurable c ∧
    ∀ x ∈ sphere (0:E3) r, ∀ y ∈ sphere (0:E3) r, dist x y = 1 → c x ≠ c y := by
  classical
  let c : E3 → Fin 5 := fun x =>
    if r⁻¹ • x ∈ cls 4 then 4 else if r⁻¹ • x ∈ cls 3 then 3 else
      if r⁻¹ • x ∈ cls 2 then 2 else if r⁻¹ • x ∈ cls 1 then 1 else 0
  have hms (i : Fin 5) : MeasurableSet {x : E3 | r⁻¹ • x ∈ cls i} :=
    (measurable_const_smul r⁻¹) (cls_meas i)
  have norm3 (p : E3) (hp : ‖p‖ = 1) : p 0^2+p 1^2+p 2^2 = 1 := by
    have h := real_inner_self_eq_norm_sq p
    rw [dot3, hp] at h; linarith
  have unit {x : E3} (hx : x ∈ sphere (0:E3) r) : ‖r⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hx,
      inv_mul_cancel₀ hr.ne']
  have hcl {x : E3} (hx : x ∈ sphere (0:E3) r) : r⁻¹ • x ∈ cls (c x) := by
    obtain ⟨i, hi⟩ := cls_cover (norm3 _ (unit hx))
    simp only [c]
    split_ifs with a b d e
    · exact a
    · exact b
    · exact d
    · exact e
    · fin_cases i
      · exact hi
      · exact absurd hi e
      · exact absurd hi d
      · exact absurd hi b
      · exact absurd hi a
  refine ⟨c, ?_, fun x hx y hy hd he => ?_⟩
  · exact Measurable.ite (hms 4) measurable_const (Measurable.ite (hms 3) measurable_const
      (Measurable.ite (hms 2) measurable_const (Measurable.ite (hms 1) measurable_const
        measurable_const)))
  · have h1 := hcl hx
    rw [he] at h1
    have h2 := cls_dot (norm3 _ (unit hx)) (norm3 _ (unit hy)) h1 (hcl hy)
    rw [← dot3] at h2
    have h3 := (dist_sphere hr (unit hx) (unit hy)).mp (by
      rwa [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne'])
    rw [h3] at h2
    have h5 : r^2 ≤ (1/√3)^2 := pow_le_pow_left₀ hr.le h 2
    rw [div_pow, root_three] at h5
    have h6 : 3/2 ≤ 1/(2*r^2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

theorem colourable_five {r : ℝ} (hr : 0 < r) (h : r ≤ 1/√3) : MeasColourable r 5 := by
  obtain ⟨c, hc, h1⟩ := five_suffice hr h
  exact ⟨c, fun i => (isClosed_sphere.measurableSet.inter
    (hc (measurableSet_singleton i))).nullMeasurableSet, h1⟩

/-- If four classes always leave positive area, every measurable colouring has five colours. -/
theorem five_le {r : ℝ} (h : ∀ A : Fin 4 → Set E3, (∀ i, NullMeasurableSet (A i) (area r)) →
    (∀ i, UnitFree (A i)) → 0 < area r (sphere 0 r \ ⋃ i, A i)) {k : ℕ}
    (hk : MeasColourable r k) : 5 ≤ k := by
  by_contra hcon
  obtain ⟨c, h1, h2⟩ := hk
  let A : Fin 4 → Set E3 := fun i => {x | x ∈ sphere (0:E3) r ∧ (c x : ℕ) = i}
  have hA (i : Fin 4) : NullMeasurableSet (A i) (area r) := by
    by_cases hi : (i:ℕ) < k
    · have : A i = {x | x ∈ sphere (0:E3) r ∧ c x = ⟨i, hi⟩} := by
        ext x; simp only [A, mem_ofPred_eq, Fin.ext_iff]
      rw [this]; exact h1 _
    · have : A i = ∅ := by
        ext x
        refine ⟨fun hx => hi ?_, fun hx => hx.elim⟩
        rw [← hx.2]; exact (c x).2
      rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  have hu (i : Fin 4) : UnitFree (A i) := fun x hx y hy hd =>
    h2 x hx.1 y hy.1 hd (Fin.ext (hx.2.trans hy.2.symm))
  have h3 := h A hA hu
  have h4 : sphere (0:E3) r \ ⋃ i, A i = ∅ := by
    rw [sdiff_eq_empty]
    intro x hx
    have := (c x).2
    exact mem_iUnion.mpr ⟨⟨c x, by omega⟩, hx, rfl⟩
  rw [h4, measure_empty] at h3
  exact lt_irrefl _ h3

/-- For every radius in an interval that ends at `1/√3`, the measurable chromatic number of the
two-sphere for unit distance is five. This answers Malen's question. -/
theorem measChromatic_eq_five : ∃ ε > 0, ∀ r : ℝ, 1/√3-ε < r → r ≤ 1/√3 →
    IsLeast {k | MeasColourable r k} 5 ∧ measChromatic r = 5 := by
  obtain ⟨ε, hε, h⟩ := four_leave_area_near
  have p : (0:ℝ) < 1/√3 := by positivity
  refine ⟨min ε (1/√3), lt_min hε p, fun r h1 h2 => ?_⟩
  have hr : 0 < r := by linarith [min_le_right ε (1/√3)]
  have key : IsLeast {k | MeasColourable r k} 5 :=
    ⟨colourable_five hr h2, fun k hk => five_le (h r (by linarith [min_le_left ε (1/√3)]) h2) hk⟩
  exact ⟨key, key.csInf_eq⟩

end SphereFive
