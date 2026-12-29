import Conjectures.NormalityBeyondPisot.GridLaw
import Conjectures.NormalityBeyondPisot.SceneryFlow
import Conjectures.NormalityBeyondPisot.GreedyLaw

/-!
# Conditional laws on the grid as restricted sceneries

The conditional law of the greedy remainder on a randomly placed grid is the scenery at the point,
restricted to the image of the cell and moved to the unit interval. Revealing one more digit
restricts it to a one-digit interval and applies the greedy map.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

section cylinder

variable {b : ℝ} (hb : 1 < b)
include hb

/-- The image of a greedy cylinder is a half-open interval that contains the remainder. -/
lemma image_cyl (m : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    (greedy b)^[m] '' cyl b (digs b m y) = Ico 0 (imageLength b m y) ∧
      (greedy b)^[m] y ∈ Ico 0 (imageLength b m y) ∧ imageLength b m y ≤ 1 := by
  obtain ⟨l, p, h⟩ := exists_at hb m hy
  rw [h.imageLength_eq hb hy, h.image hb hy]
  exact ⟨rfl, ⟨(iterate_greedy_mem b ⟨hy.1, hy.2.le⟩ m).1, h.2.2.1⟩, (iterate_greedy_mem b one_mem l).2⟩

/-- The cylinder in the coordinate of the remainder. -/
lemma mem_cylinder_iff (m : ℕ) {y z : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    (z ∈ Ico (0 : ℝ) 1 ∧ digs b m z = digs b m y) ↔
      (greedy b)^[m] y + b ^ m * (z - y) ∈ Ico 0 (imageLength b m y) := by
  have hbm : b ^ m ≠ 0 := by positivity
  constructor
  · rintro ⟨hz, hd⟩
    rw [← iterate_sub hb hz.1 hy.1 hd, add_sub_cancel, ← (image_cyl hb m hy).1]
    exact ⟨z, ⟨hz, by rw [length_digs]; exact hd⟩, rfl⟩
  · intro h
    rw [← (image_cyl hb m hy).1] at h
    obtain ⟨z', ⟨hz', hd⟩, he⟩ := h
    rw [length_digs] at hd
    have h1 := iterate_sub hb hz'.1 hy.1 hd
    have h2 : b ^ m * (z' - y) = b ^ m * (z - y) := by rw [← h1, he]; ring
    have h3 : z' = z := by linarith [mul_left_cancel₀ hbm h2]
    exact h3 ▸ ⟨hz', hd⟩

end cylinder

variable {α β b : ℝ} {μ : Measure ℝ}

/-- The logarithmic time of the depth-`k` cell. -/
noncomputable def cellTime (b : ℝ) (k : ℕ) (t : ℝ) : ℝ := (k - t) * log b

lemma exp_cellTime (hb : 0 < b) (k : ℕ) (t : ℝ) : exp (cellTime b k t) = b ^ k * b ^ (-t) := by
  rw [cellTime, ← rpow_natCast, ← rpow_add hb, rpow_def_of_pos hb]; congr 1; ring

/-- The conditional law of the `k`-th remainder on the grid. -/
noncomputable def gridCond (b : ℝ) (μ : Measure ℝ) (k : ℕ) (ω : Grid α β) : Law :=
  fibreLaw μ (gridRegion b) (fun r => digs b k (gridCoord b r)) (fun r => (greedy b)^[k] (gridCoord b r))
    (gridVars b ω)

/-- The points in the cell of the sampled point. -/
def cell' (b : ℝ) (k : ℕ) (ω : Grid α β) : Set ℝ :=
  sameFibre (gridRegion b) (fun r => digs b k (gridCoord b r)) (gridVars b ω)

lemma measurableSet_cell' (k : ℕ) (ω : Grid α β) : MeasurableSet (cell' b k ω) := by
  have h : Measurable fun x : ℝ => gridCoord b ((gridVars b ω).1, x) :=
    measurable_gridCoord.comp (by fun_prop)
  exact (h measurableSet_Ico).inter (h (measurableSet_digs b k {w | w = digs b k (gridCoord b (gridVars b ω))}))

lemma gy_mem (ω : Grid α β) : gy ω ∈ Ico (0 : ℝ) 1 := ω.2.2.2

variable (hb : 1 < b)
include hb

lemma gridCoord_sub (ω : Grid α β) (k : ℕ) (x : ℝ) :
    b ^ k * (gridCoord b ((gridVars b ω).1, x) - gy ω) = exp (cellTime b k (gt ω)) * (x - gx ω) := by
  rw [exp_cellTime (by linarith), ← gridCoord_vars (b := b) ω]
  simp only [gridCoord, gridVars]; ring

lemma mem_cell' {k : ℕ} {ω : Grid α β} {x : ℝ} : x ∈ cell' b k ω ↔
    (greedy b)^[k] (gy ω) + exp (cellTime b k (gt ω)) * (x - gx ω) ∈ Ico 0 (imageLength b k (gy ω)) := by
  rw [← gridCoord_sub hb, ← mem_cylinder_iff hb k (gy_mem ω)]
  simp only [cell', sameFibre, gridRegion, mem_ofPred_eq]
  rw [gridCoord_vars]

/-- The remainder is affine on the cell. -/
lemma iterate_cell {k : ℕ} {ω : Grid α β} {x : ℝ} (hx : x ∈ cell' b k ω) :
    (greedy b)^[k] (gridCoord b ((gridVars b ω).1, x))
      = (greedy b)^[k] (gy ω) + exp (cellTime b k (gt ω)) * (x - gx ω) := by
  obtain ⟨h1, h2⟩ := hx
  have h3 : digs b k (gridCoord b ((gridVars b ω).1, x)) = digs b k (gy ω) := by
    rw [← gridCoord_vars (b := b) ω]; exact h2
  rw [← gridCoord_sub hb, ← iterate_sub hb h1.1 (gy_mem ω).1 h3, add_sub_cancel]

lemma cell_subset_ball (k : ℕ) (ω : Grid α β) : cell' b k ω ⊆ ball (gx ω) (cellTime b k (gt ω)) := by
  intro x hx
  have h1 := (mem_cell' hb).1 hx
  obtain ⟨-, h2, h3⟩ := image_cyl hb k (gy_mem ω)
  rw [mem_ball, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The scenery restricted to the interval of the cell and moved to the unit interval. -/
noncomputable def reset (θ : Scene) (Y s : ℝ) : Law :=
  cutLaw unitZero θ (Ico (-Y) (min s 1 - Y)) fun v => Y + v

/-- **Formula for the conditional law.** -/
theorem gridCond_eq_reset (k : ℕ) (ω : Grid α β)
    (h0 : μ (ball (gx ω) (cellTime b k (gt ω))) ≠ 0) (h1 : μ (ball (gx ω) (cellTime b k (gt ω))) ≠ ∞) :
    gridCond b μ k ω = reset (scene μ (gx ω) (cellTime b k (gt ω))) ((greedy b)^[k] (gy ω))
      (imageLength b k (gy ω)) := by
  set u := cellTime b k (gt ω) with hu
  set Y := (greedy b)^[k] (gy ω) with hY
  set s := imageLength b k (gy ω) with hs
  have hs1 : s ≤ 1 := (image_cyl hb k (gy_mem ω)).2.2
  have hψ : Measurable fun x : ℝ => exp u * (x - gx ω) := by fun_prop
  have hpre : (fun x : ℝ => exp u * (x - gx ω)) ⁻¹' Ico (-Y) (min s 1 - Y) = cell' b k ω := by
    ext x
    rw [mem_cell' hb, mem_preimage, min_eq_left hs1, mem_Ico, mem_Ico]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  symm
  rw [reset, cutLaw, gridCond, fibreLaw]
  refine normLaw_eq_of_smul (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0) ?_
  rw [onLine_scene h0 h1, Measure.restrict_smul, Measure.restrict_map hψ measurableSet_Ico, hpre,
    Measure.restrict_restrict (measurableSet_cell' k ω), inter_eq_left.2 (cell_subset_ball hb k ω),
    Measure.map_smul _ (by fun_prop), Measure.map_map (by fun_prop) hψ, Measure.restrict_smul]
  congr 2
  refine Measure.map_congr ((ae_restrict_iff' (measurableSet_cell' k ω)).2 (Eventually.of_forall fun x hx => ?_))
  exact (iterate_cell hb hx).symm

/-- The cell has positive mass if the point is in the support and the remainder is not `0`. -/
lemma cell_pos (k : ℕ) {ω : Grid α β} (hY : 0 < (greedy b)^[k] (gy ω))
    (h : ∀ u : ℝ, μ (ball (gx ω) u) ≠ 0) : μ (cell' b k ω) ≠ 0 := by
  obtain ⟨-, h2, h3⟩ := image_cyl hb k (gy_mem ω)
  set Y := (greedy b)^[k] (gy ω) with hYdef
  set s := imageLength b k (gy ω) with hs
  set u := cellTime b k (gt ω) with hu
  set r := min Y (s - Y) / 2 with hr
  have hm : 0 < min Y (s - Y) := lt_min hY (by linarith [h2.2])
  have hr0 : 0 < r := by positivity
  refine fun h0 => h (u - log r) (measure_mono_null (fun x hx => (mem_cell' hb).2 ?_) h0)
  rw [mem_ball, exp_sub, exp_log hr0, div_mul_eq_mul_div, abs_div, abs_of_pos hr0, div_le_one hr0] at hx
  have h4 := abs_le.1 hx
  have h5 := min_le_left Y (s - Y)
  have h6 := min_le_right Y (s - Y)
  constructor <;> linarith [h4.1, h4.2]

omit hb in
/-- One more digit. -/
noncomputable def updLaw (b : ℝ) (L : Law) (Y : ℝ) : Law :=
  cutLaw unitZero L {v | ⌊b * v⌋ = ⌊b * Y⌋} (greedy b)

/-- **The exact update of the conditional law.** -/
theorem gridCond_succ (k : ℕ) (ω : Grid α β) (h0 : μ (cell' b k ω) ≠ 0) (h1 : μ (cell' b k ω) ≠ ∞) :
    gridCond b μ (k + 1) ω = updLaw b (gridCond b μ k ω) ((greedy b)^[k] (gy ω)) := by
  have hV : Measurable fun x : ℝ => (greedy b)^[k] (gridCoord b ((gridVars b ω).1, x)) :=
    ((measurable_greedy b).iterate k).comp (measurable_gridCoord.comp (by fun_prop))
  have hJ : MeasurableSet {v : ℝ | ⌊b * v⌋ = ⌊b * (greedy b)^[k] (gy ω)⌋} :=
    (Int.measurable_floor.comp (measurable_const.mul measurable_id)) (measurableSet_singleton _)
  have hcell : (fun x : ℝ => (greedy b)^[k] (gridCoord b ((gridVars b ω).1, x))) ⁻¹'
      {v : ℝ | ⌊b * v⌋ = ⌊b * (greedy b)^[k] (gy ω)⌋} ∩ cell' b k ω = cell' b (k + 1) ω := by
    ext x
    simp only [cell', sameFibre, mem_inter_iff, mem_preimage, mem_ofPred_eq, gridCoord_vars]
    have h2 : ∀ {z : ℝ}, 0 ≤ z → (⌊b * (greedy b)^[k] z⌋₊ : ℤ) = ⌊b * (greedy b)^[k] z⌋ := by
      intro z hz
      refine Int.natCast_floor_eq_floor (mul_nonneg (by linarith) ?_)
      cases k with
      | zero => exact hz
      | succ k => rw [Function.iterate_succ_apply']; exact greedy_nonneg _ _
    have hsucc : ∀ z, digs b (k + 1) z = digs b k z ++ [⌊b * (greedy b)^[k] z⌋₊] := fun z => by
      rw [digs_add]; rfl
    have happ : ∀ {l l' : List ℕ} {i j : ℕ}, l ++ [i] = l' ++ [j] ↔ l = l' ∧ i = j := by
      intro l l' i j
      refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
      obtain ⟨h3, h4⟩ := List.append_inj' h rfl
      exact ⟨h3, by simpa using h4⟩
    rw [hsucc, hsucc, happ]
    constructor
    · rintro ⟨h3, h4, h5⟩
      refine ⟨h4, h5, ?_⟩
      rw [← h2 h4.1, ← h2 (gy_mem ω).1] at h3
      exact_mod_cast h3
    · rintro ⟨h4, h5, h3⟩
      refine ⟨?_, h4, h5⟩
      rw [← h2 h4.1, ← h2 (gy_mem ω).1]
      exact_mod_cast h3
  have hon : onLine (gridCond b μ k ω) = (μ (cell' b k ω))⁻¹ • (μ.restrict (cell' b k ω)).map
      fun x => (greedy b)^[k] (gridCoord b ((gridVars b ω).1, x)) := by
    refine onLine_normLaw_map hV (measurableSet_cell' k ω) (fun x hx => ?_) h0 h1
    exact iterate_greedy_mem b ⟨hx.1.1, hx.1.2.le⟩ k
  symm
  rw [updLaw, cutLaw, gridCond.eq_def b μ (k + 1) ω, fibreLaw]
  refine normLaw_eq_of_smul (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0) ?_
  rw [hon, Measure.restrict_smul, Measure.restrict_map hV hJ,
    Measure.restrict_restrict (hV hJ), hcell, Measure.map_smul _ (measurable_greedy b).aemeasurable,
    Measure.map_map (measurable_greedy b) hV, Measure.restrict_smul]
  congr 3
  ext x
  simp only [Function.comp_apply, Function.iterate_succ_apply']

end NormalityBeyondPisot
