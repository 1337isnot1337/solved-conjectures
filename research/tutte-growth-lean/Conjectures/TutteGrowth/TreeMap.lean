import Conjectures.TutteGrowth.Root

/-!
# The tree recursion on the unit interval

An exact difference formula gives both monotonicity and a quantitative bound on the
sensitivity to an incoming ratio. The estimates also apply to signed arguments as long
as their denominators stay above the specified floor.
-/

namespace TutteGrowth

variable {w c z x y : ℝ}

theorem rootDen_floor (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootFloor w c ≤ rootDen w c x := by
  unfold rootFloor rootDen
  refine add_le_add_right ?_ _
  rcases le_total c 0 with h | h
  · rw [min_eq_left h]
    exact le_mul_of_le_one_right h hx.2
  · rw [min_eq_right h]
    exact mul_nonneg h hx.1

theorem rootDen_pos (hw : 0 < w) (hc : -1 - w < c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < rootDen w c x :=
  (rootFloor_pos hw hc).trans_le (rootDen_floor hx)

theorem rootMap_sub (hx : rootDen w c x ≠ 0) (hy : rootDen w c y ≠ 0) :
    rootMap w c x - rootMap w c y =
      w * (1 + w + c) * (x - y) / (rootDen w c x * rootDen w c y) := by
  unfold rootMap
  rw [div_sub_div _ _ hx hy]
  congr 1
  unfold rootDen
  ring

theorem rootMap_mono (hw : 0 < w) (hc : -1 - w < c)
    (hx : 0 < rootDen w c x) (hy : 0 < rootDen w c y) (h : x ≤ y) :
    rootMap w c x ≤ rootMap w c y := by
  rw [← sub_nonneg, rootMap_sub hy.ne' hx.ne']
  exact div_nonneg (mul_nonneg (mul_nonneg hw.le (by linarith)) (sub_nonneg.mpr h))
    (mul_pos hy hx).le

theorem rootMap_error (hw : 0 < w) (hc : -1 - w < c)
    (hx : rootFloor w c ≤ rootDen w c x) (hy : rootFloor w c ≤ rootDen w c y) :
    |rootMap w c x - rootMap w c y| ≤
      w * (1 + w + c) / rootFloor w c ^ 2 * |x - y| := by
  have h := rootFloor_pos hw hc
  have ha : 0 < w * (1 + w + c) := mul_pos hw (by linarith)
  rw [rootMap_sub (h.trans_le hx).ne' (h.trans_le hy).ne', abs_div,
    abs_of_pos (mul_pos (h.trans_le hx) (h.trans_le hy)), abs_mul, abs_of_pos ha,
    div_mul_eq_mul_div, sq]
  exact div_le_div_of_nonneg_left (mul_nonneg ha.le (abs_nonneg _)) (mul_pos h h)
    (mul_le_mul hx hy h.le (h.trans_le hx).le)

@[simp] theorem rootMap_zero (w c : ℝ) : rootMap w c 0 = 1 / (1 + w) := by
  simp [rootMap, rootDen]

theorem rootMap_one (hc : -1 - w < c) : rootMap w c 1 = 1 := by
  unfold rootMap rootDen
  apply (div_eq_one_iff_eq (by linarith)).mpr
  ring

theorem rootMap_interval (hw : 0 < w) (hc : -1 - w < c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootMap w c x ∈ Set.Icc (1 / (1 + w)) 1 := by
  have h := rootDen_pos hw hc hx
  constructor
  · rw [← rootMap_zero w c]
    exact rootMap_mono hw hc (rootDen_pos hw hc ⟨le_rfl, zero_le_one⟩) h hx.1
  · nth_rw 1 [← rootMap_one hc]
    exact rootMap_mono hw hc h (rootDen_pos hw hc ⟨zero_le_one, le_rfl⟩) hx.2

/-- The response at a vertex with `k` children sending a common incoming ratio. -/
noncomputable def response (w c z : ℝ) (k : ℕ) (x : ℝ) : ℝ := z * rootMap w c x ^ k

theorem response_range (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (k : ℕ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : response w c z k x ∈ Set.Ioc 0 z := by
  obtain ⟨hl, hu⟩ := rootMap_interval hw hc hx
  have h : 0 < rootMap w c x := lt_of_lt_of_le (by positivity) hl
  exact ⟨mul_pos hz (pow_pos h k), mul_le_of_le_one_right hz.le (pow_le_one₀ h.le hu)⟩

theorem response_mono (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (k : ℕ) :
    MonotoneOn (response w c z k) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have h : 0 ≤ rootMap w c x := le_trans (by positivity) (rootMap_interval hw hc hx).1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h
    (rootMap_mono hw hc (rootDen_pos hw hc hx) (rootDen_pos hw hc hy) hxy) k) hz.le

end TutteGrowth
