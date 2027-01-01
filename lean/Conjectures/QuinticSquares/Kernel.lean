import Conjectures.QuinticSquares.Riemann
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A compactly supported kernel and its Mellin transform
-/

namespace QuinticSquares

open MeasureTheory Set Matrix

set_option linter.unusedSectionVars false

/-- The odd one-variable kernel `t (1 - |t|)₊`. -/
noncomputable def bump (t : ℝ) : ℝ := t * max 0 (1 - |t|)

theorem bump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by
  rw [bump, max_eq_left (by linarith), mul_zero]

theorem abs_bump_le (t : ℝ) : |bump t| ≤ 1 := by
  rcases le_total 1 |t| with h | h
  · rw [bump_eq_zero h, abs_zero]; exact zero_le_one
  · rw [bump, abs_mul, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.2 h)]
    nlinarith [abs_nonneg t]

theorem bump_neg (t : ℝ) : bump (-t) = -bump t := by simp [bump]

theorem abs_bump (t : ℝ) : |bump t| = |t| * max 0 (1 - |t|) := by
  rw [bump, abs_mul, abs_of_nonneg (le_max_left 0 (1 - |t|))]

theorem bump_abs (t : ℝ) : bump |t| = |bump t| := by
  rw [abs_bump, bump, abs_abs]

theorem bump_lip (s t : ℝ) : |bump s - bump t| ≤ 3 * |s - t| := by
  have aux : ∀ s t : ℝ, |s| ≤ 1 → 1 ≤ |t| → |bump s - bump t| ≤ 3 * |s - t| := by
    intro s t hs ht
    rw [bump_eq_zero ht, sub_zero, bump, abs_mul, max_eq_right (by linarith),
      abs_of_nonneg (sub_nonneg.2 hs)]
    have h1 := abs_sub_abs_le_abs_sub t s
    rw [abs_sub_comm] at h1
    nlinarith [abs_nonneg s]
  rcases le_total |s| 1 with hs | hs <;> rcases le_total |t| 1 with ht | ht
  · rw [bump, bump, max_eq_right (by linarith), max_eq_right (by linarith)]
    have h1 : s * (1 - |s|) - t * (1 - |t|) = (s - t) - (s * (|s| - |t|) + (s - t) * |t|) := by
      ring
    rw [h1]
    have h2 : |s * (|s| - |t|)| ≤ 1 * |s - t| := by
      rw [abs_mul]; exact mul_le_mul hs (abs_abs_sub_abs_le_abs_sub s t) (abs_nonneg _) zero_le_one
    have h3 : abs ((s - t) * |t|) ≤ |s - t| * 1 := by
      rw [abs_mul, abs_abs]; gcongr
    have h4 := abs_sub (s - t) (s * (|s| - |t|) + (s - t) * |t|)
    have h5 := abs_add_le (s * (|s| - |t|)) ((s - t) * |t|)
    linarith
  · exact aux s t hs ht
  · rw [abs_sub_comm, abs_sub_comm s t]; exact aux t s ht hs
  · rw [bump_eq_zero hs, bump_eq_zero ht, sub_self, abs_zero]; positivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product kernel, odd in the coordinates of `J` and even in the others. -/
noncomputable def ker (J : Finset ι) (z : ι → ℝ) : ℝ :=
  ∏ i, if i ∈ J then bump (z i) else |bump (z i)|

theorem abs_ker_le (J : Finset ι) (z : ι → ℝ) : |ker J z| ≤ 1 := by
  rw [ker, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  split_ifs
  · exact abs_bump_le _
  · rw [abs_abs]; exact abs_bump_le _

theorem abs_prod_sub_prod_le (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hb : ∀ i, |b i| ≤ 1) : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ha i
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb j)).trans ih

theorem ker_isBump (J : Finset ι) : IsBump (ker J) (Fintype.card ι * 3) where
  lip x y := by
    have h0 : ∀ (z : ι → ℝ) i, abs (if i ∈ J then bump (z i) else |bump (z i)|) ≤ 1 := by
      intro z i
      split_ifs
      · exact abs_bump_le _
      · rw [abs_abs]; exact abs_bump_le _
    refine (abs_prod_sub_prod_le _ _ _ (h0 x) (h0 y)).trans ?_
    calc _ ≤ ∑ _i : ι, 3 * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ ?_
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    have h1 : |x i - y i| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
    have h2 := bump_lip (x i) (y i)
    split_ifs
    · linarith
    · have := abs_abs_sub_abs_le_abs_sub (bump (x i)) (bump (y i))
      linarith
  supp x hx := by
    have : ∃ i, 1 < |x i| := by
      by_contra hcon
      push Not at hcon
      exact absurd ((pi_norm_le_iff_of_nonneg zero_le_one).2 hcon) (not_le.2 hx)
    obtain ⟨i, hi⟩ := this
    rw [ker]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bump_eq_zero hi.le])

/-- The product of the signs over `J`. -/
noncomputable def sgn (J : Finset ι) (z : ι → ℝ) : ℝ := ∏ i ∈ J, if 0 < z i then 1 else -1

theorem abs_ker (J : Finset ι) (z : ι → ℝ) : |ker J z| = ker ∅ z := by
  rw [ker, ker, Finset.abs_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp_all

theorem ker_nonneg (z : ι → ℝ) : 0 ≤ ker ∅ z := by rw [← abs_ker ∅]; exact abs_nonneg _

theorem ker_abs (z : ι → ℝ) : ker ∅ |z| = ker ∅ z := by
  simp only [ker, Finset.notMem_empty, ite_false]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Pi.abs_apply, bump_abs, abs_abs]

theorem ker_eq_sgn_mul (J : Finset ι) {y z : ι → ℝ} (hy : ∀ i, 0 < y i) :
    ker J (y * z) = sgn J z * ker ∅ (y * z) := by
  have h1 : sgn J z = ∏ i, if i ∈ J then (if 0 < z i then 1 else -1) else (1 : ℝ) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, sgn]
  rw [h1, ker, ker, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Finset.notMem_empty, ite_false, Pi.mul_apply]
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi, ite_eq_left hi, abs_bump, bump]
    split_ifs with h
    · rw [abs_of_pos (mul_pos (hy i) h), one_mul]
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hy i).le (not_lt.1 h))]; ring
  · rw [ite_eq_right hi, ite_eq_right hi, one_mul]

/-- The positive orthant. -/
def orthant (ι : Type*) : Set (ι → ℝ) := {z | ∀ i, 0 < z i}

theorem measurableSet_orthant : MeasurableSet (orthant ι) := by
  have : orthant ι = Set.pi univ fun _ ↦ Ioi 0 := by ext; simp [orthant]
  rw [this]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

/-- Coordinatewise scaling of an integral over a subset of the positive orthant. -/
theorem lintegral_scale {a : ι → ℝ} (ha : a ∈ orthant ι) (S : Set (ι → ℝ))
    (g : (ι → ℝ) → ENNReal) :
    ∫⁻ y in (fun y ↦ a * y) ⁻¹' S, g (a * y) = ENNReal.ofReal (∏ i, a i)⁻¹ * ∫⁻ z in S, g z := by
  let M : Matrix ι ι ℝ := Matrix.diagonal a
  have hdet : M.det = ∏ i, a i := det_diagonal
  have hpos : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
  have hM : M.det ≠ 0 := by rw [hdet]; exact hpos.ne'
  have hemb : MeasurableEmbedding (Matrix.toLin' M) :=
    (LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofIsUnitDet (f := Matrix.toLin' M)
      (v := Pi.basisFun ℝ ι) (v' := Pi.basisFun ℝ ι) (by
        rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
        exact isUnit_iff_ne_zero.2 hM))).toHomeomorph.measurableEmbedding
  have he : ⇑(Matrix.toLin' M) = fun y ↦ a * y := by
    ext y i
    rw [toLin'_apply, mulVec_diagonal, Pi.mul_apply]
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  rw [← he, show (fun y ↦ g (a * y)) = fun y ↦ g (Matrix.toLin' M y) by rw [he]]
  rw [← hemb.lintegral_map g, ← hemb.restrict_map, h1, Measure.restrict_smul,
    lintegral_smul_measure,
    hdet, abs_inv, abs_of_pos hpos, smul_eq_mul]

/-- The Mellin transform of the kernel over the positive orthant. -/
noncomputable def mellin (ι : Type*) [Fintype ι] [DecidableEq ι] (s : ℝ) : ENNReal :=
  ∫⁻ z in orthant ι, ENNReal.ofReal ((∏ i, z i) ^ (s - 1) * ker ∅ z)

theorem mellin_scale {a : ι → ℝ} (ha : a ∈ orthant ι) (s : ℝ) :
    ∫⁻ y in orthant ι, ENNReal.ofReal ((∏ i, y i) ^ (s - 1) * ker ∅ (a * y)) =
      ENNReal.ofReal ((∏ i, a i) ^ (-s)) * mellin ι s := by
  have hpos : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
  have h1 := lintegral_scale ha (orthant ι)
    fun z ↦ ENNReal.ofReal ((∏ i, a i) ^ (1 - s) * ((∏ i, z i) ^ (s - 1) * ker ∅ z))
  have h2 : (fun y ↦ a * y) ⁻¹' orthant ι = orthant ι := by
    ext y
    exact forall_congr' fun i ↦ mul_pos_iff_of_pos_left (ha i)
  rw [h2] at h1
  have h3 : ∀ y ∈ orthant ι, ENNReal.ofReal ((∏ i, a i) ^ (1 - s) *
      ((∏ i, (a * y) i) ^ (s - 1) * ker ∅ (a * y))) =
      ENNReal.ofReal ((∏ i, y i) ^ (s - 1) * ker ∅ (a * y)) := by
    intro y hy
    have hy' : 0 < ∏ i, y i := Finset.prod_pos fun i _ ↦ hy i
    simp only [Pi.mul_apply]
    rw [Finset.prod_mul_distrib, Real.mul_rpow hpos.le hy'.le, ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add hpos, show 1 - s + (s - 1) = 0 by ring, Real.rpow_zero, one_mul]
  rw [setLIntegral_congr_fun measurableSet_orthant h3] at h1
  rw [h1, mellin]
  have h4 : ∀ z : ι → ℝ, ENNReal.ofReal ((∏ i, a i) ^ (1 - s) * ((∏ i, z i) ^ (s - 1) * ker ∅ z)) =
      ENNReal.ofReal ((∏ i, a i) ^ (1 - s)) * ENNReal.ofReal ((∏ i, z i) ^ (s - 1) * ker ∅ z) :=
    fun z ↦ ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)
  simp_rw [h4]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]
  congr 2
  rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]
  congr 1; ring

theorem ker_eq_zero_of_le {z : ι → ℝ} {i : ι} (hi : 1 ≤ |z i|) (J : Finset ι) : ker J z = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bump_eq_zero hi])

theorem mellin_le_one {s : ℝ} (hs : 1 ≤ s) : mellin ι s ≤ 1 := by
  have hm : MeasurableSet (Set.pi univ fun _ : ι ↦ Ioc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  calc mellin ι s ≤ ∫⁻ z in orthant ι, (Set.pi univ fun _ : ι ↦ Ioc (0 : ℝ) 1).indicator 1 z := by
        refine setLIntegral_mono' measurableSet_orthant fun z hz ↦ ?_
        by_cases h : ∀ i, z i ≤ 1
        · rw [indicator_of_mem (by exact fun i _ ↦ ⟨hz i, h i⟩), Pi.one_apply,
            ENNReal.ofReal_le_one]
          refine (mul_le_of_le_one_left (ker_nonneg z) ?_).trans
            ((le_abs_self _).trans (abs_ker_le _ _))
          exact Real.rpow_le_one (Finset.prod_nonneg fun i _ ↦ (hz i).le)
            (Finset.prod_le_one₀ (fun i _ ↦ (hz i).le) fun i _ ↦ h i) (by linarith)
        · push Not at h
          obtain ⟨i, hi⟩ := h
          rw [ker_eq_zero_of_le (i := i) (by rw [abs_of_pos (hz i)]; exact hi.le), mul_zero,
            ENNReal.ofReal_zero]
          exact zero_le
    _ ≤ ∫⁻ z, (Set.pi univ fun _ : ι ↦ Ioc (0 : ℝ) 1).indicator 1 z := setLIntegral_le_lintegral _ _
    _ = 1 := by
        rw [lintegral_indicator_one hm, volume_pi_pi]; simp [Real.volume_Ioc]

theorem mellin_ge {s : ℝ} (hs2 : s ≤ 2) : mellin ι 2 ≤ mellin ι s := by
  refine setLIntegral_mono' measurableSet_orthant fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases h : ∀ i, z i ≤ 1
  · refine mul_le_mul_of_nonneg_right ?_ (ker_nonneg z)
    exact Real.rpow_le_rpow_of_exponent_ge (Finset.prod_pos fun i _ ↦ hz i)
      (Finset.prod_le_one₀ (fun i _ ↦ (hz i).le) fun i _ ↦ h i) (by linarith)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [ker_eq_zero_of_le (i := i) (by rw [abs_of_pos (hz i)]; exact hi.le), mul_zero, mul_zero]

theorem mellin_two_pos : 0 < mellin ι 2 := by
  have hm : MeasurableSet (Set.pi univ fun _ : ι ↦ Ioc (1 / 4 : ℝ) (1 / 2)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hsub : (Set.pi univ fun _ : ι ↦ Ioc (1 / 4 : ℝ) (1 / 2)) ⊆ orthant ι := fun z hz i ↦ by
    have := (hz i trivial).1; linarith
  calc 0 < ∫⁻ _z in Set.pi univ fun _ : ι ↦ Ioc (1 / 4 : ℝ) (1 / 2),
        ENNReal.ofReal ((1 / 32) ^ Fintype.card ι) := by
        rw [setLIntegral_const, volume_pi_pi]
        refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' ?_
        rw [Finset.prod_ne_zero_iff]
        intro i _
        rw [Real.volume_Ioc]
        exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    _ ≤ ∫⁻ z in Set.pi univ fun _ : ι ↦ Ioc (1 / 4 : ℝ) (1 / 2),
        ENNReal.ofReal ((∏ i, z i) ^ ((2 : ℝ) - 1) * ker ∅ z) := by
        refine setLIntegral_mono' hm fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ker, ← Finset.prod_mul_distrib,
          ← Finset.card_univ, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
        have h1 := hz i trivial
        have h2 : bump (z i) = z i * (1 - z i) := by
          rw [bump, abs_of_pos (by linarith [h1.1]), max_eq_right (by linarith [h1.2])]
        simp only [Finset.notMem_empty, ite_false]
        rw [h2, abs_of_nonneg (mul_nonneg (by linarith [h1.1]) (by linarith [h1.2]))]
        have h3 : 1 / 4 * (1 / 2) ≤ z i * (1 - z i) :=
          mul_le_mul h1.1.le (by linarith [h1.2]) (by norm_num) (by linarith [h1.1])
        calc (1 : ℝ) / 32 = 1 / 4 * (1 / 4 * (1 / 2)) := by norm_num
          _ ≤ _ := mul_le_mul h1.1.le h3 (by norm_num) (by linarith [h1.1])
    _ ≤ mellin ι 2 := lintegral_mono_set hsub

/-- An integrable majorant near the origin. -/
theorem integrableOn_majorant {B δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun y : ι → ℝ ↦ (∏ i, y i) ^ (δ - 1)) (Set.pi univ fun _ : ι ↦ Ioc 0 B) := by
  have hm : MeasurableSet (Set.pi univ fun _ : ι ↦ Ioc (0 : ℝ) B) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have h1 : Integrable ((Ioc 0 B).indicator fun t : ℝ ↦ t ^ (δ - 1)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    rcases le_total 0 B with hB | hB
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    · rw [Ioc_eq_empty (not_lt.2 hB)]; exact integrableOn_empty
  have h2 : Integrable fun y : ι → ℝ ↦ ∏ i, (Ioc 0 B).indicator (fun t : ℝ ↦ t ^ (δ - 1)) (y i) :=
    Integrable.fintype_prod fun _ ↦ h1
  refine (h2.integrableOn (s := Set.pi univ fun _ : ι ↦ Ioc 0 B)).congr_fun (fun y hy ↦ ?_) hm
  simp only
  rw [← Real.finsetProd_rpow _ _ fun i _ ↦ (hy i trivial).1.le]
  exact Finset.prod_congr rfl fun i _ ↦ indicator_of_mem (hy i trivial) _

/-- The kernel integrates to zero if it is odd in some coordinate. -/
theorem integral_ker_eq_zero {J : Finset ι} (hJ : J.Nonempty) : ∫ x, ker J x = 0 := by
  obtain ⟨j, hj⟩ := hJ
  let f : ι → ℝ → ℝ := fun i t ↦ if i ∈ J then bump t else |bump t|
  have h1 : ∫ x : ι → ℝ, ker J x = ∏ i, ∫ t, f i t := integral_fintype_prod_volume_eq_prod f
  rw [h1]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have h2 : ∀ t, f j (-t) = -f j t := by intro t; simp only [f, hj, ite_true, bump_neg]
  have h3 := integral_neg_eq_self (f j) volume
  simp_rw [h2, integral_neg] at h3
  linarith

end QuinticSquares
