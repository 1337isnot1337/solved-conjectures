import Conjectures.HausdorffMeasuresPlaneLine.Curves
import Conjectures.HausdorffMeasuresPlaneLine.BorelFn
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The curves meet the Borel function

The curve `v ↦ S.crv a v` has finite length. If `G` agrees with `g` almost everywhere on
sufficiently many horizontal segments, then `G` agrees with `g` at almost all points of the curve,
for all but few sequences `a` of labels.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

namespace Core

variable (S : Core)

theorem tendsto_n : Tendsto S.n atTop atTop := tendsto_atTop_mono S.le_n tendsto_id

/-- The square of order `n j` at the height `v`. -/
noncomputable def sqv (a : ℕ → I) (j : ℕ) (v : ℝ) : ℕ × ℕ := S.sq a j ⌊2 ^ S.n j * v⌋₊

/-- The point at the height `v` that the labels `a` determine. -/
noncomputable def crv (a : ℕ → I) (v : ℝ) : ℂ := ⟨⨆ j, ((S.sqv a j v).1 : ℝ) / 2 ^ S.n j, v⟩

theorem floor_lt {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) (n : ℕ) : ⌊2 ^ n * v⌋₊ < 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [Nat.floor_lt (mul_nonneg hp.le hv.1)]
  push_cast
  nlinarith [hv.2]

theorem floor_div (j : ℕ) (v : ℝ) :
    ⌊2 ^ S.n (j + 1) * v⌋₊ / 2 ^ S.d j = ⌊2 ^ S.n j * v⌋₊ := by
  rw [← Nat.floor_div_natCast]
  congr 1
  rw [S.n_succ, pow_add]
  push_cast
  field_simp

theorem sqv_succ (a : ℕ → I) (j : ℕ) (v : ℝ) : ∃ r < 2 ^ S.d j,
    (S.sqv a (j + 1) v).1 = 2 ^ S.d j * (S.sqv a j v).1 + r :=
  ⟨_, Nat.mod_lt _ (Nat.two_pow_pos _), by
    simp only [sqv]
    rw [← S.floor_div j v]
    rfl⟩

theorem crv_re_mem (a : ℕ → I) (j : ℕ) (v : ℝ) :
    ((S.sqv a j v).1 : ℝ) ≤ 2 ^ S.n j * (S.crv a v).re ∧
      2 ^ S.n j * (S.crv a v).re ≤ (S.sqv a j v).1 + 1 :=
  iSup_mem (N := S.n) (k := fun j => (S.sqv a j v).1) (fun j => by
    obtain ⟨r, hr, h⟩ := S.sqv_succ a j v
    exact ⟨S.d j, r, hr, S.n_succ j, h⟩) j

theorem crv_mem (a : ℕ → I) (j : ℕ) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    S.crv a v ∈ ccell (S.n j) (S.sq a j ⌊2 ^ S.n j * v⌋₊) := by
  refine ⟨S.crv_re_mem a j v, ?_⟩
  rw [S.sq_snd a j _ (floor_lt hv _)]
  exact ⟨Nat.floor_le (mul_nonneg (by positivity) hv.1), (Nat.lt_floor_add_one _).le⟩

theorem measurable_crv_left (v : ℝ) : Measurable fun a => (S.crv a v).re := by
  change Measurable fun a => ⨆ j, ((S.sqv a j v).1 : ℝ) / 2 ^ S.n j
  exact Measurable.iSup fun j => ((measurable_of_countable fun c : ℕ × ℕ => (c.1 : ℝ)).comp
    (S.measurable_sq j _)).div_const _

theorem measurable_crv_right (a : ℕ → I) : Measurable (S.crv a) := by
  have h : Measurable fun v : ℝ => ⨆ j, ((S.sqv a j v).1 : ℝ) / 2 ^ S.n j :=
    Measurable.iSup fun j => ((measurable_of_countable fun l : ℕ => ((S.sq a j l).1 : ℝ)).comp
      (Nat.measurable_floor.comp (measurable_const.mul measurable_id))).div_const _
  exact Complex.measurableEquivRealProd.symm.measurable.comp (h.prodMk measurable_id)

/-- The limit point lies on the curve given by the labels. -/
theorem run_eq_crv (a b : ℕ → I)
    (h : ∀ j, S.run 0 st0 (fun k => (a k, b k)) ∈ cell (S.n j) (S.tr a b j).1) :
    S.run 0 st0 (fun k => (a k, b k)) = S.crv a (S.run 0 st0 (fun k => (a k, b k))).im := by
  have h1 : ∀ j, ⌊2 ^ S.n j * (S.run 0 st0 (fun k => (a k, b k))).im⌋₊ = (S.tr a b j).1.2 :=
    fun j => by
      obtain ⟨-, h2, h3⟩ := h j
      exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h2)).2 ⟨h2, h3⟩
  refine Complex.ext ?_ rfl
  rw [run_re]
  change _ = ⨆ j, _
  refine iSup_congr fun j => ?_
  rw [sqv, h1, ← S.tr_sq a b j, zero_add]
  rfl

/-- For a fixed height the first coordinate is distributed at most like Lebesgue measure. -/
theorem law_crv {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) {A : Set ℝ} (hA : MeasurableSet A) :
    PS {a | (S.crv a v).re ∈ A} ≤ volume.restrict (Icc 0 1) A := by
  have h := law_le (S.measurable_crv_left v) S.tendsto_n (K := fun j a => (S.sqv a j v).1)
    (fun j a => S.crv_re_mem a j v)
    (fun j a => (mem_cells.1 (S.sq_mem a j _ (floor_lt hv _))).1) ENNReal.one_ne_top
    (fun j l => by rw [one_mul]; exact S.prob_column j _ l) hA
  rwa [one_mul] at h

/-- For fixed labels the second coordinate is distributed at most like twice Lebesgue measure. -/
theorem law_height (a : ℕ → I) {A : Set ℝ} (hA : MeasurableSet A) :
    PS {b | (S.run 0 st0 (fun k => (a k, b k))).im ∈ A} ≤ 2 * volume.restrict (Icc 0 1) A := by
  have h1 : Measurable fun b : ℕ → I => S.run 0 st0 fun k => (a k, b k) :=
    (S.measurable_run_right 0 st0).comp (measurable_pi_iff.2 fun k =>
      measurable_const.prodMk (measurable_pi_apply k))
  have hmem : ∀ j b, S.run 0 st0 (fun k => (a k, b k)) ∈ ccell (S.n j) (S.tr a b j).1 :=
    fun j b => by
      have := run_mem S.V_st0 (fun k => (a k, b k)) j
      rwa [zero_add] at this
  exact law_le (Complex.measurable_im.comp h1) S.tendsto_n (K := fun j b => (S.tr a b j).1.2)
    (fun j b => (hmem j b).2) (fun j b => (mem_cells.1 (S.tr_V a b j).1).2) (by norm_num)
    (fun j l => S.prob_row a j l) hA

/-- The curve is contained in a Borel set of finite length. -/
theorem exists_borel_crv (a : ℕ → I) :
    ∃ B, MeasurableSet B ∧ μH[1] B ≠ ∞ ∧ S.crv a '' Ico 0 1 ⊆ B := by
  let B : Set ℂ := ⋂ j, ⋃ l : Fin (2 ^ S.n j), ccell (S.n j) (S.sq a j l)
  refine ⟨B, MeasurableSet.iInter fun j => MeasurableSet.iUnion fun l => ?_, ?_, ?_⟩
  · have h1 : Continuous fun x : ℂ => 2 ^ S.n j * x.re := by fun_prop
    have h2 : Continuous fun x : ℂ => 2 ^ S.n j * x.im := by fun_prop
    exact (((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)).inter
      ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))).measurableSet
  · have hd : ∀ j l, Metric.ediam (ccell (S.n j) (S.sq a j l)) ≤
        ENNReal.ofReal (2 * (1 / 2) ^ S.n j) := fun j l =>
      Metric.ediam_le_of_forall_dist_le fun x hx y hy => dist_le_of_mem_ccell hx hy
    have h1 : μH[1] B ≤ liminf (fun j => ∑ l : Fin (2 ^ S.n j),
        Metric.ediam (ccell (S.n j) (S.sq a j l)) ^ (1 : ℝ)) atTop := by
      refine Measure.hausdorffMeasure_le_liminf_sum 1 B
        (fun j => ENNReal.ofReal (2 * (1 / 2) ^ S.n j)) ?_ _
        (Eventually.of_forall fun j l => hd j l)
        (Eventually.of_forall fun j => iInter_subset _ j)
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal S.tendsto_diam
    refine ne_top_of_le_ne_top (b := 2) (by norm_num) (h1.trans ?_)
    refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
    obtain ⟨j, hj⟩ := hc.exists
    refine hj.trans ?_
    calc _ ≤ ∑ l : Fin (2 ^ S.n j), ENNReal.ofReal (2 * (1 / 2) ^ S.n j) :=
          Finset.sum_le_sum fun l _ => by rw [ENNReal.rpow_one]; exact hd j l
      _ = 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          have : ((2 ^ S.n j : ℕ) : ℝ) * (2 * (1 / 2) ^ S.n j) = 2 := by
            push_cast; rw [one_div, inv_pow]; field_simp
          rw [this, ENNReal.ofReal_ofNat]
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_iInter.2 fun j => mem_iUnion.2 ⟨⟨_, floor_lt hv _⟩, S.crv_mem a j hv⟩

/-- Except for a small set of label sequences the functions `g` and `G` agree almost everywhere on
the curve. -/
theorem ae_crv {g G : ℂ → ℝ} (hM : ∀ O : Set ℝ, MeasurableSet O → Cara 1 (g ⁻¹' O))
    (hG : Measurable G) {T : Type} {v₀ : T → ℝ} (hv₀ : Meets volume v₀)
    (hv : ∀ t, v₀ t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), g ⟨u, v₀ t⟩ = G ⟨u, v₀ t⟩) :
    ∃ N : T → Set (ℕ → I), (∀ t, PS (N t) = 0) ∧ ∀ a, (∀ t, a ∉ N t) →
      ∀ᵐ v ∂(volume.restrict (Ico (0 : ℝ) 1)), g (S.crv a v) = G (S.crv a v) := by
  refine ⟨fun t => {a | v₀ t ∈ Ico (0 : ℝ) 1 ∧ g (S.crv a (v₀ t)) ≠ G (S.crv a (v₀ t))},
    fun t => ?_, fun a ha => ?_⟩
  · by_cases ht : v₀ t ∈ Ico (0 : ℝ) 1
    · obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null
        (ae_iff.1 (hv t (Ico_subset_Icc_self ht)))
      refine measure_mono_null (fun a ha => ?_)
        (nonpos_iff_eq_zero.1 ((S.law_crv ht hAm).trans hA0.le))
      exact hA ha.2
    · simp [ht]
  · obtain ⟨B, hB, hBf, hBs⟩ := S.exists_borel_crv a
    obtain ⟨g₁, hg₁, h0⟩ := exists_borel_version hM hB hBf
    have h1 : AEMeasurable (fun v => g (S.crv a v)) (volume.restrict (Ico (0 : ℝ) 1)) := by
      refine ⟨fun v => g₁ (S.crv a v), hg₁.comp (S.measurable_crv_right a), ?_⟩
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico, ae_iff]
      have h2 : volume (Complex.im '' {x ∈ B | g x ≠ g₁ x}) = 0 := by
        rw [← hausdorffMeasure_real]
        refine nonpos_iff_eq_zero.1 (((LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_
          ).hausdorffMeasure_image_le zero_le_one _).trans ?_)
        · rw [NNReal.coe_one, one_mul, Real.dist_eq, ← Complex.sub_im, dist_eq_norm]
          exact Complex.abs_im_le_norm _
        · rw [h0, mul_zero]
      refine measure_mono_null (fun v hv => ?_) h2
      simp only [mem_ofPred_eq, Classical.not_imp] at hv
      exact ⟨S.crv a v, ⟨hBs (mem_image_of_mem _ hv.1), hv.2⟩, rfl⟩
    rw [ae_iff]
    exact hv₀.null (P := fun _ => True) measurableSet_Ico (nullMeasurableSet_eq_fun h1
      (hG.comp (S.measurable_crv_right a)).aemeasurable).compl (by simp)
      fun t ht _ h => ha t ⟨ht, h⟩

end Core

end HausdorffMeasuresPlaneLine
