import Erdos609Moment
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Simultaneous choice of bounded real weights

We integrate on a truncated unit cube, without dividing by its volume.
The truncation controls the largest reciprocal. The uniform moment bound
controls a sum over all rows, using product measure only across colours.
-/

open MeasureTheory Real Finset
namespace Erdos609Moment
noncomputable section

variable {n k : ℕ}

def cube (n : ℕ) (d : ℝ) : Set (Fin (n + 1) → ℝ) :=
  Set.univ.pi (fun _ => Set.Ioc d 1)

def score (w u : Fin (n + 1) → ℝ) : ℝ := ratio (fun j => u j / w j)

private lemma cube_measurable (d : ℝ) : MeasurableSet (cube n d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private lemma cube_volume (d : ℝ) :
    volume (cube n d) = ENNReal.ofReal (1 - d) ^ (n + 1) := by
  rw [cube, volume_pi_pi]
  simp [Real.volume_Ioc]

private lemma score_int {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun u => exp (score w u / 2)) (cube n d) := by
  let S := Set.univ.pi (fun _ : Fin (n + 1) => Set.Icc d (1 : ℝ))
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hs : cube n d ⊆ S := fun _ hx j hj => ⟨(hx j hj).1.le, (hx j hj).2⟩
  refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact hc ?_) hs
  have hu (j : Fin (n + 1)) : Continuous (fun u : Fin (n + 1) → ℝ => u j / w j) :=
    (continuous_apply j).div_const _
  have ht : Continuous (fun u : Fin (n + 1) → ℝ =>
      univ.inf' univ_nonempty (fun j => u j / w j)) :=
    Continuous.finset_inf'_apply (f := fun j (u : Fin (n + 1) → ℝ) => u j / w j)
      univ_nonempty (fun i _ => hu i)
  apply Real.continuous_exp.comp_continuousOn
  apply ContinuousOn.div_const
  unfold score ratio
  apply continuousOn_finsetSum
  intro j _
  exact (ht.continuousOn.div (hu j).continuousOn fun u h =>
    (div_pos (hd.trans_le (h j (Set.mem_univ j)).1) (hw j)).ne').pow 2

/-- Rescaling the box by the positive diagonal w gives the unit cube.
Truncating the latter only decreases the integral. -/
theorem score_bound {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    {d : ℝ} (hd : 0 < d) :
    (∫ u in cube n d, exp (score w u / 2)) ≤ 15 / 4 := by
  let A := Matrix.toLin' (Matrix.diagonal w)
  have hA (t : Fin (n + 1) → ℝ) (i) : A t i = w i * t i := by
    simp [A, Matrix.diagonal_toLin']
  have hp : 0 < ∏ i, w i := prod_pos fun i _ => hw i
  have hmap : ENNReal.ofReal (∏ i, w i) • Measure.map A volume = volume := by
    have hdet : (Matrix.diagonal w).det ≠ 0 := by rw [Matrix.det_diagonal]; exact hp.ne'
    simpa only [A, Matrix.det_diagonal, abs_of_pos hp] using
      Real.smul_map_diagonal_volume_pi hdet
  have hm : Measurable (fun u => exp (score w u / 2)) :=
    ((ratio_measurable.comp (show Measurable (fun u : Fin (n + 1) → ℝ =>
      fun j => u j / w j) by fun_prop)).div_const _).exp
  have he (t : Fin (n + 1) → ℝ) : score w (A t) = ratio t := by
    unfold score
    congr 1
    funext j
    rw [hA, mul_div_cancel_left₀ _ (hw j).ne']
  have hs : A ⁻¹' cube n d ⊆ box w := by
    intro t ht j hj
    have h : d < A t j ∧ A t j ≤ 1 := ht j hj
    rw [hA] at h
    exact ⟨pos_of_mul_pos_right (hd.trans h.1) (hw j).le,
      (le_div_iff₀ (hw j)).mpr ((mul_comm _ _).le.trans h.2)⟩
  obtain ⟨hint, hbound⟩ := uniform_moment_le hw
  conv_lhs => rw [← hmap]
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hp.le,
    smul_eq_mul, setIntegral_map (cube_measurable d) hm.aestronglyMeasurable
      A.continuous_of_finiteDimensional.aemeasurable]
  simp_rw [he]
  exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set hint
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    (Filter.Eventually.of_forall fun _ => @hs _)) hp.le).trans hbound

/-- Choose a single array shared across all vertices. Estimate the retained volume
per colour before taking the k-th power, allowing a larger cutoff d. -/
theorem choose_uniforms {V : Type*} [Fintype V] (w : Fin k → V → Fin (n + 1) → ℝ)
    (hw : ∀ i x j, 0 < w i x j) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hsize : ((n : ℝ) + 1) * d ≤ 1 / 14)
    (hbudget : (Fintype.card V : ℝ) * (15 / 4) ^ k < (13 / 14) ^ k * exp (419 * k / 200)) :
    ∃ u : Fin k → Fin (n + 1) → ℝ, (∀ i, u i ∈ cube n d) ∧
      ∀ x, ∑ i, score (w i x) (u i) ≤ 419 * k / 100 := by
  let μ : Measure (Fin (n + 1) → ℝ) := volume.restrict (cube n d)
  have : IsFiniteMeasure μ := by
    constructor
    simp only [μ, Measure.restrict_apply_univ, cube_volume]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  let ν := Measure.pi (fun _ : Fin k => μ)
  have hmass : (13 / 14) ^ k ≤ ν.real Set.univ := by
    rw [measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
    simp only [μ, Measure.restrict_apply_univ, cube_volume, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hd1), prod_const, card_univ, Fintype.card_fin]
    apply pow_le_pow_left₀ (by norm_num)
    have h := one_add_mul_le_pow (a := -d) (by linarith) (n + 1)
    push_cast at h
    rw [← sub_eq_add_neg] at h
    linarith
  let f (x : V) (u : Fin k → Fin (n + 1) → ℝ) :=
    ∏ i, exp (score (w i x) (u i) / 2)
  have hf (x : V) : Integrable (f x) ν :=
    Integrable.fintype_prod (μ := fun _ : Fin k => μ)
      (f := fun i u => exp (score (w i x) u / 2))
      (fun i => (score_int (hw i x) hd).integrable)
  have hf' (x : V) : (∫ u, f x u ∂ν) ≤ (15 / 4) ^ k := by
    unfold f ν
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin k => μ)
      (fun i u => exp (score (w i x) u / 2))]
    calc
      _ ≤ ∏ _i : Fin k, (15 / 4 : ℝ) :=
        prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (exp_pos _).le)
          (fun i _ => score_bound (hw i x) hd)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  have hsum : (∫ u, ∑ x, f x u ∂ν) < (13 / 14) ^ k * exp (419 * k / 200) := by
    rw [integral_finsetSum _ (fun i _ => hf i)]
    refine lt_of_le_of_lt (sum_le_sum (fun i _ => hf' i)) ?_
    simpa using hbudget
  by_contra hn
  have hu : ∀ᵐ u ∂ν, ∀ i, u i ∈ cube n d :=
    Measure.ae_pi_le_pi (Filter.eventually_pi (p := fun _ u => u ∈ cube n d)
      (fun _ => ae_restrict_mem (cube_measurable d)))
  have lower : ∀ᵐ u ∂ν, exp (419 * k / 200) ≤ ∑ x, f x u := by
    filter_upwards [hu] with u h
    have hx : ¬ ∀ x, ∑ i, score (w i x) (u i) ≤ 419 * k / 100 :=
      fun h' => hn ⟨u, h, h'⟩
    push Not at hx
    obtain ⟨x, hx⟩ := hx
    refine le_trans ?_ (single_le_sum (f := fun y => f y u)
      (fun y _ => prod_nonneg fun _ _ => (exp_pos _).le) (mem_univ x))
    unfold f
    rw [← Real.exp_sum, ← Finset.sum_div, Real.exp_le_exp]
    linarith
  have hi := integral_mono_ae (integrable_const _)
    (integrable_finsetSum _ fun i _ => hf i) lower
  rw [integral_const, smul_eq_mul] at hi
  exact hsum.not_ge ((mul_le_mul_of_nonneg_right hmass (exp_pos _).le).trans hi)

/-- Reading the score as total mass divided by maximum mass. The equivalence
allows the vertex type to live in any universe. -/
lemma score_max {V : Type*} [Fintype V] (e : V ≃ Fin (n + 1))
    {w u : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j) (hu : ∀ j, 0 < u j)
    (a : V → ℝ) (ha : ∀ z, a z = (w (e z) / u (e z)) ^ 2) :
    ∃ z, (∀ y, a y ≤ a z) ∧ ∑ y, a y = a z * score w u := by
  let t (j) := u j / w j
  have ht (j) : 0 < t j := div_pos (hu j) (hw j)
  have ha' (z) : a z = (t (e z))⁻¹ ^ 2 := by rw [ha]; simp [t]
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty t
  let z := e.symm i
  have hz : e z = i := e.apply_symm_apply _
  refine ⟨z, ?_, ?_⟩
  · intro y
    rw [ha', ha', hz]
    apply pow_le_pow_left₀ (inv_nonneg.mpr (ht _).le)
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (ht i) (hi ▸ inf'_le t (mem_univ (e y)))
  · change ∑ y, a y = a z * ∑ j, (univ.inf' univ_nonempty t / t j) ^ 2
    rw [← Equiv.sum_comp e (fun j => (univ.inf' univ_nonempty t / t j) ^ 2),
      Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    rw [ha', ha', hi, hz]
    have h := ht i
    have h' := ht (e y)
    field_simp

end
end Erdos609Moment
