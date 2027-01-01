import Conjectures.PlanarShortWindows.Fluctuation
import Conjectures.PlanarShortWindows.Size

/-! # Fluctuations for a single walk

Equation (18) of the written proof and the law of its second coordinate. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ}

/-- The second coordinate in (18). -/
noncomputable def flu (n m : ℕ) (ω : Steps) : ℝ :=
  √(Real.log m / Real.log n) * (Real.log (R n m ω / max (F n m ω : ℝ) 1) - π * loc n ω / Real.log m)

lemma measurable_triple (n m : ℕ) {α : Type*} [MeasurableSpace α] (f : ℕ → ℕ → ℕ → α) :
    Measurable fun ω => f (R n m ω) (F n m ω) (loc n ω) := by
  have : Dep (n + m) fun ω => f (R n m ω) (F n m ω) (loc n ω) := fun ω ω' h => by
    beta_reduce
    rw [dep_R n m ω ω' h, dep_F n m ω ω' h, (dep_loc n).mono (Nat.le_add_right n m) ω ω' h]
  exact this.measurable

/-- **Theorem 3**, equation (18). -/
theorem fluctuations [l.IsCountablyGenerated] (h : Win l n m)
    (hL : Tendsto (fun i => Real.log (n i) / Real.log (m i) ^ 2) l (𝓝 0)) :
    TendstoInDistribution (fun i ω => (En' (n i) ω, flu (n i) (m i) ω)) l
      (fun q : ℝ × ℝ => (q.1, √(2 * q.1) * q.2)) (fun _ => W) ((expMeasure 1).prod (gaussianReal 0 1)) := by
  have h1 := joint_time h hL
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ × ℝ := fun n m ρ f k => (π * k / Real.log n,
    √(Real.log m / Real.log n) * (Real.log (ρ / max (f : ℝ) 1) - π * k / Real.log m))
  have h2 : ∀ i, Measure.map (fun p : Steps × Steps => (En (n i) p.2, fluct (n i) (m i) (rng (m i) p.1) p.2)) W2 =
      Measure.map (fun ω => (En' (n i) ω, flu (n i) (m i) ω)) W := fun i =>
    (one_walk_map (n i) (m i) (f (n i) (m i))).symm
  exact ⟨fun i => (measurable_triple (n i) (m i) (f (n i) (m i))).aemeasurable, h1.aemeasurable_limit,
    h1.tendsto.congr fun i => Subtype.ext (h2 i)⟩

/-- The Laplace law with density `e^{-|x|}/2`. -/
noncomputable def laplace : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-|x|) / 2)

lemma laplace_pieces (v : ℝ) :
    IntegrableOn (fun x : ℝ => Complex.exp (Complex.I * (v * x : ℝ)) * (Real.exp (-|x|) / 2 : ℝ)) (Iic 0) ∧
    IntegrableOn (fun x : ℝ => Complex.exp (Complex.I * (v * x : ℝ)) * (Real.exp (-|x|) / 2 : ℝ)) (Ioi 0) ∧
    ∫ x in Iic (0 : ℝ), Complex.exp (Complex.I * (v * x : ℝ)) * (Real.exp (-|x|) / 2 : ℝ) = 1 / (1 + Complex.I * v) / 2 ∧
    ∫ x in Ioi (0 : ℝ), Complex.exp (Complex.I * (v * x : ℝ)) * (Real.exp (-|x|) / 2 : ℝ) = 1 / (1 - Complex.I * v) / 2 := by
  have e1 : EqOn (fun x : ℝ => Complex.exp (Complex.I * (v * x : ℝ)) * (Real.exp (-|x|) / 2 : ℝ))
      (fun x : ℝ => Complex.exp ((1 + Complex.I * v) * x) / 2) (Iic 0) := fun x hx => by
    beta_reduce
    rw [abs_of_nonpos hx, neg_neg]; push_cast
    rw [mul_div_assoc', ← Complex.exp_add]; congr 2; ring
  have e2 : EqOn (fun x : ℝ => Complex.exp (Complex.I * (v * x : ℝ)) * (Real.exp (-|x|) / 2 : ℝ))
      (fun x : ℝ => Complex.exp ((-1 + Complex.I * v) * x) / 2) (Ioi 0) := fun x hx => by
    beta_reduce
    rw [abs_of_pos hx]; push_cast
    rw [mul_div_assoc', ← Complex.exp_add]; congr 2; ring
  have r1 : 0 < (1 + Complex.I * v).re := by simp
  have r2 : (-1 + Complex.I * v).re < 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Iic r1 0).div_const 2) e1.symm measurableSet_Iic)
  · exact (IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Ioi r2 0).div_const 2) e2.symm measurableSet_Ioi)
  · rw [setIntegral_congr_fun measurableSet_Iic e1, integral_div, integral_exp_mul_complex_Iic r1]; simp
  · rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_div, integral_exp_mul_complex_Ioi r2]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show (-1 + Complex.I * (v : ℂ)) = -(1 - Complex.I * v) by ring, neg_div_neg_eq]

lemma laplace_integral (v : ℝ) : ∫ x, Complex.exp (Complex.I * (v * x : ℝ)) ∂laplace = 1 / (1 + (v ^ 2 : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := laplace_pieces v
  have hm : Measurable fun x : ℝ => Real.exp (-|x|) / 2 := by fun_prop
  have h5 : ∫ x, Complex.exp (Complex.I * (v * x : ℝ)) ∂laplace =
      ∫ x : ℝ, Complex.exp (Complex.I * (v * x : ℝ)) * (Real.exp (-|x|) / 2 : ℝ) := by
    unfold laplace
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_comm]
  have hu : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [h5, ← setIntegral_univ, ← hu, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2, h3, h4]
  have h6 : (1 + Complex.I * (v : ℂ)) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h7 : (1 - Complex.I * (v : ℂ)) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h8 : (1 + Complex.I * (v : ℂ)) * (1 - Complex.I * v) = 1 + (v ^ 2 : ℝ) := by
    push_cast; linear_combination -(v : ℂ) ^ 2 * Complex.I_sq
  rw [← h8]; field_simp; ring

instance : IsProbabilityMeasure laplace := by
  have h1 := laplace_integral 0
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const] at h1
  norm_num at h1
  have h2 : laplace.real univ = 1 := by exact_mod_cast h1
  exact ⟨by rw [← ENNReal.toReal_eq_one_iff]; exact h2⟩

/-- **Theorem 3**: the second marginal has density `e^{-|x|}/2`. -/
theorem laplace_marginal :
    ((expMeasure 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => √(2 * q.1) * q.2) = laplace := by
  have hm : Measurable fun q : ℝ × ℝ => √(2 * q.1) * q.2 := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := (expMeasure 1).prod (gaussianReal 0 1)) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun v => ?_)
  have h1 := mixed_transform 0 v
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, zero_mul, zero_add] at h1
  have h2 := laplace_integral v
  have h3 := charFun_one laplace measurable_id v
  rw [Measure.map_id] at h3
  rw [charFun_one _ hm, h1, h3]; exact h2.symm

end PlanarShortWindows
