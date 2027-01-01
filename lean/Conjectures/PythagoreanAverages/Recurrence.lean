import Conjectures.PythagoreanAverages.PretAction

/-!
# Pythagorean averages: reduction of recurrence to the pretentious factor

For a set `E` whose indicator satisfies condition (C), the averages of the measures of the
Pythagorean intersections differ by a null sequence from the averages for the conditional
expectation of the indicator on the pretentious factor.  The theorem on pretentious actions then
bounds the latter from below for infinitely many lengths.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
open OAI.EuclideanFiveColor.BoundedMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The forms `m n`, `m² - n²`, `m² + n²`. -/
def rowOne : Fin 3 → Quad := ![.mul, .sub, .add]

/-- The forms `m n`, `m² - n²`, `m² - 4 n²`. -/
def rowTwo : Fin 3 → Quad := ![.mul, .sub, .sub4]

theorem rowOne_injective : Function.Injective rowOne := by decide

theorem rowTwo_injective : Function.Injective rowTwo := by decide

theorem rowOne_slope (j : Fin 3) : (rowOne j).slope ≤ 1 := by revert j; decide

theorem rowTwo_slope (j : Fin 3) : (rowTwo j).slope ≤ 2 := by revert j; decide

theorem rowTwo_ne (j : Fin 3) : rowTwo j ≠ .add := by revert j; decide

/-- The average over `1 ≤ n < m ≤ N` of the measures
`μ(T_{2mn}⁻¹ E ∩ T_{m²-n²}⁻¹ E ∩ T_{m²+n²}⁻¹ E)`. -/
def pythAvg (A : MultAction μ) (E : Set X) (N : ℕ) : ℝ :=
  ((tri 1 N).card : ℝ)⁻¹ * ∑ x ∈ tri 1 N,
    μ.real (A.T (2 * x.1 * x.2).toPNat' ⁻¹' E ∩ A.T (x.1 ^ 2 - x.2 ^ 2).toPNat' ⁻¹' E ∩
      A.T (x.1 ^ 2 + x.2 ^ 2).toPNat' ⁻¹' E)

theorem CondC.op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Rep H} {f : H} (h : CondC U f) (g : PosRat) : CondC U (U.op g f) :=
  h.of_le fun a b => by rw [op_comm U a g, op_comm U b g, ← map_sub, norm_op]

theorem specMeasure_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Rep H) (f : H) (g : PosRat) : specMeasure U (U.op g f) = specMeasure U f := by
  refine (IsSpec.eq_specMeasure U ⟨inferInstance, fun r => ?_⟩).symm
  rw [(isSpec_specMeasure U f).coeff, op_comm U r g, inner_op]

namespace MultAction

variable [IsProbabilityMeasure μ] (A : MultAction μ)

/-- The conditional expectation of the indicator of `E` on the pretentious factor, as a function
with values in `[0, 1]` that is measurable with respect to the factor. -/
theorem exists_condExp_version (hFKM : FKMTheorem) {E : Set X} (hE : MeasurableSet E) :
    ∃ h : X → ℝ, Measurable[A.pretFactor] h ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ 1) ∧
      ∫ x, h x ∂μ = μ.real E ∧
      ((proj A.rep (l2 μ (chi E hE)) measurableSet_pretSet : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x => (h x : ℂ) := by
  classical
  set I : X → ℝ := E.indicator fun _ => 1 with hI
  have hIi : Integrable I μ := (integrable_const _).indicator hE
  set e : X → ℝ := μ[I | A.pretFactor] with he
  have hem : Measurable[A.pretFactor] e := stronglyMeasurable_condExp.measurable
  have h0 : 0 ≤ᵐ[μ] e := condExp_nonneg (.of_forall fun x => Set.indicator_nonneg
    (fun _ _ => zero_le_one) x)
  have h1 : e ≤ᵐ[μ] fun _ => 1 := by
    have h2 : μ[I | A.pretFactor] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | A.pretFactor] :=
      condExp_mono hIi (integrable_const _) (.of_forall fun x =>
        Set.indicator_le_self' (fun _ _ => zero_le_one) x)
    rwa [condExp_const A.pretFactor_le] at h2
  have h2 : ∀ᵐ x ∂μ, max 0 (min 1 (e x)) = e x := by
    filter_upwards [h0, h1] with x h3 h4
    rw [min_eq_right h4]; exact max_eq_right h3
  refine ⟨fun x => max 0 (min 1 (e x)), ?_, fun x => le_max_left _ _,
    fun x => max_le zero_le_one (min_le_left _ _), ?_, ?_⟩
  · exact Measurable.max (@measurable_const _ _ _ A.pretFactor _)
      (Measurable.min (@measurable_const _ _ _ A.pretFactor _) hem)
  · rw [integral_congr_ae h2, he, integral_condExp A.pretFactor_le, hI, integral_indicator hE,
      setIntegral_const, smul_eq_mul, mul_one]
  · have h3 := A.condExp_ae_eq_proj hFKM (chi E hE)
    have h4 := Complex.ofRealCLM.comp_condExp_comm (m := A.pretFactor) hIi
    have h5 : (Complex.ofRealCLM ∘ I) = (chi E hE : X → ℂ) := by
      funext x
      by_cases hx : x ∈ E
      · simp [hI, hx, chi_mem hE hx]
      · simp [hI, hx, chi_notMem hE hx]
    rw [h5] at h4
    filter_upwards [h3, h4, h2] with x h6 h7 h8
    rw [h6, ← h7, h8]; rfl

/-- The product of the translates in one term of a triple average. -/
def trip (q : Fin 3 → Quad) (G : Fin 3 → Func X) (z : ℕ × ℕ) : Func X :=
  A.shift (pr ((q 0).val z.1 z.2)) (G 0) * A.shift (pr ((q 1).val z.1 z.2)) (G 1) *
    A.shift (pr ((q 2).val z.1 z.2)) (G 2)

omit [IsProbabilityMeasure μ] in
theorem tripleAvg_trip (q : Fin 3 → Quad) (c N : ℕ) (G : Fin 3 → Func X) :
    A.tripleAvg q c N (fun k => G k) =
      ((tri c N).card : ℂ)⁻¹ * ∑ z ∈ tri c N, ∫ x, A.trip q G z x ∂μ := by
  unfold tripleAvg
  congr 1
  refine sum_congr rfl fun z _ => integral_congr_ae (.of_forall fun x => ?_)
  simp only [Fin.prod_univ_three, T_eq_rat]; rfl

theorem integral_func_add (F G : Func X) :
    ∫ x, (F + G : Func X) x ∂μ = ∫ x, F x ∂μ + ∫ x, G x ∂μ :=
  integral_add (integrable μ F) (integrable μ G)

/-- The triple averages depend linearly on each function; this is the telescoping identity. -/
theorem tripleAvg_eq_add (q : Fin 3 → Quad) (c N : ℕ) (F H : Fin 3 → Func X) :
    A.tripleAvg q c N (fun k => F k) = A.tripleAvg q c N (fun k => H k) +
      (A.tripleAvg q c N (fun k => (![F 0 - H 0, F 1, F 2] : Fin 3 → Func X) k) +
      A.tripleAvg q c N (fun k => (![H 0, F 1 - H 1, F 2] : Fin 3 → Func X) k) +
      A.tripleAvg q c N (fun k => (![H 0, H 1, F 2 - H 2] : Fin 3 → Func X) k)) := by
  simp only [tripleAvg_trip]
  rw [← mul_add, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← integral_func_add, ← integral_func_add, ← integral_func_add]
  congr 2
  have e : ∀ r (P Q : Func X), A.shift r (P - Q) = A.shift r P - A.shift r Q := fun _ _ _ => rfl
  simp only [trip, Matrix.cons_val, e]
  ring_nf

/-- The integral of a product of two functions with pretentious spectrum and a function with mean
zero is zero. -/
theorem integral_trip_eq_zero (q : Fin 3 → Quad) {G : Fin 3 → Func X} (z : ℕ × ℕ)
    (h0 : NearConst A.rep (l2 μ (G 0))) (h1 : NearConst A.rep (l2 μ (G 1)))
    (hr : ∀ x, conj (G 0 x) = G 0 x) (hr' : ∀ x, conj (G 1 x) = G 1 x)
    (h2 : specMeasure A.rep (l2 μ (G 2)) pretSet = 0) (hFKM : FKMTheorem) :
    ∫ x, A.trip q G z x ∂μ = 0 := by
  have h3 := h0.op (pr ((q 0).val z.1 z.2))
  have h4 := h1.op (pr ((q 1).val z.1 z.2))
  rw [A.rep_l2] at h3 h4
  have h5 := A.nearConst_mul h3 h4
  have h6 : MeanZero A.rep (A.rep.op (pr ((q 2).val z.1 z.2)) (l2 μ (G 2))) :=
    meanZero_of_spec hFKM (by rw [specMeasure_op]; exact h2)
  rw [A.rep_l2] at h6
  rw [← inner_eq_zero_of_nearConst h5 h6, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [l2_ae μ (A.shift (pr ((q 0).val z.1 z.2)) (G 0) *
    A.shift (pr ((q 1).val z.1 z.2)) (G 1)), l2_ae μ (A.shift (pr ((q 2).val z.1 z.2)) (G 2))]
    with x h7 h8
  rw [h7, h8, RCLike.inner_apply]
  have h9 : conj ((A.shift (pr ((q 0).val z.1 z.2)) (G 0) *
      A.shift (pr ((q 1).val z.1 z.2)) (G 1) : Func X) x) =
      A.shift (pr ((q 0).val z.1 z.2)) (G 0) x * A.shift (pr ((q 1).val z.1 z.2)) (G 1) x := by
    rw [OAI.EuclideanFiveColor.BoundedMeasurable.mul_apply, _root_.map_mul]
    exact congrArg₂ _ (hr _) (hr' _)
  rw [h9, mul_comm]; rfl

theorem pr_two_mul {N : ℕ} {x : ℕ × ℕ} (hx : x ∈ tri 1 N) :
    pr (2 * x.1 * x.2) = pr 2 * pr (x.1 * x.2) := by
  have hx' := (mem_tri.mp hx).1
  rw [mul_assoc, pr_mul two_pos (Nat.mul_pos hx'.1.1 hx'.2.1)]

omit [IsProbabilityMeasure μ] in
/-- The averages of the intersections as averages of integrals of three functions. -/
theorem pythAvg_eq {E : Set X} (hE : MeasurableSet E) (N : ℕ) :
    A.tripleAvg rowOne 1 N
      (fun k => (![A.shift (pr 2) (chi E hE), chi E hE, chi E hE] : Fin 3 → Func X) k) =
      (pythAvg A E N : ℂ) := by
  rw [tripleAvg_trip, pythAvg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  set F := chi E hE
  set S := A.T (2 * x.1 * x.2).toPNat' ⁻¹' E ∩ A.T (x.1 ^ 2 - x.2 ^ 2).toPNat' ⁻¹' E ∩
    A.T (x.1 ^ 2 + x.2 ^ 2).toPNat' ⁻¹' E with hS
  have hSm : MeasurableSet S := (((A.preserves _).measurable hE).inter
    ((A.preserves _).measurable hE)).inter ((A.preserves _).measurable hE)
  have e : ∀ y, A.trip rowOne ![A.shift (pr 2) F, F, F] x y =
      ((S.indicator (fun _ => (1 : ℝ)) y : ℝ) : ℂ) := by
    intro y
    have e1 : A.trip rowOne ![A.shift (pr 2) F, F, F] x y =
        F (A.rat (pr 2) (A.rat (pr (x.1 * x.2)) y)) *
          F (A.rat (pr (x.1 ^ 2 - x.2 ^ 2)) y) * F (A.rat (pr (x.1 ^ 2 + x.2 ^ 2)) y) := rfl
    rw [e1, ← rat_mul_apply, ← pr_two_mul hx, ← T_eq_rat, ← T_eq_rat, ← T_eq_rat]
    by_cases h7 : A.T (2 * x.1 * x.2).toPNat' y ∈ E
    · by_cases h8 : A.T (x.1 ^ 2 - x.2 ^ 2).toPNat' y ∈ E
      · by_cases h9 : A.T (x.1 ^ 2 + x.2 ^ 2).toPNat' y ∈ E
        · rw [chi_mem hE h7, chi_mem hE h8, chi_mem hE h9,
            Set.indicator_of_mem (show y ∈ S from ⟨⟨h7, h8⟩, h9⟩)]; simp
        · rw [chi_notMem hE h9, Set.indicator_of_notMem fun h => h9 h.2]; simp
      · rw [chi_notMem hE h8, Set.indicator_of_notMem fun h => h8 h.1.2]; simp
    · rw [chi_notMem hE h7, Set.indicator_of_notMem fun h => h7 h.1.1]; simp
  rw [integral_congr_ae (.of_forall e), integral_complex_ofReal, integral_indicator hSm,
    setIntegral_const, smul_eq_mul, mul_one]

/-- A bounded real function with values in `[0, 1]` as a bounded complex function. -/
def realFunc (h : X → ℝ) (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) : Func X :=
  ⟨fun x => (h x : ℂ), Complex.measurable_ofReal.comp hm, 1, fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 x)]; exact h1 x⟩

/-- **Replacement by the conditional expectation.**  The averages of the Pythagorean
intersections differ by a null sequence from the averages for the conditional expectation of the
indicator on the pretentious factor. -/
theorem exists_pret_model (hFKM : FKMTheorem) {E : Set X} (hE : MeasurableSet E)
    (hC : CondC A.rep (l2 μ (chi E hE))) :
    ∃ h : X → ℝ, Measurable[A.pretFactor] h ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ 1) ∧
      ∫ x, h x ∂μ = μ.real E ∧
      Tendsto (fun N : ℕ => pythAvg A E N - ((tri 1 N).card : ℝ)⁻¹ * ∑ x ∈ tri 1 N,
        ∫ y, h (A.T (2 * x.1 * x.2).toPNat' y) * h (A.T (x.1 ^ 2 - x.2 ^ 2).toPNat' y) *
          h (A.T (x.1 ^ 2 + x.2 ^ 2).toPNat' y) ∂μ) atTop (𝓝 0) := by
  obtain ⟨h, hm, h0, h1, hint, hproj⟩ := A.exists_condExp_version hFKM hE
  refine ⟨h, hm, h0, h1, hint, ?_⟩
  have hm' : Measurable h := hm.mono A.pretFactor_le le_rfl
  set F : Func X := chi E hE
  set H : Func X := realFunc h hm' h0 h1
  have hH : l2 μ H = proj A.rep (l2 μ F) measurableSet_pretSet := by
    refine Lp.ext ?_
    filter_upwards [l2_ae μ H, hproj] with x h2 h3
    rw [h2, h3]; rfl
  have hD : l2 μ (F - H) = proj A.rep (l2 μ F) measurableSet_pretSet.compl := by
    rw [map_sub, hH, sub_eq_iff_eq_add, add_comm]
    exact (proj_add_compl _ _).symm
  have hHC : CondC A.rep (l2 μ H) := by rw [hH]; exact hC.of_le (norm_sub_proj_le _ _)
  have hDC : CondC A.rep (l2 μ (F - H)) := by rw [hD]; exact hC.of_le (norm_sub_proj_le _ _)
  have hDs : specMeasure A.rep (l2 μ (F - H)) pretSet = 0 := by
    rw [hD, specMeasure_proj, Measure.restrict_apply measurableSet_pretSet,
      Set.inter_compl_self, measure_empty]
  have hHn : NearConst A.rep (l2 μ H) := by
    refine nearConst_of_spec ?_
    rw [hH, specMeasure_proj, Measure.restrict_apply measurableSet_pretSet.compl,
      Set.compl_inter_self, measure_empty]
  set F₂ : Func X := A.shift (pr 2) F
  set H₂ : Func X := A.shift (pr 2) H
  have hH₂n : NearConst A.rep (l2 μ H₂) := by rw [← A.rep_l2]; exact hHn.op _
  have hH₂C : CondC A.rep (l2 μ H₂) := by rw [← A.rep_l2]; exact hHC.op _
  have hD₂ : F₂ - H₂ = A.shift (pr 2) (F - H) := rfl
  have hD₂C : CondC A.rep (l2 μ (F₂ - H₂)) := by rw [hD₂, ← A.rep_l2]; exact hDC.op _
  have hD₂s : specMeasure A.rep (l2 μ (F₂ - H₂)) pretSet = 0 := by
    rw [hD₂, ← A.rep_l2, specMeasure_op]; exact hDs
  have hreal : ∀ x, conj (H x) = H x := fun x => Complex.conj_ofReal _
  have t1 := A.tripleAvg_func hFKM (F := ![F₂ - H₂, F, F]) (i := 0) (j := 1) (by decide)
    hD₂C hC rowOne_injective rowOne_slope (by norm_num) (by decide) hD₂s
  have t2 := A.tripleAvg_func hFKM (F := ![H₂, F - H, F]) (i := 1) (j := 0) (by decide)
    hDC hH₂C rowOne_injective rowOne_slope (by norm_num) (by decide) hDs
  have t3 : ∀ N, A.tripleAvg rowOne 1 N (fun k => (![H₂, H, F - H] : Fin 3 → Func X) k) = 0 := by
    intro N
    rw [tripleAvg_trip, sum_eq_zero, mul_zero]
    intro z _
    exact A.integral_trip_eq_zero rowOne z hH₂n hHn (fun x => hreal _) hreal hDs hFKM
  have t4 : Tendsto (fun N => A.tripleAvg rowOne 1 N (fun k => (![F₂, F, F] : Fin 3 → Func X) k) -
      A.tripleAvg rowOne 1 N (fun k => (![H₂, H, H] : Fin 3 → Func X) k)) atTop (𝓝 0) := by
    rw [← add_zero (0 : ℂ)]
    refine (t1.add t2).congr fun N => ?_
    have := A.tripleAvg_eq_add rowOne 1 N ![F₂, F, F] ![H₂, H, H]
    simp only [Matrix.cons_val] at this
    rw [t3, add_zero] at this
    exact (sub_eq_iff_eq_add'.mpr this).symm
  have t5 := (Complex.continuous_re.tendsto 0).comp t4
  rw [Complex.zero_re] at t5
  refine t5.congr fun N => ?_
  have e1 := A.pythAvg_eq hE N
  simp only [Function.comp]
  rw [Complex.sub_re, e1, Complex.ofReal_re]
  congr 1
  rw [tripleAvg_trip, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have e : ∀ y, A.trip rowOne ![H₂, H, H] x y =
      ((h (A.T (2 * x.1 * x.2).toPNat' y) * h (A.T (x.1 ^ 2 - x.2 ^ 2).toPNat' y) *
        h (A.T (x.1 ^ 2 + x.2 ^ 2).toPNat' y) : ℝ) : ℂ) := by
    intro y
    rw [T_eq_rat, T_eq_rat, T_eq_rat, pr_two_mul hx, rat_mul_apply]
    push_cast; rfl
  rw [integral_congr_ae (.of_forall e), integral_complex_ofReal, Complex.ofReal_re]

end MultAction

end PythagoreanAverages

end
