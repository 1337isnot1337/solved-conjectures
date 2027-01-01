import Conjectures.PythagoreanAverages.Hypothesis

/-!
# Pythagorean averages: vanishing and recurrence under condition (C)

The vanishing theorem for the norm and for the integrals, the equivalence of aperiodicity with
orthogonality to the pretentious factor, and the positive limsup of the intersection averages.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal NNReal
open OAI.EuclideanFiveColor.BoundedMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An essentially bounded function agrees almost everywhere with a bounded measurable one. -/
theorem exists_func {F : X → ℂ} (hF : MemLp F ∞ μ) : ∃ G : Func X, F =ᵐ[μ] G := by
  classical
  obtain ⟨g, hg, hae⟩ := hF.aestronglyMeasurable
  set C : ℝ := (eLpNormEssSup F μ).toReal
  have hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C := by
    have h1 : eLpNormEssSup F μ ≠ ∞ := by
      rw [← eLpNorm_exponent_top hF.aestronglyMeasurable]; exact hF.eLpNorm_lt_top.ne
    filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := μ)] with x hx
    have h2 := ENNReal.toReal_mono h1 hx
    rwa [toReal_enorm] at h2
  have hm : MeasurableSet {x | ‖g x‖ ≤ C} := measurableSet_le hg.measurable.norm measurable_const
  refine ⟨⟨fun x => if ‖g x‖ ≤ C then g x else 0, Measurable.ite hm hg.measurable measurable_const,
    ⟨C, ENNReal.toReal_nonneg⟩, fun x => ?_⟩, ?_⟩
  · by_cases h : ‖g x‖ ≤ C
    · simp only [h, ite_true]; exact h
    · simp only [h, ite_false, norm_zero]; exact ENNReal.toReal_nonneg
  · filter_upwards [hae, hC] with x h1 h2
    rw [h1] at h2
    exact h1.trans (ite_eq_left h2).symm

/-- The two rows of polynomials and domains: `(m n, m² - n², m² + n²)` on `1 ≤ n < m ≤ N`, or any
permutation of `(m n, m² - n², m² - 4 n²)` on `1 ≤ 2 n < m ≤ N`. -/
inductive IsRow : (Fin 3 → Quad) → ℕ → Prop
  | first : IsRow rowOne 1
  | second (σ : Equiv.Perm (Fin 3)) : IsRow (rowTwo ∘ σ) 2

theorem IsRow.injective {q : Fin 3 → Quad} {c : ℕ} (h : IsRow q c) : Function.Injective q := by
  cases h with
  | first => exact rowOne_injective
  | second σ => exact rowTwo_injective.comp σ.injective

theorem IsRow.slope_le {q : Fin 3 → Quad} {c : ℕ} (h : IsRow q c) (j : Fin 3) :
    (q j).slope ≤ c := by
  cases h with
  | first => exact rowOne_slope j
  | second σ => exact rowTwo_slope _

theorem IsRow.le_two {q : Fin 3 → Quad} {c : ℕ} (h : IsRow q c) : c ≤ 2 := by
  cases h <;> norm_num

theorem IsRow.ne_add {q : Fin 3 → Quad} {c : ℕ} (h : IsRow q c) {j : Fin 3} (hj : j ≠ 2) :
    q j ≠ .add := by
  cases h with
  | first => revert j; decide
  | second σ => exact rowTwo_ne _

namespace MultAction

/-- A function is **aperiodic** if the `L²` averages of its translates along every arithmetic
progression of positive step converge to zero. -/
def IsAperiodic (A : MultAction μ) (F : X → ℂ) : Prop :=
  ∀ a : ℕ, 0 < a → ∀ b : ℕ, Tendsto (fun N : ℕ => eLpNorm (fun x =>
    (N : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, F (A.T (a * n + b).toPNat' x)) 2 μ) atTop (𝓝 0)

theorem conditionC_congr (A : MultAction μ) {F G : X → ℂ} (h : F =ᵐ[μ] G) :
    A.ConditionC F ↔ A.ConditionC G := by
  have key : ∀ {F G : X → ℂ}, F =ᵐ[μ] G → A.ConditionC F → A.ConditionC G := by
    intro F G h hF τ hτ
    obtain ⟨K, X₀, hK⟩ := hF τ hτ
    refine ⟨K, X₀, fun Y hY => ?_⟩
    obtain ⟨Q, hQ⟩ := hK Y hY
    refine ⟨Q, le_of_eq_of_le (sum_congr (filter_congr fun p _ => ?_) fun _ _ => rfl) hQ⟩
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    rw [eLpNorm_congr_ae]
    filter_upwards [A.ae_rat h (pr p), A.ae_rat h (Q j)] with x h1 h2
    rw [T_eq_rat, h1, h2]
  exact ⟨key h, key h.symm⟩

variable [IsProbabilityMeasure μ]

theorem conditionC_func (A : MultAction μ) (F : Func X) :
    A.ConditionC F ↔ CondC A.rep (l2 μ F) := by
  have hm : MemLp (F : X → ℂ) 2 μ := (memLp_congr_ae (l2_ae μ F)).mp (Lp.memLp _)
  rw [A.conditionC_iff hm]
  have h : hm.toLp F = l2 μ F :=
    Lp.ext (hm.coeFn_toLp.trans (l2_ae μ F).symm)
  rw [h]

theorem isAperiodic_func (A : MultAction μ) (F : Func X) :
    A.IsAperiodic F ↔ MeanZero A.rep (l2 μ F) := by
  refine forall₃_congr fun a _ b => ?_
  have h : ∀ N : ℕ, eLpNorm (fun x => (N : ℂ)⁻¹ * ∑ n ∈ Icc 1 N,
      F (A.T (a * n + b).toPNat' x)) 2 μ =
      ENNReal.ofReal ‖(N : ℝ)⁻¹ • ∑ n ∈ Icc 1 N, A.rep.op (pr (a * n + b)) (l2 μ F)‖ := by
    intro N
    have h1 : (N : ℝ)⁻¹ • ∑ n ∈ Icc 1 N, A.rep.op (pr (a * n + b)) (l2 μ F) =
        l2 μ ((N : ℂ)⁻¹ • ∑ n ∈ Icc 1 N, A.shift (pr (a * n + b)) F) := by
      have h2 : ∀ (z : ℂ) (G : Func X), l2 μ (z • G) = z • l2 μ G := fun _ _ => rfl
      rw [h2, l2_sum, sum_congr rfl fun n _ => A.rep_l2 _ F,
        show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.coe_smul]
      rfl
    rw [h1, norm_l2]
    refine eLpNorm_congr_ae (.of_forall fun x => ?_)
    rw [OAI.EuclideanFiveColor.BoundedMeasurable.smul_apply, sum_func_apply]
    simp only [T_eq_rat]; rfl
  simp only [h]
  rw [tendsto_zero_iff_norm_tendsto_zero, ← ENNReal.ofReal_zero]
  refine ⟨fun h1 => ?_, fun h1 => ENNReal.tendsto_ofReal h1⟩
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
  rw [ENNReal.toReal_ofReal le_rfl] at h2
  exact h2.congr fun N => ENNReal.toReal_ofReal (norm_nonneg _)

/-- **Aperiodicity is orthogonality to the pretentious factor.**  A bounded function is aperiodic
if and only if its conditional expectation on the pretentious factor vanishes. -/
theorem isAperiodic_iff (hFKM : FKMTheorem) (A : MultAction μ) {F : X → ℂ} (hF : MemLp F ∞ μ) :
    A.IsAperiodic F ↔ μ[F | A.pretFactor] =ᵐ[μ] 0 := by
  obtain ⟨F', h⟩ := exists_func hF
  have h1 : A.IsAperiodic F ↔ A.IsAperiodic F' := by
    refine forall₃_congr fun a _ b => ?_
    refine iff_of_eq (congrArg (fun f => Tendsto f atTop (𝓝 0)) (funext fun N => ?_))
    refine eLpNorm_congr_ae ?_
    have h2 : ∀ᵐ x ∂μ, ∀ n ∈ Icc 1 N, F (A.rat (pr (a * n + b)) x) =
        F' (A.rat (pr (a * n + b)) x) := (Finset.eventually_all _).mpr fun n _ => A.ae_rat h _
    filter_upwards [h2] with x h3
    rw [sum_congr rfl fun n hn => by rw [T_eq_rat, h3 n hn, ← T_eq_rat]]
  have h2 : μ[F | A.pretFactor] =ᵐ[μ] 0 ↔ μ[F' | A.pretFactor] =ᵐ[μ] 0 :=
    ⟨fun h3 => (condExp_congr_ae h).symm.trans h3, fun h3 => (condExp_congr_ae h).trans h3⟩
  rw [h1, h2, A.isAperiodic_func, A.condExp_eq_zero_iff hFKM]
  exact ⟨spec_of_meanZero, meanZero_of_spec hFKM⟩

/-- **Vanishing of the norm under condition (C).** -/
theorem tendsto_norm_avg (hFKM : FKMTheorem) (A : MultAction μ) {F G : X → ℂ}
    (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ) (hFC : A.ConditionC F) (hGC : A.ConditionC G)
    {q : Fin 3 → Quad} {c : ℕ} (hq : IsRow q c) (h : A.IsAperiodic F ∨ A.IsAperiodic G) :
    Tendsto (fun N => eLpNorm (A.avg q c N F G) 2 μ) atTop (𝓝 0) := by
  rw [A.isAperiodic_iff hFKM hF, A.isAperiodic_iff hFKM hG] at h
  obtain ⟨F', hF'⟩ := exists_func hF
  obtain ⟨G', hG'⟩ := exists_func hG
  have h1 : specMeasure A.rep (l2 μ F') pretSet = 0 ∨ specMeasure A.rep (l2 μ G') pretSet = 0 :=
    h.imp (fun h => (A.condExp_eq_zero_iff hFKM F').mp ((condExp_congr_ae hF').symm.trans h))
      fun h => (A.condExp_eq_zero_iff hFKM G').mp ((condExp_congr_ae hG').symm.trans h)
  have h2 := A.avgFunc_vanishing hFKM ((A.conditionC_func F').mp ((A.conditionC_congr hF').mp hFC))
    ((A.conditionC_func G').mp ((A.conditionC_congr hG').mp hGC)) hq.injective hq.slope_le
    hq.le_two (hq.ne_add (by decide)) (hq.ne_add (by decide)) h1
  have h3 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h3
  refine h3.congr fun N => ?_
  rw [norm_l2, funext (A.avgFunc_apply q c N F' G')]
  exact (eLpNorm_congr_ae (A.avg_congr q c N hF' hG')).symm

omit [IsProbabilityMeasure μ] in
theorem tripleAvg_congr (A : MultAction μ) (q : Fin 3 → Quad) (c N : ℕ) {F G : Fin 3 → X → ℂ}
    (h : ∀ k, F k =ᵐ[μ] G k) : A.tripleAvg q c N F = A.tripleAvg q c N G := by
  unfold tripleAvg
  congr 1
  refine sum_congr rfl fun z _ => integral_congr_ae ?_
  have h1 : ∀ᵐ x ∂μ, ∀ k, F k (A.T ((q k).val z.1 z.2).toPNat' x) =
      G k (A.T ((q k).val z.1 z.2).toPNat' x) := ae_all_iff.mpr fun k => by
    rw [T_eq_rat]; exact A.ae_rat (h k) _
  filter_upwards [h1] with x h2
  exact Finset.prod_congr rfl fun k _ => h2 k

/-- **Vanishing of the integrals under condition (C).**  One aperiodic function in a position
whose polynomial is not `m² + n²` suffices; in the second row every position is allowed. -/
theorem tendsto_tripleAvg (hFKM : FKMTheorem) (A : MultAction μ) {F : Fin 3 → X → ℂ}
    (hF : ∀ k, MemLp (F k) ∞ μ) (hFC : ∀ k, A.ConditionC (F k))
    {q : Fin 3 → Quad} {c : ℕ} (hq : IsRow q c) {i : Fin 3} (hi : q i ≠ .add)
    (h : A.IsAperiodic (F i)) : Tendsto (fun N => A.tripleAvg q c N F) atTop (𝓝 0) := by
  rw [A.isAperiodic_iff hFKM (hF i)] at h
  choose F' hF' using fun k => exists_func (hF k)
  obtain ⟨j, hij⟩ : ∃ j : Fin 3, i ≠ j :=
    (by decide : ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j) i
  have hC : ∀ k, CondC A.rep (l2 μ (F' k)) := fun k =>
    (A.conditionC_func (F' k)).mp ((A.conditionC_congr (hF' k)).mp (hFC k))
  have h1 := A.tripleAvg_func hFKM hij (hC i) (hC j) hq.injective hq.slope_le hq.le_two hi
    ((A.condExp_eq_zero_iff hFKM _).mp ((condExp_congr_ae (hF' i)).symm.trans h))
  exact h1.congr fun N => (A.tripleAvg_congr q c N hF').symm

theorem pythAvg_le_one (A : MultAction μ) (E : Set X) (N : ℕ) : pythAvg A E N ≤ 1 := by
  unfold pythAvg
  rw [inv_mul_eq_div]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (sum_le_card_nsmul _ _ 1 fun x _ => measureReal_le_one).trans ?_
  rw [nsmul_eq_mul, mul_one]

open scoped Classical in
/-- The averages on the pretentious factor are bounded below infinitely often. -/
theorem frequently_pret_avg (hFKM : FKMTheorem) (A : MultAction μ) (hFM : FMTheorem.{u_1})
    {h : X → ℝ} (hm : Measurable[A.pretFactor] h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1)
    (hint : 0 < ∫ x, h x ∂μ) :
    ∃ c > 0, ∃ᶠ N : ℕ in atTop, c ≤ ((tri 1 N).card : ℝ)⁻¹ * ∑ x ∈ tri 1 N,
        ∫ y, h (A.T (2 * x.1 * x.2).toPNat' y) * h (A.T (x.1 ^ 2 - x.2 ^ 2).toPNat' y) *
          h (A.T (x.1 ^ 2 + x.2 ^ 2).toPNat' y) ∂μ := by
  set δ := ∫ x, h x ∂μ
  let h' : A.FactorSpace → ℝ := h
  have hm' : Measurable h' := hm
  have hmp : MeasurePreserving A.toFactor μ A.factorMeasure := ⟨A.measurable_toFactor, rfl⟩
  have hL : MemLp h' ∞ A.factorMeasure := MemLp.of_bound hm'.aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  have hδ : ∫ y, h' y ∂A.factorMeasure = δ := by
    rw [factorMeasure, integral_map A.measurable_toFactor.aemeasurable hm'.aestronglyMeasurable]
    rfl
  have key := hFM A.FactorSpace A.factorMeasure (A.factorAction hFKM)
    (A.isPretentious_factorAction hFKM) h' hL (.of_forall h0) 1 1 one_pos one_pos (δ ^ 3 / 2)
    (by positivity)
  set S : Set (ℕ × ℕ) := _
  change 0 < upperDensity S at key
  let I : ℕ × ℕ → ℝ := fun x => ∫ y, h (A.T (2 * x.1 * x.2).toPNat' y) *
    h (A.T (x.1 ^ 2 - x.2 ^ 2).toPNat' y) * h (A.T (x.1 ^ 2 + x.2 ^ 2).toPNat' y) ∂μ
  have hI0 : ∀ x, 0 ≤ I x := fun x => integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _)
  have hS : ∀ x ∈ S, x.2 < x.1 ∧ δ ^ 3 / 2 ≤ I x := by
    rintro x ⟨h2, h3⟩
    constructor
    · simpa using h2
    · rw [hδ] at h3
      refine le_trans (by linarith) (h3.trans (le_of_eq ?_))
      have hmeas : ∀ n : ℕ+, Measurable fun y : A.FactorSpace => h' ((A.factorAction hFKM).T n y) :=
        fun n => hm'.comp ((A.factorAction hFKM).preserves n).measurable
      refine (integral_map A.measurable_toFactor.aemeasurable
        (((hmeas _).mul (hmeas _)).mul (hmeas _)).aestronglyMeasurable).trans ?_
      simp only [mul_one, one_mul]; rfl
  clear_value S
  set D := upperDensity S with hD
  refine ⟨δ ^ 3 / 2 * (D / 2), by positivity, ?_⟩
  have h4 : ∃ᶠ N : ℕ in atTop, D / 2 < (((box N).filter (· ∈ S)).card : ℝ) / (N : ℝ) ^ 2 := by
    have hlt : D / 2 < upperDensity S := by rw [← hD]; linarith
    unfold upperDensity at hlt
    refine frequently_lt_of_lt_limsup ?_ hlt
    exact (isBoundedUnder_of ⟨0, fun N => by positivity⟩ :
      IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le
  refine (h4.and_eventually (eventually_ge_atTop 6)).mono fun N hN => ?_
  obtain ⟨h5, h6⟩ := hN
  have h7 : (0 : ℝ) < (tri 1 N).card := by exact_mod_cast tri_nonempty (by norm_num) h6
  have h8 : ((tri 1 N).card : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast (card_le_card (tri_subset_box 1 N)).trans (card_box N).le
  rw [inv_mul_eq_div, le_div_iff₀ h7]
  have h9 : (box N).filter (· ∈ S) ⊆ tri 1 N := fun x hx => by
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx1, by have := (hS x hx2).1; omega⟩
  have h10 : D / 2 * (N : ℝ) ^ 2 ≤ ((box N).filter (· ∈ S)).card :=
    ((lt_div_iff₀ (h7.trans_le h8)).mp h5).le
  calc δ ^ 3 / 2 * (D / 2) * (tri 1 N).card ≤ δ ^ 3 / 2 * (D / 2) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = δ ^ 3 / 2 * (D / 2 * (N : ℝ) ^ 2) := by ring
    _ ≤ δ ^ 3 / 2 * ((box N).filter (· ∈ S)).card := mul_le_mul_of_nonneg_left h10 (by positivity)
    _ = ∑ x ∈ (box N).filter (· ∈ S), δ ^ 3 / 2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ (box N).filter (· ∈ S), I x := sum_le_sum fun x hx => (hS x (mem_filter.mp hx).2).2
    _ ≤ ∑ x ∈ tri 1 N, I x := sum_le_sum_of_subset_of_nonneg h9 fun x _ _ => hI0 x

/-- The averages of the intersections are bounded below infinitely often. -/
theorem frequently_pythAvg (hFKM : FKMTheorem) (hFM : FMTheorem.{u_1}) (A : MultAction μ)
    {E : Set X} (hE : MeasurableSet E) (hC : A.ConditionC (E.indicator fun _ => 1))
    (hpos : 0 < μ E) : ∃ c > 0, ∃ᶠ N : ℕ in atTop, c ≤ pythAvg A E N := by
  have h1 : (E.indicator fun _ => (1 : ℂ)) = chi E hE := by
    funext x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, chi_mem hE hx]
    · rw [Set.indicator_of_notMem hx, chi_notMem hE hx]
  rw [h1, A.conditionC_func] at hC
  obtain ⟨h, hm, h0, h1, hint, hlim⟩ := A.exists_pret_model hFKM hE hC
  obtain ⟨c, hc, hfr⟩ := A.frequently_pret_avg hFKM hFM hm h0 h1
    (by rw [hint]; exact ENNReal.toReal_pos hpos.ne' (measure_ne_top μ E))
  refine ⟨c / 2, by positivity, ?_⟩
  refine (hfr.and_eventually (hlim.eventually (lt_mem_nhds
    (show -(c / 2) < 0 by linarith)))).mono fun N hN => ?_
  linarith [hN.1, hN.2]

/-- **Recurrence under condition (C).**  If `μ(E) > 0` and the indicator of `E` satisfies
condition (C), the averages of the measures of the Pythagorean intersections have positive
limsup. -/
theorem limsup_pythAvg_pos (hFKM : FKMTheorem) (hFM : FMTheorem.{u_1}) (A : MultAction μ)
    {E : Set X} (hE : MeasurableSet E) (hC : A.ConditionC (E.indicator fun _ => 1))
    (hpos : 0 < μ E) : 0 < limsup (fun N : ℕ => pythAvg A E N) atTop := by
  obtain ⟨c, hc, hfr⟩ := A.frequently_pythAvg hFKM hFM hE hC hpos
  exact hc.trans_le (le_limsup_of_frequently_le hfr
    (isBoundedUnder_of ⟨1, fun N => A.pythAvg_le_one E N⟩))

end MultAction

end PythagoreanAverages

end
