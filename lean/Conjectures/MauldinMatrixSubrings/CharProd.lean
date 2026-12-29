import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Characteristic functions of products

For a list of finite measures on the line, `charP l c` is the integral of `exp (i c x₁ ⋯ x_k)`
against the product measure. The order of the list does not matter, the measures can be decomposed
into pieces, and repeated use of the Cauchy–Schwarz inequality replaces each variable by the
difference of two independent copies.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

/-- The integral of `exp (i c x₁ ⋯ x_k)` against the product of the measures in the list. -/
def charP : List (FiniteMeasure ℝ) → ℝ → ℂ
  | [], c => Complex.exp (c * Complex.I)
  | ν :: l, c => ∫ x, charP l (c * x) ∂(ν : Measure ℝ)

/-- The product of the total masses. -/
def massP (l : List (FiniteMeasure ℝ)) : ℝ := (l.map fun ν => (ν.mass : ℝ)).prod

@[simp] theorem massP_nil : massP [] = 1 := rfl

@[simp] theorem massP_cons (ν : FiniteMeasure ℝ) (l) : massP (ν :: l) = ν.mass * massP l := by
  simp [massP]

theorem massP_nonneg (l) : 0 ≤ massP l := by
  induction l with
  | nil => simp
  | cons ν l ih => rw [massP_cons]; positivity

theorem massP_perm {l l' : List (FiniteMeasure ℝ)} (h : l.Perm l') : massP l = massP l' :=
  (h.map _).prod_eq

theorem massP_le_one {l : List (FiniteMeasure ℝ)} (h : ∀ ν ∈ l, ν.mass ≤ 1) : massP l ≤ 1 := by
  induction l with
  | nil => simp
  | cons ν l ih =>
    rw [massP_cons]
    refine (mul_le_mul (by exact_mod_cast h ν (by simp) : (ν.mass : ℝ) ≤ 1)
      (ih fun μ hμ => h μ (by simp [hμ])) (massP_nonneg l) zero_le_one).trans_eq (one_mul 1)

theorem mass_real (ν : FiniteMeasure ℝ) : (ν : Measure ℝ).real univ = ν.mass := rfl

theorem norm_charP_le_and (l : List (FiniteMeasure ℝ)) :
    (∀ c, ‖charP l c‖ ≤ massP l) ∧ Continuous (charP l) := by
  induction l with
  | nil =>
    refine ⟨fun c => by simp [charP, Complex.norm_exp_ofReal_mul_I], ?_⟩
    change Continuous fun c : ℝ => Complex.exp (c * Complex.I)
    fun_prop
  | cons ν l ih =>
    constructor
    · intro c
      refine (norm_integral_le_of_norm_le_const (C := massP l)
        (Eventually.of_forall fun x => ih.1 _)).trans (le_of_eq ?_)
      rw [massP_cons, mass_real, mul_comm]
    · change Continuous fun c => ∫ x, charP l (c * x) ∂(ν : Measure ℝ)
      have := ih.2
      refine continuous_of_dominated (bound := fun _ => massP l) (fun c => ?_)
        (fun c => Eventually.of_forall fun x => ih.1 _) (integrable_const _)
        (Eventually.of_forall fun x => by fun_prop)
      exact (this.comp (by fun_prop : Continuous fun x : ℝ => c * x)).aestronglyMeasurable

theorem norm_charP_le (l : List (FiniteMeasure ℝ)) (c : ℝ) : ‖charP l c‖ ≤ massP l :=
  (norm_charP_le_and l).1 c

@[fun_prop]
theorem continuous_charP (l : List (FiniteMeasure ℝ)) : Continuous (charP l) :=
  (norm_charP_le_and l).2

theorem integrable_charP (l : List (FiniteMeasure ℝ)) (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) :
    Integrable (fun x => charP l (c * x)) μ :=
  Integrable.of_bound (by fun_prop : Continuous fun x => charP l (c * x)).aestronglyMeasurable
    (massP l) (Eventually.of_forall fun x => norm_charP_le l _)

theorem charP_cons (ν : FiniteMeasure ℝ) (l) (c : ℝ) :
    charP (ν :: l) c = ∫ x, charP l (c * x) ∂(ν : Measure ℝ) := rfl

theorem charP_perm {l l' : List (FiniteMeasure ℝ)} (h : l.Perm l') : charP l = charP l' := by
  induction h with
  | nil => rfl
  | cons ν _ ih => funext c; simp only [charP_cons, ih]
  | swap μ ν l =>
    funext c
    simp only [charP_cons]
    rw [integral_integral_swap]
    · simp only [mul_right_comm]
    · refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) (massP l)
        (Eventually.of_forall fun x => norm_charP_le l _)
      fun_prop
  | trans _ _ h1 h2 => exact h1.trans h2

theorem charP_append_cons (l l' : List (FiniteMeasure ℝ)) (ν : FiniteMeasure ℝ) :
    charP (l ++ ν :: l') = charP (ν :: (l ++ l')) := charP_perm List.perm_middle

/-- Adding factors supported in `[1, L]` cannot increase a bound valid on a range of constants. -/
theorem norm_charP_append_le {L B : ℝ} (hL : 1 ≤ L) {l : List (FiniteMeasure ℝ)} {c : ℝ}
    (l' : List (FiniteMeasure ℝ)) (h1 : ∀ ν ∈ l', ν.mass ≤ 1)
    (hs : ∀ ν ∈ l', (ν : Measure ℝ) (Icc 1 L)ᶜ = 0) (hB : 0 ≤ B)
    (h : ∀ u ∈ Icc 1 (L ^ l'.length), ‖charP l (c * u)‖ ≤ B) : ‖charP (l' ++ l) c‖ ≤ B := by
  induction l' generalizing c with
  | nil => simpa using h 1 (by simp)
  | cons ν l' ih =>
    rw [List.cons_append, charP_cons]
    have hae : ∀ᵐ x ∂(ν : Measure ℝ), ‖charP (l' ++ l) (c * x)‖ ≤ B := by
      have : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc 1 L := by
        rw [ae_iff]; exact hs ν (by simp)
      filter_upwards [this] with x hx
      refine ih (fun μ hμ => h1 μ (by simp [hμ])) (fun μ hμ => hs μ (by simp [hμ])) fun u hu => ?_
      rw [mul_assoc]
      refine h _ ⟨one_le_mul_of_one_le_of_one_le hx.1 hu.1, ?_⟩
      rw [List.length_cons, pow_succ']
      exact mul_le_mul hx.2 hu.2 (by linarith [hu.1]) (by linarith)
    refine (norm_integral_le_of_norm_le_const hae).trans ?_
    rw [mass_real]
    exact mul_le_of_le_one_right hB (by exact_mod_cast h1 ν (by simp))

/-- Replacing one measure by a smaller one of nearly the same mass, in every position. -/
theorem norm_charP_sub_le {α : Type*} (M N : α → FiniteMeasure ℝ) (R : α → FiniteMeasure ℝ)
    (hadd : ∀ a, M a = N a + R a) (hM : ∀ a, (M a).mass ≤ 1) {β : ℝ}
    (hR : ∀ a, ((R a).mass : ℝ) ≤ β) (l : List α) (c : ℝ) :
    ‖charP (l.map M) c - charP (l.map N) c‖ ≤ l.length * β := by
  have hN : ∀ a, (N a).mass ≤ 1 := fun a => by
    refine le_trans ?_ (hM a)
    rw [hadd, FiniteMeasure.mass, FiniteMeasure.mass, FiniteMeasure.coeFn_add]; simp
  have hR0 : ∀ a, 0 ≤ β := fun a => (NNReal.coe_nonneg _).trans (hR a)
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, charP_cons]
    have e : ∫ x, charP (l.map M) (c * x) ∂(M a : Measure ℝ) -
        ∫ x, charP (l.map N) (c * x) ∂(N a : Measure ℝ) =
        ∫ x, (charP (l.map M) (c * x) - charP (l.map N) (c * x)) ∂(N a : Measure ℝ) +
          ∫ x, charP (l.map M) (c * x) ∂(R a : Measure ℝ) := by
      rw [integral_sub (integrable_charP _ _ _) (integrable_charP _ _ _), hadd a,
        FiniteMeasure.toMeasure_add,
        integral_add_measure (integrable_charP _ _ _) (integrable_charP _ _ _)]
      ring
    rw [e]
    have h1 := norm_integral_le_of_norm_le_const (μ := (N a : Measure ℝ))
      (Eventually.of_forall fun x => ih (c * x))
    have h2 := norm_integral_le_of_norm_le_const (μ := (R a : Measure ℝ)) (C := 1)
      (Eventually.of_forall fun x => (norm_charP_le (l.map M) (c * x)).trans
        (massP_le_one fun ν hν => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 hν; exact hM b))
    rw [mass_real] at h1 h2
    have h3 : (l.length * β) * ((N a).mass : ℝ) ≤ l.length * β :=
      mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (hR0 a)) (by exact_mod_cast hN a)
    refine (norm_add_le _ _).trans ?_
    rw [List.length_cons]; push_cast
    linarith [hR a]

/-- A bound for all choices of pieces gives the bound for the whole product. -/
theorem norm_charP_of_pieces {α ι : Type*} [Countable ι] (M : α → FiniteMeasure ℝ)
    (N : α → ι → FiniteMeasure ℝ)
    (hsum : ∀ a, (M a : Measure ℝ) = Measure.sum fun i => (N a i : Measure ℝ)) {θ c : ℝ}
    (l₂ : List α) : ∀ (l₁ : List (α × ι)), (∀ l' : List (α × ι), l'.map Prod.fst = l₂ →
      ‖charP ((l₁ ++ l').map fun p => N p.1 p.2) c‖ ≤ θ * massP ((l₁ ++ l').map fun p => N p.1 p.2)) →
      ‖charP (l₁.map (fun p => N p.1 p.2) ++ l₂.map M) c‖ ≤
        θ * massP (l₁.map (fun p => N p.1 p.2) ++ l₂.map M) := by
  induction l₂ with
  | nil => intro l₁ h; simpa using h [] rfl
  | cons a l₂ ih =>
    intro l₁ h
    set l₀ := l₁.map fun p => N p.1 p.2 with hl₀
    have hstep : ∀ i, ‖charP (N a i :: (l₀ ++ l₂.map M)) c‖ ≤
        θ * massP (N a i :: (l₀ ++ l₂.map M)) := by
      intro i
      have := ih (l₁ ++ [(a, i)]) fun l' hl' => by
        have := h ((a, i) :: l') (by simp [hl'])
        simpa using this
      rw [List.map_append, List.append_assoc] at this
      have hp : (N a i :: (l₀ ++ l₂.map M)).Perm (l₀ ++ N a i :: l₂.map M) :=
        List.perm_middle.symm
      rw [charP_perm hp, massP_perm hp]
      exact this
    rw [List.map_cons, charP_append_cons, massP_perm List.perm_middle, charP_cons]
    have hint : Integrable (fun x => charP (l₀ ++ l₂.map M) (c * x))
        (Measure.sum fun i => (N a i : Measure ℝ)) := by
      rw [← hsum]; exact integrable_charP _ _ _
    rw [hsum a, integral_sum_measure hint]
    have hmass : HasSum (fun i => ((N a i).mass : ℝ)) (M a).mass := by
      have h1 : ((M a).mass : ℝ≥0∞) = ∑' i, ((N a i).mass : ℝ≥0∞) := by
        simp only [FiniteMeasure.ennreal_mass]
        rw [hsum a, Measure.sum_apply _ MeasurableSet.univ]
      have h2 := ENNReal.summable (f := fun i => ((N a i).mass : ℝ≥0∞))
      have h3 : HasSum (fun i => (N a i).mass) (M a).mass := by
        rw [← ENNReal.hasSum_coe, h1]; exact h2.hasSum
      exact_mod_cast h3
    have hs := (hmass.mul_right (massP (l₀ ++ l₂.map M))).mul_left θ
    rw [massP_cons, ← hs.tsum_eq]
    refine tsum_of_norm_bounded hs.summable.hasSum fun i => ?_
    have := hstep i
    rwa [charP_cons, massP_cons] at this

theorem charP_smul {α : Type*} (m : α → ℝ≥0) (P : α → FiniteMeasure ℝ) (l : List α) (c : ℝ) :
    charP (l.map fun a => m a • P a) c = ((l.map fun a => (m a : ℝ)).prod : ℝ) * charP (l.map P) c := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, charP_cons, List.prod_cons, ih]
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, integral_const_mul,
      NNReal.smul_def, Complex.real_smul]
    push_cast; ring

/-! ### Differences -/

/-- The law of the difference of two independent variables. -/
def diffM (ν : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  ⟨((ν : Measure ℝ).prod ν).map fun p => p.1 - p.2, inferInstance⟩

theorem mass_diffM {ν : FiniteMeasure ℝ} (h : ν.mass = 1) : (diffM ν).mass = 1 := by
  have h1 : (ν : Measure ℝ) univ = 1 := by rw [← FiniteMeasure.ennreal_mass, h]; rfl
  rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass]
  change ((ν : Measure ℝ).prod ν).map (fun p => p.1 - p.2) univ = _
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, h1]
  simp

theorem charP_diffM (ν : FiniteMeasure ℝ) (c : ℝ) :
    charP [diffM ν] c = ((‖charP [ν] c‖ ^ 2 : ℝ) : ℂ) := by
  have hc : Continuous fun x : ℝ => Complex.exp (((c * x : ℝ) : ℂ) * Complex.I) := by fun_prop
  change ∫ x, Complex.exp (((c * x : ℝ) : ℂ) * Complex.I)
    ∂((ν : Measure ℝ).prod ν).map (fun p => p.1 - p.2) = _
  rw [integral_map (by fun_prop) hc.aestronglyMeasurable]
  have e : ∀ p : ℝ × ℝ, Complex.exp (((c * (p.1 - p.2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((c * p.1 : ℝ) : ℂ) * Complex.I) *
        conj (Complex.exp (((c * p.2 : ℝ) : ℂ) * Complex.I)) := fun p => by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  simp_rw [e]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (((c * x : ℝ) : ℂ) * Complex.I))
    (fun x : ℝ => conj (Complex.exp (((c * x : ℝ) : ℂ) * Complex.I))), integral_conj,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

theorem pow_integral_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℂ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) : ‖∫ x, f x ∂ν‖ ^ n ≤ ∫ x, ‖f x‖ ^ n ∂ν := by
  have h1 : Integrable (fun x => ‖f x‖) ν :=
    Integrable.of_bound hf.norm.aestronglyMeasurable C (Eventually.of_forall fun x => by simpa using hC x)
  have h2 : Integrable (fun x => ‖f x‖ ^ n) ν :=
    Integrable.of_bound (hf.norm.pow n).aestronglyMeasurable (C ^ n)
      (Eventually.of_forall fun x => by
        rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) n)
  calc _ ≤ (∫ x, ‖f x‖ ∂ν) ^ n := pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) n
    _ ≤ _ := (convexOn_pow n).map_integral_le (continuousOn_pow n) isClosed_Ici
        (Eventually.of_forall fun x => norm_nonneg _) h1 h2

theorem isProbabilityMeasure_of_mass {ν : FiniteMeasure ℝ} (h : ν.mass = 1) :
    IsProbabilityMeasure (ν : Measure ℝ) := ⟨by rw [← FiniteMeasure.ennreal_mass, h]; rfl⟩

theorem sq_charP_last (l : List (FiniteMeasure ℝ)) (hl : ∀ μ ∈ l, μ.mass = 1)
    (ν : FiniteMeasure ℝ) (c : ℝ) :
    ‖charP (l ++ [ν]) c‖ ^ 2 ≤ (charP (l ++ [diffM ν]) c).re := by
  induction l generalizing c with
  | nil =>
    rw [List.nil_append, List.nil_append, charP_diffM, Complex.ofReal_re]
  | cons μ l ih =>
    have := isProbabilityMeasure_of_mass (hl μ (by simp))
    rw [List.cons_append, List.cons_append, charP_cons, charP_cons]
    refine (pow_integral_le (f := fun x => charP (l ++ [ν]) (c * x)) (by fun_prop)
      (fun x => norm_charP_le _ _) 2).trans ?_
    have hi := integrable_charP (l ++ [diffM ν]) (μ : Measure ℝ) c
    have e : (∫ x, charP (l ++ [diffM ν]) (c * x) ∂(μ : Measure ℝ)).re =
        ∫ x, (charP (l ++ [diffM ν]) (c * x)).re ∂(μ : Measure ℝ) := (integral_re hi).symm
    rw [e]
    refine integral_mono ?_ hi.re fun x => ih (fun μ hμ => hl μ (by simp [hμ])) _
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      (massP (l ++ [ν]) ^ 2) (Eventually.of_forall fun x => ?_)
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_charP_le _ _) 2

/-- Repeated Cauchy–Schwarz: every variable is replaced by a difference of independent copies. -/
theorem pow_charP_le (l : List (FiniteMeasure ℝ)) (hl : ∀ μ ∈ l, μ.mass = 1) (c : ℝ) :
    ‖charP l c‖ ^ 2 ^ l.length ≤ (charP (l.map diffM) c).re ∨ l = [] := by
  induction l generalizing c with
  | nil => exact Or.inr rfl
  | cons ν l ih =>
    left
    have hν := isProbabilityMeasure_of_mass (hl ν (by simp))
    have hl' : ∀ μ ∈ l, μ.mass = 1 := fun μ hμ => hl μ (by simp [hμ])
    rcases eq_or_ne l [] with rfl | hne
    · have := sq_charP_last [] (by simp) ν c
      simpa using this
    have ih' := fun c => (ih hl' c).resolve_right hne
    have hld : ∀ μ ∈ l.map diffM, μ.mass = 1 := fun μ hμ => by
      obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hμ; exact mass_diffM (hl' κ hκ)
    have h1 : ‖charP (ν :: l) c‖ ^ 2 ^ l.length ≤ (charP (ν :: l.map diffM) c).re := by
      rw [charP_cons, charP_cons]
      refine (pow_integral_le (f := fun x => charP l (c * x)) (by fun_prop)
        (fun x => norm_charP_le _ _) _).trans ?_
      have hi := integrable_charP (l.map diffM) (ν : Measure ℝ) c
      have e : (∫ x, charP (l.map diffM) (c * x) ∂(ν : Measure ℝ)).re =
          ∫ x, (charP (l.map diffM) (c * x)).re ∂(ν : Measure ℝ) := (integral_re hi).symm
      rw [e]
      refine integral_mono ?_ hi.re fun x => ih' _
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (massP l ^ 2 ^ l.length) (Eventually.of_forall fun x => ?_)
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_charP_le _ _) _
    have hp : ∀ κ : FiniteMeasure ℝ, (κ :: l.map diffM).Perm (l.map diffM ++ [κ]) := fun κ =>
      (List.perm_append_singleton _ _).symm
    calc ‖charP (ν :: l) c‖ ^ 2 ^ (ν :: l).length
        = (‖charP (ν :: l) c‖ ^ 2 ^ l.length) ^ 2 := by
          rw [List.length_cons, pow_succ, pow_mul]
      _ ≤ (charP (ν :: l.map diffM) c).re ^ 2 := by gcongr
      _ ≤ ‖charP (ν :: l.map diffM) c‖ ^ 2 := by
          rw [← sq_abs]; gcongr; exact Complex.abs_re_le_norm _
      _ ≤ _ := by
          rw [charP_perm (hp ν), List.map_cons, charP_perm (hp (diffM ν))]
          exact sq_charP_last _ hld ν c

/-! ### Scaling and the product measure -/

/-- The law of `r X`. -/
def scaleM (r : ℝ) (ν : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  ⟨(ν : Measure ℝ).map fun x => r * x, inferInstance⟩

theorem charP_scale {α : Type*} (r : α → ℝ) (P : α → FiniteMeasure ℝ) (l : List α) (c : ℝ) :
    charP (l.map fun a => scaleM (r a) (P a)) c = charP (l.map P) (c * (l.map r).prod) := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, charP_cons, List.prod_cons]
    change ∫ x, _ ∂((P a : Measure ℝ).map fun x => r a * x) = _
    rw [integral_map (by fun_prop) (by fun_prop : Continuous fun x =>
      charP (l.map fun a => scaleM (r a) (P a)) (c * x)).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ih]; congr 1; ring

theorem charP_ofFn {n : ℕ} (ν : Fin n → FiniteMeasure ℝ) (c : ℝ) :
    charP (List.ofFn ν) c = ∫ x : Fin n → ℝ, Complex.exp (((c * ∏ i, x i : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi fun i => (ν i : Measure ℝ) := by
  induction n generalizing c with
  | zero =>
    have h : (Measure.pi fun i => (ν i : Measure ℝ)) univ = 1 := by rw [Measure.pi_univ]; simp
    simp [charP, Measure.real, h]
  | succ n ih =>
    rw [List.ofFn_succ, charP_cons]
    have mp := measurePreserving_piFinSuccAbove (fun i => (ν i : Measure ℝ)) 0
    rw [← mp.symm.integral_comp (MeasurableEquiv.measurableEmbedding _), integral_prod]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ih]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ, mul_assoc]
    · refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1
        (Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I])
      have : Continuous fun p : ℝ × (Fin n → ℝ) =>
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p := by
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
        exact Continuous.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_fst continuous_snd
      fun_prop

end

end MauldinMatrixSubrings
