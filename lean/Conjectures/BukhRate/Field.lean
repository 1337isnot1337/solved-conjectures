import Conjectures.PlaneRigidity.OAI.Analysis.PlaneSpectrum.Ergodicity
import Conjectures.PlaneRigidity.OAI.Analysis.PlaneSpectrum.Carriers
import Conjectures.PlaneRigidity.Erdos173.Template.Transcendental

/-!
# Rigidity over a common plane field

The rigidity theorem of OpenAI, extended by Plasma AI, treats the algebraic closure of `ℚ(x)`
for one real `x`. Here we pass to a countable field `E` that contains such a closure for each of
its real elements. If a vector `v` is fixed by the rotations with coefficients in `E` and is
orthogonal to all vectors on which the translations by `E` act continuously, then `v` is
orthogonal to all of its nonzero translates.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace
open OAI.PlaneFiveColor.Spectral OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors

namespace BukhRate

/-- The algebraic closure of `ℚ(x)`, as a carrier for the rigidity theorem. -/
@[instance_reducible] def carrier (x : ℝ) : Carrier :=
  open Classical in
  if h : IsAlgebraic ℚ x then algebraicCarrier else carrierOf x (Erdos173.templateProperty_fieldOf h)

theorem carrier_of_algebraic {x : ℝ} (h : IsAlgebraic ℚ x) : carrier x = algebraicCarrier :=
  dite_eq_left h

theorem carrier_of_transcendental {x : ℝ} (h : ¬ IsAlgebraic ℚ x) :
    carrier x = carrierOf x (Erdos173.templateProperty_fieldOf h) := dite_eq_right h

theorem mem_carrier (x : ℝ) : (x : ℂ) ∈ (carrier x).E := by
  by_cases h : IsAlgebraic ℚ x
  · rw [carrier_of_algebraic h]
    exact ofReal_mem_algebraicCarrier h
  · rw [carrier_of_transcendental h]
    exact ofReal_mem_carrierOf x _

theorem algebraic_le_carrier (x : ℝ) : algebraicCarrier.E ≤ (carrier x).E := by
  by_cases h : IsAlgebraic ℚ x
  · rw [carrier_of_algebraic h]
  · rw [carrier_of_transcendental h]
    intro z hz
    have hz' : IsAlgebraic ℚ z := mem_algebraicClosure_iff.mp hz
    change z ∈ fieldOf x
    simp only [fieldOf, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact hz'.extendScalars (algebraMap ℚ (IntermediateField.adjoin ℚ {(x : ℂ)})).injective

theorem sqrt_mem_carrier (t : ℝ) : ((Real.sqrt t : ℝ) : ℂ) ∈ (carrier t).E := by
  let := carrier t
  have h : t ∈ (carrier t).F := by simpa using Carrier.re_mem (mem_carrier t)
  exact Carrier.ofReal_mem (Carrier.sqrt_mem h)

/-- A countable subfield of the complex plane which is the complexification of its real part and
contains the algebraic closure of `ℚ(x)` for each of its real elements `x`. -/
structure PlaneField where
  /-- The field. -/
  E : IntermediateField ℚ ℂ
  countable : Countable E
  mem_iff : ∀ z : ℂ, z ∈ E ↔ ((z.re : ℝ) : ℂ) ∈ E ∧ ((z.im : ℝ) : ℂ) ∈ E
  closed : ∀ x : ℝ, (x : ℂ) ∈ E → (carrier x).E ≤ E

namespace PlaneField

variable (P : PlaneField)

theorem algebraic_le : algebraicCarrier.E ≤ P.E :=
  (algebraic_le_carrier 0).trans (P.closed 0 (by simp))

theorem ratCast_mem (q : ℚ) : ((q : ℝ) : ℂ) ∈ P.E := by
  simp

theorem I_mem : Complex.I ∈ P.E := (P.mem_iff _).mpr (by simp)

theorem norm_mem {z : ℂ} (hz : z ∈ P.E) : ((‖z‖ : ℝ) : ℂ) ∈ P.E := by
  obtain ⟨hr, hi⟩ := (P.mem_iff z).mp hz
  have h : ‖z‖ = Real.sqrt (z.re * z.re + z.im * z.im) := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  rw [h]
  refine P.closed (z.re * z.re + z.im * z.im) ?_ (sqrt_mem_carrier _)
  push_cast
  exact P.E.add_mem (P.E.mul_mem hr hr) (P.E.mul_mem hi hi)

/-- The unit complex numbers in the field, as a subgroup of the circle. -/
def unitGroup : Subgroup Circle where
  carrier := {u | (u : ℂ) ∈ P.E}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; simpa using P.E.mul_mem ha hb
  inv_mem' := by intro a ha; simpa using P.E.inv_mem ha

/-- The unit complex numbers in the field. -/
abbrev Unit : Type := P.unitGroup

variable {P}

/-- The rotation coefficient. -/
def coeff (u : P.Unit) : P.E := ⟨u.1, u.2⟩

theorem coeff_ne_zero (u : P.Unit) : coeff u ≠ 0 := by
  intro h
  exact Circle.coe_ne_zero u.1 (congrArg Subtype.val h)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : Multiplicative P.E →* unitary (H →L[ℂ] H))

/-- The inclusion of a subfield. -/
def incl (A : IntermediateField ℚ ℂ) (h : A ≤ P.E) (a : A) : P.E := ⟨a, h a.2⟩

/-- Restriction of a representation to the translations of a subfield. -/
def res (A : IntermediateField ℚ ℂ) (h : A ≤ P.E) : Multiplicative A →* unitary (H →L[ℂ] H) where
  toFun a := U (Multiplicative.ofAdd (incl A h a.toAdd))
  map_one' := map_one U
  map_mul' a b := map_mul U (Multiplicative.ofAdd (incl A h a.toAdd))
    (Multiplicative.ofAdd (incl A h b.toAdd))

/-- The vectors on which a subfield acts continuously. -/
def part (A : IntermediateField ℚ ℂ) (h : A ≤ P.E) : Submodule ℂ H := space (res U A h)

instance (A : IntermediateField ℚ ℂ) (h : A ≤ P.E) : CompleteSpace (part U A h) :=
  (isClosed_space (res U A h)).completeSpace_coe

theorem mem_part (A : IntermediateField ℚ ℂ) (h : A ≤ P.E) (v : H) :
    v ∈ part U A h ↔ Tendsto (fun a : A => op U (incl A h a) v) (𝓝 0) (𝓝 v) := Iff.rfl

omit [CompleteSpace H] in
theorem tendsto_incl {A B : IntermediateField ℚ ℂ} (hc : A ≤ B) :
    Tendsto (fun a : A => (⟨a.1, hc a.2⟩ : B)) (𝓝 0) (𝓝 0) := by
  rw [tendsto_subtype_rng]
  exact continuous_subtype_val.tendsto (0 : A)

theorem part_le (A B : IntermediateField ℚ ℂ) (h : A ≤ P.E) (h' : B ≤ P.E) (hc : A ≤ B) :
    part U B h' ≤ part U A h := by
  intro v hv
  have h1 : Tendsto (fun b : B => op U (incl B h' b) v) (𝓝 0) (𝓝 v) := hv
  have h2 := h1.comp (tendsto_incl hc)
  have h3 : (fun b : B => op U (incl B h' b) v) ∘ (fun a : A => (⟨a.1, hc a.2⟩ : B)) =
      fun a : A => op U (incl A h a) v := rfl
  rw [h3] at h2
  exact h2

variable (W : P.Unit → unitary (H →L[ℂ] H))
  (hcov : ∀ k a w, (W k : H →L[ℂ] H) (op U a w) = op U (coeff k * a) ((W k : H →L[ℂ] H) w))

/-- The rotations of a carrier. -/
def rot (c : Carrier) (h : c.E ≤ P.E) (k : @K c) : P.Unit := ⟨k.1, h k.2⟩

include hcov in
/-- The projection to the continuous vectors of a carrier commutes with its rotations. -/
theorem projection_fixed (c : Carrier) (h : c.E ≤ P.E) (v : H)
    (hfix : ∀ k, (W k : H →L[ℂ] H) v = v) (k : @K c) :
    (W (rot c h k) : H →L[ℂ] H) ((part U c.E h).starProjection v) =
      (part U c.E h).starProjection v :=
  letI := c
  projection_covariance_fixed (res U c.E h) (W (rot c h k))
    (Homeomorph.mulLeft₀ (kCoeff k) (kCoeff_ne_zero k)) (mul_zero _)
    (fun a w => hcov (rot c h k) (incl c.E h a) w) v (hfix _)

include hcov in
/-- A fixed vector orthogonal to the continuous vectors of a carrier is orthogonal to its
nonzero translates by that carrier. -/
theorem carrier_orthogonal (c : Carrier) (h : c.E ≤ P.E) (w : H) (hw : w ∈ (part U c.E h)ᗮ)
    (hfix : ∀ k : @K c, (W (rot c h k) : H →L[ℂ] H) w = w) (z : c.E) (hz : z ≠ 0) :
    ⟪w, op U (incl c.E h z) w⟫_ℂ = 0 :=
  letI := c
  residual_fourier (res U c.E h) (fun k => W (rot c h k)) (fun k a w => hcov (rot c h k) (incl c.E h a) w)
    w hw hfix z hz

theorem inner_op (a b : P.E) (v w : H) : ⟪op U a v, op U b w⟫_ℂ = ⟪v, op U (b - a) w⟫_ℂ := by
  have h : op U b w = op U a (op U (b - a) w) := by rw [← op_add]; congr 1; abel_nf
  rw [h]
  exact Unitary.inner_map_map (U (Multiplicative.ofAdd a)) v _

/-- A vector orthogonal to its nonzero translates by a carrier is orthogonal to every vector
on which the algebraic numbers act continuously. -/
theorem orthogonal_algebraic (A : IntermediateField ℚ ℂ) (h : A ≤ P.E)
    (hc : algebraicCarrier.E ≤ A) (w : H)
    (hw : ∀ z : A, z ≠ 0 → ⟪w, op U (incl A h z) w⟫_ℂ = 0) :
    w ∈ (part U algebraicCarrier.E P.algebraic_le)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro q hq
  by_cases hw0 : w = 0
  · simp [hw0]
  let a : ℕ → algebraicCarrier.E := fun n => ((n : ℚ) + 1)⁻¹ • 1
  have hval (n : ℕ) : ((a n : algebraicCarrier.E) : ℂ) = ((n : ℂ) + 1)⁻¹ := by
    simp [a, Algebra.smul_def]
  have ha0 : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    simp only [hval]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  let e : ℕ → H := fun n => ((‖w‖ : ℂ)⁻¹) • op U (incl _ P.algebraic_le (a n)) w
  have hnw : (‖w‖ : ℂ) ≠ 0 := by simpa using hw0
  have hon : Orthonormal ℂ e := by
    constructor
    · intro n
      simp only [e, norm_smul, norm_op, norm_inv, Complex.norm_real, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)
    · intro m n hmn
      have hne : a n - a m ≠ 0 := by
        intro h0
        have h1 : ((a n : algebraicCarrier.E) : ℂ) = a m := by
          rw [sub_eq_zero.mp h0]
        rw [hval, hval, inv_inj, add_left_inj] at h1
        exact hmn (by exact_mod_cast h1.symm)
      have hz := hw ⟨(a n - a m : algebraicCarrier.E), hc (a n - a m).2⟩
        (fun h0 => hne (Subtype.ext (congrArg (fun t : A => (t : ℂ)) h0)))
      simp only [e, inner_smul_left, inner_smul_right, inner_op]
      have he : incl _ P.algebraic_le (a n) - incl _ P.algebraic_le (a m) =
          incl A h ⟨(a n - a m : algebraicCarrier.E), hc (a n - a m).2⟩ := Subtype.ext rfl
      rw [he, hz]
      simp
  have hs := (hon.inner_products_summable q).tendsto_atTop_zero
  have h1 : Tendsto (fun n => ⟪e n, q⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (Real.continuous_sqrt.tendsto 0).comp hs
    simpa [Function.comp_def, Real.sqrt_sq] using this
  have h2 : Tendsto (fun n => ⟪op U (incl _ P.algebraic_le (a n)) w, q⟫_ℂ) atTop (𝓝 0) := by
    have h3 := h1.const_mul (‖w‖ : ℂ)
    rw [mul_zero] at h3
    refine h3.congr fun n => ?_
    simp only [e, inner_smul_left, map_inv₀, Complex.conj_ofReal]
    rw [← mul_assoc, mul_inv_cancel₀ hnw, one_mul]
  have hq' : Tendsto (fun n => op U (incl _ P.algebraic_le (a n)) q) atTop (𝓝 q) :=
    ((mem_part U _ _ q).mp hq).comp ha0
  have h4 : Tendsto (fun n => ⟪op U (incl _ P.algebraic_le (a n)) w,
      op U (incl _ P.algebraic_le (a n)) q - q⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h5 : Tendsto (fun n => ‖w‖ * ‖op U (incl _ P.algebraic_le (a n)) q - q‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp hq').const_mul ‖w‖
      simpa using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h5
    exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_op])
  have h6 := h4.add h2
  rw [add_zero] at h6
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h6
  rw [← inner_add_right, sub_add_cancel, inner_op, sub_self, op_zero]

/-- A vector on which each carrier acts continuously is continuous for the whole field. -/
theorem mem_space_of_forall (p : H)
    (hp : ∀ (x : ℝ) (hx : (x : ℂ) ∈ P.E), p ∈ part U (carrier x).E (P.closed x hx)) :
    p ∈ space U := by
  rw [mem_space, Metric.tendsto_nhds_nhds]
  intro ε hε
  have h0 := (mem_part U _ _ p).mp (part_le U _ _ P.algebraic_le (P.closed 0 (by simp))
    (algebraic_le_carrier 0) (hp 0 (by simp)))
  obtain ⟨δ, hδ, h0⟩ := Metric.tendsto_nhds_nhds.mp h0 (ε / 3) (by positivity)
  -- one coordinate, in the direction `d = 1` or `d = i`
  have key (s : ℝ) (hs : (s : ℂ) ∈ P.E) (d : ℂ) (hd : d ∈ algebraicCarrier.E) (hd1 : ‖d‖ = 1) :
      ∃ (r : ℚ) (hr : (s - (r : ℝ) : ℂ) * d ∈ P.E), |s - r| < δ / 4 ∧
        dist (op U ⟨_, hr⟩ p) p < ε / 3 := by
    obtain ⟨η, hη, h1⟩ := Metric.tendsto_nhds_nhds.mp ((mem_part U _ _ p).mp (hp s hs)) (ε / 3)
      (by positivity)
    obtain ⟨r, hr⟩ := exists_rat_near s (show 0 < min η (δ / 4) by positivity)
    have hmem : (s - (r : ℝ) : ℂ) * d ∈ (carrier s).E := by
      refine mul_mem (sub_mem (mem_carrier s) ?_) (algebraic_le_carrier s hd)
      simp
    refine ⟨r, P.closed s hs hmem, hr.trans_le (min_le_right _ _), ?_⟩
    refine h1 (x := ⟨_, hmem⟩) ?_
    rw [Subtype.dist_eq]
    change dist ((s - (r : ℝ) : ℂ) * d) 0 < η
    rw [dist_zero_right, norm_mul, hd1, mul_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact hr.trans_le (min_le_left _ _)
  refine ⟨δ / 2, by positivity, fun {z} hz => ?_⟩
  obtain ⟨hr, hi⟩ := (P.mem_iff z).mp z.2
  have hIalg : Complex.I ∈ algebraicCarrier.E :=
    mem_algebraicClosure_iff.mpr (isAlgebraic_iff_isIntegral.mpr (Complex.isIntegral_I ℚ))
  obtain ⟨a, ha, ha1, ha2⟩ := key _ hr 1 algebraicCarrier.E.one_mem (by simp)
  obtain ⟨b, hb, hb1, hb2⟩ := key _ hi Complex.I hIalg (by simp)
  have hab : ((a : ℝ) : ℂ) + (b : ℝ) * Complex.I ∈ algebraicCarrier.E := by
    refine add_mem ?_ (mul_mem ?_ hIalg) <;> simp
  have hz0 : ‖(z : ℂ)‖ < δ / 2 := by
    rw [Subtype.dist_eq] at hz
    simpa using hz
  have h3 : dist (op U (incl _ P.algebraic_le ⟨_, hab⟩) p) p < ε / 3 := by
    refine h0 (x := ⟨_, hab⟩) ?_
    rw [Subtype.dist_eq]
    change dist (((a : ℝ) : ℂ) + (b : ℝ) * Complex.I) 0 < δ
    rw [dist_zero_right]
    have e : ((a : ℝ) : ℂ) + (b : ℝ) * Complex.I =
        (z : ℂ) - ((((z : ℂ).re - a : ℝ) : ℂ) + (((z : ℂ).im - b : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [e]
    have n1 : ‖(((z : ℂ).re - a : ℝ) : ℂ)‖ < δ / 4 := by rwa [Complex.norm_real]
    have n2 : ‖(((z : ℂ).im - b : ℝ) : ℂ) * Complex.I‖ < δ / 4 := by
      rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    calc _ ≤ ‖(z : ℂ)‖ + (‖(((z : ℂ).re - a : ℝ) : ℂ)‖ +
          ‖(((z : ℂ).im - b : ℝ) : ℂ) * Complex.I‖) :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ < δ := by linarith
  have hsum : z = (⟨_, ha⟩ : P.E) + ((⟨_, hb⟩ : P.E) + incl _ P.algebraic_le ⟨_, hab⟩) := by
    apply Subtype.ext
    apply Complex.ext <;> simp [incl]
  have t (x y : P.E) : dist (op U (x + y) p) p ≤ dist (op U x p) p + dist (op U y p) p := by
    rw [op_add]
    calc _ ≤ dist (op U x (op U y p)) (op U x p) + dist (op U x p) p := dist_triangle _ _ _
      _ = _ := by rw [dist_op, add_comm]
  rw [hsum]
  calc _ ≤ _ + (_ + _) := (t _ _).trans (by gcongr; exact t _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by ring

include hcov in
/-- **Rigidity over the field.** A vector fixed by all rotations and orthogonal to the continuous
vectors is orthogonal to its nonzero translates. -/
theorem residual (v : H) (hv : v ∈ (space U)ᗮ) (hfix : ∀ k, (W k : H →L[ℂ] H) v = v)
    (z : P.E) (hz : z ≠ 0) : ⟪v, op U z v⟫_ℂ = 0 := by
  let S := part U algebraicCarrier.E P.algebraic_le
  let p := S.starProjection v
  have hproj (x : ℝ) (hx : (x : ℂ) ∈ P.E) :
      p = (part U (carrier x).E (P.closed x hx)).starProjection v := by
    let T := part U (carrier x).E (P.closed x hx)
    have h1 : T.starProjection v ∈ S := part_le U _ _ _ _ (algebraic_le_carrier x)
      (T.starProjection_apply_mem v)
    have h2 : v - T.starProjection v ∈ Sᗮ :=
      orthogonal_algebraic U (carrier x).E (P.closed x hx) (algebraic_le_carrier x) _
        (carrier_orthogonal U W hcov (carrier x) (P.closed x hx) _
          (T.sub_starProjection_mem_orthogonal v)
          (fun k => by rw [map_sub, hfix, projection_fixed U W hcov _ _ v hfix]))
    exact (Submodule.eq_starProjection_of_mem_orthogonal h1 h2)
  have hp : p ∈ space U := mem_space_of_forall U p fun x hx => by
    rw [hproj x hx]
    exact Submodule.starProjection_apply_mem _ v
  have hp0 : p = 0 := by
    have h1 : ⟪v, p⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).mp hv p hp
    have h2 : ⟪v - p, p⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp (S.sub_starProjection_mem_orthogonal v) p
        (S.starProjection_apply_mem v)
    rw [inner_sub_left, h1, zero_sub, neg_eq_zero] at h2
    exact inner_self_eq_zero.mp h2
  have hz' : (z : ℂ) ≠ 0 := fun h => hz (Subtype.ext h)
  have hr : ((‖(z : ℂ)‖ : ℝ) : ℂ) ∈ P.E := P.norm_mem z.2
  have hn : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simpa using hz'
  let c := carrier ‖(z : ℂ)‖
  let r : c.E := ⟨_, mem_carrier _⟩
  have hu : ‖(z : ℂ) / (‖(z : ℂ)‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz')]
  let u : P.Unit := ⟨⟨_, mem_sphere_zero_iff_norm.mpr hu⟩, P.E.div_mem z.2 hr⟩
  have hv' : v ∈ (part U c.E (P.closed _ hr))ᗮ := by
    have h1 := (part U c.E (P.closed _ hr)).sub_starProjection_mem_orthogonal v
    rwa [← hproj _ hr, hp0, sub_zero] at h1
  have h1 := carrier_orthogonal U W hcov c (P.closed _ hr) v hv' (fun k => hfix _) r
    (fun h => hn (congrArg Subtype.val h))
  have h2 := hcov u (incl c.E (P.closed _ hr) r) v
  have h3 : coeff u * incl c.E (P.closed _ hr) r = z := by
    apply Subtype.ext
    change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) * (‖(z : ℂ)‖ : ℂ) = z
    exact div_mul_cancel₀ _ hn
  rw [hfix, h3] at h2
  rw [← h2]
  have h4 := Unitary.inner_map_map (W u) v (op U (incl c.E (P.closed _ hr) r) v)
  rw [hfix] at h4
  exact h4.trans h1

end PlaneField

end BukhRate
