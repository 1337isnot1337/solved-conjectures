import Conjectures.RigidFunctions.Graph
import Conjectures.RigidFunctions.Flow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The listed functions are rigid
-/

open NormedSpace
open scoped RealInnerProductSpace

namespace RigidFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
lemma GraphIsometric.symm {f g : E → ℝ} (h : GraphIsometric f g) : GraphIsometric g f :=
  h.map IsometryEquiv.symm

omit [InnerProductSpace ℝ E] in
/-- An isometry of the domain changes the graph by an isometry. -/
lemma graph_comp_isometry {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (U : E' ≃ᵢ E) (f : E → ℝ) : Nonempty (graph (fun x => f (U x)) ≃ᵢ graph f) := by
  refine ⟨⟨⟨fun p => ⟨pt (U p.1.fst) p.1.snd, p.2⟩,
    fun q => ⟨pt (U.symm q.1.fst) q.1.snd, ?_⟩, fun p => ?_, fun q => ?_⟩, ?_⟩⟩
  · change q.1.snd = f (U (U.symm q.1.fst))
    rw [U.apply_symm_apply]; exact q.2
  · exact Subtype.ext (sp_ext (U.symm_apply_apply _) rfl)
  · exact Subtype.ext (sp_ext (U.apply_symm_apply _) rfl)
  · refine Isometry.of_dist_eq fun p q => ?_
    change dist (pt (U p.1.fst) p.1.snd) (pt (U q.1.fst) q.1.snd) = dist p.1 q.1
    rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, U.dist_eq]

omit [InnerProductSpace ℝ E] in
lemma GraphIsometric.of_comp {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (U : E' ≃ᵢ E) {f g : E → ℝ} (h : GraphIsometric (fun x => f (U x)) (fun x => g (U x))) :
    GraphIsometric f g := by
  obtain ⟨e⟩ := h
  obtain ⟨a⟩ := graph_comp_isometry U f
  obtain ⟨b⟩ := graph_comp_isometry U g
  exact ⟨a.symm.trans (e.trans b)⟩

variable [FiniteDimensional ℝ E]

/-- The computation behind sufficiency. Let `F` be invariant along the unit vector `w`, and let
isometries of `E` that preserve `⟨w, ·⟩` multiply `F` by any positive number. Then stretching
`β ⟨w, ·⟩ + F` vertically does not change the graph up to an isometry. For `β = 0` the vector `w`
is not used. -/
theorem graphIsometric_stretch {w : E} {β : ℝ} (hw : ‖w‖ = 1 ∨ β = 0) {F : E → ℝ}
    (hFw : ‖w‖ = 1 → ∀ (s : ℝ) x, F (x + s • w) = F x)
    (hF : ∀ l : ℝ, 0 < l → ∃ (ρ : E ≃ₗᵢ[ℝ] E) (p : E), (∀ x, F (ρ x + p) = l * F x) ∧
      (‖w‖ = 1 → ∀ x, ⟪w, ρ x + p⟫ = ⟪w, x⟫)) (κ₁ κ₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    GraphIsometric (fun x => κ₂ + c * (β * ⟪w, x⟫ + F x)) (fun x => κ₁ + (β * ⟪w, x⟫ + F x)) := by
  set n₁ := √(1 + β ^ 2)
  set n₂ := √(1 + c ^ 2 * β ^ 2)
  have hn₁ : 0 < n₁ := Real.sqrt_pos.2 (by positivity)
  have hn₂ : 0 < n₂ := Real.sqrt_pos.2 (by positivity)
  have hs₁ : n₁ ^ 2 = 1 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hs₂ : n₂ ^ 2 = 1 + c ^ 2 * β ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨ρ, p, hρ, hρw⟩ := hF (n₂ / (c * n₁)) (by positivity)
  set C := (1 + c * β ^ 2) / (n₁ * n₂) with hC
  set S := (c - 1) * β / (n₁ * n₂) with hS
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    rw [hC, hS, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), mul_pow n₁, hs₁, hs₂]
    ring
  -- the rotation in the plane of `w` and the vertical direction
  let R : Sp E →ₗ[ℝ] Sp E :=
    { toFun := fun q => pt (q.fst + ((C - 1) * ⟪w, q.fst⟫ - S * q.snd) • w)
        (S * ⟪w, q.fst⟫ + C * q.snd)
      map_add' := fun q r => by
        refine sp_ext ?_ ?_
        · change (q.fst + r.fst) + ((C - 1) * ⟪w, q.fst + r.fst⟫ - S * (q.snd + r.snd)) • w =
            (q.fst + ((C - 1) * ⟪w, q.fst⟫ - S * q.snd) • w) +
              (r.fst + ((C - 1) * ⟪w, r.fst⟫ - S * r.snd) • w)
          rw [inner_add_right]; module
        · change S * ⟪w, q.fst + r.fst⟫ + C * (q.snd + r.snd) =
            (S * ⟪w, q.fst⟫ + C * q.snd) + (S * ⟪w, r.fst⟫ + C * r.snd)
          rw [inner_add_right]; ring
      map_smul' := fun s q => by
        refine sp_ext ?_ ?_
        · change s • q.fst + ((C - 1) * ⟪w, s • q.fst⟫ - S * (s * q.snd)) • w =
            s • (q.fst + ((C - 1) * ⟪w, q.fst⟫ - S * q.snd) • w)
          rw [real_inner_smul_right]; module
        · change S * ⟪w, s • q.fst⟫ + C * (s * q.snd) = s * (S * ⟪w, q.fst⟫ + C * q.snd)
          rw [real_inner_smul_right]; ring }
  have hCS0 : β = 0 → C = 1 ∧ S = 0 := by
    intro h0
    have e1 : n₁ = 1 := by simp only [n₁, h0]; norm_num
    have e2 : n₂ = 1 := by simp only [n₂, h0]; norm_num
    constructor
    · rw [hC, h0, e1, e2]; norm_num
    · rw [hS, h0]; norm_num
  have hRn : ∀ q, ‖R q‖ = ‖q‖ := fun q => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    change ‖q.fst + ((C - 1) * ⟪w, q.fst⟫ - S * q.snd) • w‖ ^ 2 +
      (S * ⟪w, q.fst⟫ + C * q.snd) ^ 2 = ‖q.fst‖ ^ 2 + q.snd ^ 2
    rcases hw with hw | h0
    · rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_comm w q.fst]
      linear_combination (⟪w, q.fst⟫ ^ 2 + q.snd ^ 2) * hCS
    · obtain ⟨h1, h2⟩ := hCS0 h0
      rw [h1, h2]; simp
  let D : Sp E →ₗ[ℝ] Sp E :=
    { toFun := fun q => pt (ρ q.fst) q.snd
      map_add' := fun q r => sp_ext (map_add ρ _ _) rfl
      map_smul' := fun s q => sp_ext (map_smul ρ _ _) rfl }
  have hDn : ∀ q, ‖D q‖ = ‖q‖ := fun q => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖ρ q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 = _
    rw [ρ.norm_map]
  let A₀ : Sp E →ₗᵢ[ℝ] Sp E := ⟨R ∘ₗ D, fun q => (hRn _).trans (hDn q)⟩
  let A := LinearIsometryEquiv.ofSurjective A₀ (LinearMap.injective_iff_surjective.1 A₀.injective)
  refine GraphIsometric.symm (nonempty_isometryEquiv A (R (pt p (-κ₁)) + pt 0 κ₂) fun q => ?_)
  have hval : A q + (R (pt p (-κ₁)) + pt 0 κ₂) = R (pt (ρ q.fst + p) (q.snd - κ₁)) + pt 0 κ₂ := by
    change R (D q) + _ = _
    rw [← add_assoc, ← map_add]
    congr 2
  rw [hval]
  set x := ρ q.fst + p
  set y := ⟪w, x⟫
  set z := q.snd - κ₁ with hz
  change q.snd = κ₁ + (β * ⟪w, q.fst⟫ + F q.fst) ↔ (S * y + C * z) + κ₂ =
    κ₂ + c * (β * ⟪w, x + ((C - 1) * y - S * z) • w + 0⟫ + F (x + ((C - 1) * y - S * z) • w + 0))
  rw [add_zero]
  have hl : F x = n₂ / (c * n₁) * F q.fst := hρ q.fst
  have hC' : C + c * β * S = n₂ / n₁ := by
    rw [hC, hS]; field_simp; linear_combination (-1 : ℝ) * hs₂
  have hS' : c * β * C - S = β * (n₂ / n₁) := by
    rw [hC, hS]; field_simp; linear_combination (-β) * hs₂
  have hn : n₂ / n₁ ≠ 0 := by positivity
  have hfin : (z = β * y + F q.fst) ↔ (S * y + C * z) + κ₂ =
      κ₂ + c * (β * (C * y - S * z) + n₂ / (c * n₁) * F q.fst) := by
    have hcl : c * (n₂ / (c * n₁) * F q.fst) = n₂ / n₁ * F q.fst := by field_simp
    constructor
    · intro h
      linear_combination (n₂ / n₁) * h + hC' * z - y * hS' - hcl
    · intro h
      refine mul_left_cancel₀ hn ?_
      linear_combination h - hC' * z + y * hS' + hcl
  rcases hw with hw | h0
  · have hy : y = ⟪w, q.fst⟫ := hρw hw q.fst
    have h2 : ⟪w, x + ((C - 1) * y - S * z) • w⟫ = C * y - S * z := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
      change y + _ = _
      ring
    rw [hFw hw, h2, hl, ← hfin, ← hy, hz, sub_eq_iff_eq_add']
  · obtain ⟨h1, h2⟩ := hCS0 h0
    have h3 : ((C - 1) * y - S * z) • w = 0 := by rw [h1, h2]; simp
    rw [h3, add_zero, hl]
    have h4 : (z = β * y + F q.fst) ↔ q.snd = κ₁ + (β * ⟪w, q.fst⟫ + F q.fst) := by
      rw [hz, h0, zero_mul, zero_mul, sub_eq_iff_eq_add']
    rw [← h4, hfin, h0, zero_mul, zero_mul]

/-- Vertical and horizontal stretching of an affine function. -/
lemma affine_graphIsometric (v : E) (κ₁ κ₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    GraphIsometric (fun x => κ₂ + c * ⟪v, x⟫) (fun x => κ₁ + ⟪v, x⟫) := by
  have h := graphIsometric_stretch (w := ‖v‖⁻¹ • v) (β := ‖v‖) (F := fun _ => 0) (by
      rcases eq_or_ne v 0 with rfl | hv
      · right; simp
      · left; exact norm_smul_inv_norm hv) (fun _ _ _ => rfl)
    (fun l _ => ⟨.refl ℝ E, 0, by simp, by simp⟩) κ₁ κ₂ hc
  have h1 : ∀ x : E, ‖v‖ * ⟪‖v‖⁻¹ • v, x⟫ + 0 = ⟪v, x⟫ := fun x => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_mul,
        add_zero]
  simpa only [h1] using h

/-- The isometry `(s, v) ↦ (s, σ v)`. -/
noncomputable def prodIsometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (σ : V →ₗᵢ[ℝ] V) : WithLp 2 (ℝ × V) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × V) :=
  let A₀ : WithLp 2 (ℝ × V) →ₗᵢ[ℝ] WithLp 2 (ℝ × V) :=
    { toFun := fun q => WithLp.toLp 2 (q.fst, σ q.snd)
      map_add' := fun q r => WithLp.ofLp_injective 2 (Prod.ext rfl (map_add σ _ _))
      map_smul' := fun s q => WithLp.ofLp_injective 2 (Prod.ext rfl (map_smul σ _ _))
      norm_map' := fun q => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖q.fst‖ ^ 2 + ‖σ q.snd‖ ^ 2 = _
        rw [σ.norm_map] }
  LinearIsometryEquiv.ofSurjective A₀ (LinearMap.injective_iff_surjective.1 A₀.injective)

lemma prodIsometry_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (σ : V →ₗᵢ[ℝ] V) (q : WithLp 2 (ℝ × V)) :
    prodIsometry σ q = WithLp.toLp 2 (q.fst, σ q.snd) := rfl

section Form

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `exp (t B)` for skew `B`, as an isometry. -/
noncomputable def expIsometry (B : V →L[ℝ] V) (hB : ∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) (t : ℝ) :
    V →ₗᵢ[ℝ] V :=
  ⟨(exp (t • B) : V →L[ℝ] V), fun x => by
    have h := norm_exp_apply (Ω := B) (ρ := 0) (fun x => by
      have := hB x x
      rw [real_inner_comm] at this
      rw [zero_mul]
      rw [real_inner_comm]
      linarith) t x
    simpa using h⟩

/-- Equation (6) of the written proof: the function `e^{ks} G(e^{sB} v)` is multiplied by any positive
number by an isometry `(s, v) ↦ (s + r, e^{-rB} v)`. -/
lemma screw_scale (B : V →L[ℝ] V) (hB : ∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) (G : V → ℝ) {k : ℝ}
    (hk : k ≠ 0) {l : ℝ} (hl : 0 < l) (q : WithLp 2 (ℝ × V)) :
    (fun q : WithLp 2 (ℝ × V) => Real.exp (k * q.fst) * G (exp (q.fst • B) q.snd))
      (prodIsometry (expIsometry B hB (-(Real.log l / k))) q + WithLp.toLp 2 (Real.log l / k, 0)) =
    l * (Real.exp (k * q.fst) * G (exp (q.fst • B) q.snd)) := by
  set r := Real.log l / k
  change Real.exp (k * (q.fst + r)) * G (exp ((q.fst + r) • B) (exp ((-r) • B) q.snd + 0)) = _
  have h1 : exp ((q.fst + r) • B) (exp ((-r) • B) q.snd) = exp (q.fst • B) q.snd := by
    have h0 := DFunLike.congr_fun (exp_add_smul B (q.fst + r) (-r)) q.snd
    rw [add_neg_cancel_right] at h0
    exact h0.symm
  have h2 : k * r = Real.log l := mul_div_cancel₀ _ hk
  rw [add_zero, h1, mul_add, Real.exp_add, h2, Real.exp_log hl]
  ring

/-- Form 1 is vertically rigid. -/
theorem form_one_rigid (B : V →L[ℝ] V) (hB : ∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) (G : V → ℝ) (κ : ℝ) {k : ℝ}
    (hk : k ≠ 0) {c : ℝ} (hc : 0 < c) :
    GraphIsometric
      (fun q : WithLp 2 (ℝ × V) => c * (κ + Real.exp (k * q.fst) * G (exp (q.fst • B) q.snd)))
      (fun q => κ + Real.exp (k * q.fst) * G (exp (q.fst • B) q.snd)) := by
  have h := graphIsometric_stretch (E := WithLp 2 (ℝ × V)) (w := 0) (β := 0)
    (F := fun q => Real.exp (k * q.fst) * G (exp (q.fst • B) q.snd)) (Or.inr rfl)
    (fun h => by simp at h) (fun l hl => ⟨_, _, screw_scale B hB G hk hl, fun h => by simp at h⟩)
    κ (c * κ) hc
  simpa only [zero_mul, zero_add, mul_add] using h

/-- Form 2 is vertically rigid. -/
theorem form_two_rigid (B : V →L[ℝ] V) (hB : ∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) (G : V → ℝ) (κ β : ℝ)
    {k : ℝ} (hk : k ≠ 0) {c : ℝ} (hc : 0 < c) :
    GraphIsometric
      (fun q : WithLp 2 (ℝ × WithLp 2 (ℝ × V)) => c * (κ + β * q.fst +
        Real.exp (k * q.snd.fst) * G (exp (q.snd.fst • B) q.snd.snd)))
      (fun q => κ + β * q.fst + Real.exp (k * q.snd.fst) * G (exp (q.snd.fst • B) q.snd.snd)) := by
  have hin : ∀ q : WithLp 2 (ℝ × WithLp 2 (ℝ × V)), ⟪WithLp.toLp 2 ((1 : ℝ), 0), q⟫ = q.fst := by
    intro q
    rw [WithLp.prod_inner_apply]; simp
  have h := graphIsometric_stretch (E := WithLp 2 (ℝ × WithLp 2 (ℝ × V)))
    (w := WithLp.toLp 2 (1, 0)) (β := β)
    (F := fun q => Real.exp (k * q.snd.fst) * G (exp (q.snd.fst • B) q.snd.snd))
    (Or.inl (by rw [WithLp.norm_toLp_fst]; simp))
    (fun _ s q => by
      have : (q + s • WithLp.toLp 2 ((1 : ℝ), (0 : WithLp 2 (ℝ × V)))).snd = q.snd := by
        change q.snd + s • (0 : WithLp 2 (ℝ × V)) = q.snd
        rw [smul_zero, add_zero]
      simp only [this])
    (fun l hl => ⟨prodIsometry (prodIsometry (expIsometry B hB
        (-(Real.log l / k)))).toLinearIsometry,
      WithLp.toLp 2 (0, WithLp.toLp 2 (Real.log l / k, 0)),
      fun q => screw_scale B hB G hk hl q.snd, fun _ q => by
        rw [hin, hin]
        exact add_zero _⟩) κ (c * κ) hc
  simp only [hin] at h
  convert h using 2 <;> ring

end Form

open scoped Matrix.Norms.L2Operator in
/-- The exponential of a matrix acts as the exponential of the corresponding linear map. -/
lemma exp_toEuclideanCLM {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    exp (t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B) v =
      WithLp.toLp 2 (Matrix.mulVec (exp (t • B)) v.ofLp) := by
  have hcont : Continuous (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
         map_add' := map_add _
         map_smul' := map_smul _ } : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] _)
  let _ : NormedAlgebra ℚ (Matrix (Fin m) (Fin m) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have h := map_exp (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) hcont (t • B)
  rw [map_smul] at h
  rw [← h]
  rfl

lemma skew_toEuclideanCLM {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.transpose = -B)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B x, y⟫ =
      -⟪x, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B y⟫ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, Matrix.neg_mulVec, neg_dotProduct,
    dotProduct_comm]

end RigidFunctions
