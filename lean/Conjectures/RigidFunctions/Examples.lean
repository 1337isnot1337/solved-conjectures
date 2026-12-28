import Conjectures.RigidFunctions.Classification
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Small dimensions and examples

* For `n ≤ 2` the matrix `B` disappears, for `n = 3` it is a rotation in form 1 and disappears in
  form 2.
* The function `e^s (v₁ cos s - v₂ sin s)` of three variables is vertically rigid and has none of the
  forms without rotation.
* The function `e^x (2 + sin 2πx)` is vertically rigid for the factors `e^j`, `j ∈ ℤ`, but for no
  uncountable set of positive factors. In particular it is not in the list of Theorem A.
-/

open NormedSpace
open scoped RealInnerProductSpace

namespace RigidFunctions

/-- Form 1 without rotation: `κ + e^{ks} G(v)` after an isometry. -/
def FormOneFlat (n : ℕ) (f : Euc n → ℝ) : Prop :=
  ∃ (U : WithLp 2 (ℝ × Euc (n - 1)) ≃ᵢ Euc n) (κ k : ℝ) (G : Euc (n - 1) → ℝ),
    k ≠ 0 ∧ Continuous G ∧ ∀ (s : ℝ) (v : Euc (n - 1)),
      f (U (WithLp.toLp 2 (s, v))) = κ + Real.exp (k * s) * G v

/-- Form 2 without rotation: `κ + β y + e^{ks} G(v)` after an isometry. -/
def FormTwoFlat (n : ℕ) (f : Euc n → ℝ) : Prop :=
  2 ≤ n ∧ ∃ (U : WithLp 2 (ℝ × WithLp 2 (ℝ × Euc (n - 2))) ≃ᵢ Euc n) (κ β k : ℝ)
    (G : Euc (n - 2) → ℝ), k ≠ 0 ∧ Continuous G ∧ ∀ (y s : ℝ) (v : Euc (n - 2)),
      f (U (WithLp.toLp 2 (y, WithLp.toLp 2 (s, v)))) = κ + β * y + Real.exp (k * s) * G v

/-- Form 1 for three variables with an explicit rotation by the angle `θ s`. -/
def FormOneRotation (f : Euc 3 → ℝ) : Prop :=
  ∃ (U : WithLp 2 (ℝ × Euc 2) ≃ᵢ Euc 3) (κ k θ : ℝ) (G : Euc 2 → ℝ),
    k ≠ 0 ∧ Continuous G ∧ ∀ (s : ℝ) (v : Euc 2), f (U (WithLp.toLp 2 (s, v))) = κ + Real.exp (k * s) *
      G (act !![Real.cos (θ * s), -Real.sin (θ * s); Real.sin (θ * s), Real.cos (θ * s)] v)

lemma skew_eq_zero {m : ℕ} (hm : m ≤ 1) {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.transpose = -B) :
    B = 0 := by
  ext i j
  have : i = j := Fin.ext (by omega)
  subst this
  have h := congrFun (congrFun hB i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  simp only [Matrix.zero_apply]
  linarith

lemma act_exp_zero {m : ℕ} (s : ℝ) (v : Euc m) :
    act (exp (s • (0 : Matrix (Fin m) (Fin m) ℝ))) v = v := by
  simp [act]

lemma formOne_iff_flat {n : ℕ} (hn : n ≤ 2) (f : Euc n → ℝ) : FormOne n f ↔ FormOneFlat n f := by
  constructor
  · rintro ⟨U, κ, k, B, G, hk, hB, hG, h⟩
    refine ⟨U, κ, k, G, hk, hG, fun s v => ?_⟩
    rw [h, skew_eq_zero (by omega) hB, act_exp_zero]
  · rintro ⟨U, κ, k, G, hk, hG, h⟩
    exact ⟨U, κ, k, 0, G, hk, by simp, hG, fun s v => by rw [h, act_exp_zero]⟩

lemma formTwo_iff_flat {n : ℕ} (hn : n ≤ 3) (f : Euc n → ℝ) : FormTwo n f ↔ FormTwoFlat n f := by
  constructor
  · rintro ⟨h2, U, κ, β, k, B, G, hk, hB, hG, h⟩
    refine ⟨h2, U, κ, β, k, G, hk, hG, fun y s v => ?_⟩
    rw [h, skew_eq_zero (by omega) hB, act_exp_zero]
  · rintro ⟨h2, U, κ, β, k, G, hk, hG, h⟩
    exact ⟨h2, U, κ, β, k, 0, G, hk, by simp, hG, fun y s v => by rw [h, act_exp_zero]⟩

/-- **The known classification for `n ≤ 2`**: no rotation occurs. -/
theorem vertically_rigid_iff_of_le_two {n : ℕ} (hn : n ≤ 2) (f : Euc n → ℝ) (hf : Continuous f)
    (C : Set ℝ) (hCpos : C ⊆ Set.Ioi 0) (hC : ¬ C.Countable) :
    VerticallyRigidFor C f ↔ FormOneFlat n f ∨ FormTwoFlat n f ∨ IsAffine n f := by
  rw [vertically_rigid_iff n f hf C hCpos hC, formOne_iff_flat hn, formTwo_iff_flat (by omega)]

/-- The exponential of a skew `2 × 2` matrix is a rotation. -/
lemma act_exp_rotation (θ s : ℝ) (v : Euc 2) : act (exp (s • !![0, -θ; θ, 0])) v =
    act !![Real.cos (θ * s), -Real.sin (θ * s); Real.sin (θ * s), Real.cos (θ * s)] v := by
  rw [act, ← exp_toEuclideanCLM]
  set X := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![0, -θ; θ, 0]
  let γ : ℝ → Euc 2 := fun s =>
    act !![Real.cos (θ * s), -Real.sin (θ * s); Real.sin (θ * s), Real.cos (θ * s)] v
  have h0 : γ 0 = v := by
    ext i; fin_cases i <;> simp [γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hγ : ∀ t, HasDerivAt γ (X (γ t)) t := by
    intro t
    have hc : HasDerivAt (fun s : ℝ => Real.cos (θ * s)) (-Real.sin (θ * t) * θ) t := by
      simpa using ((hasDerivAt_id t).const_mul θ).cos
    have hs : HasDerivAt (fun s : ℝ => Real.sin (θ * s)) (Real.cos (θ * t) * θ) t := by
      simpa using ((hasDerivAt_id t).const_mul θ).sin
    suffices hpi : HasDerivAt (fun s => (γ s).ofLp) (X (γ t)).ofLp t from
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · have := (hc.mul_const (v 0)).sub (hs.mul_const (v 1))
      convert this using 1
      · ext s; simp [γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [X, γ, act, dotProduct, Fin.sum_univ_two]; ring
    · have := (hs.mul_const (v 0)).add (hc.mul_const (v 1))
      convert this using 1
      · ext s; simp [γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [X, γ, act, dotProduct, Fin.sum_univ_two]; ring
  have h := exp_smul_apply_eq X γ hγ s
  rwa [h0] at h

/-- **The list for three variables.** -/
theorem vertically_rigid_three_iff (f : Euc 3 → ℝ) (hf : Continuous f) (C : Set ℝ)
    (hCpos : C ⊆ Set.Ioi 0) (hC : ¬ C.Countable) :
    VerticallyRigidFor C f ↔ FormOneRotation f ∨ FormTwoFlat 3 f ∨ IsAffine 3 f := by
  rw [vertically_rigid_iff 3 f hf C hCpos hC, formTwo_iff_flat le_rfl]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨U, κ, k, B, G, hk, hB, hG, h⟩
    refine ⟨U, κ, k, B 1 0, G, hk, hG, fun s v => ?_⟩
    have h2 : B = !![0, -(B 1 0); B 1 0, 0] := by
      have e := fun i j => congrFun (congrFun hB i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at e
      have e00 := e 0 0
      have e11 := e 1 1
      have e10 := e 1 0
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    rw [h, ← act_exp_rotation, ← h2]
  · rintro ⟨U, κ, k, θ, G, hk, hG, h⟩
    refine ⟨U, κ, k, !![0, -θ; θ, 0], G, hk, ?_, hG, fun s v => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [h]; exact congrArg (fun z => κ + Real.exp (k * s) * G z) (act_exp_rotation θ s v).symm

/-- The example `f (s, v₁, v₂) = e^s (v₁ cos s - v₂ sin s)`. -/
noncomputable def screw (x : Euc 3) : ℝ :=
  Real.exp (x 0) * (x 1 * Real.cos (x 0) - x 2 * Real.sin (x 0))

lemma continuous_screw : Continuous screw := by unfold screw; fun_prop

/-- The coordinates `(s, v) ↦ (s, v₁, v₂)` of `ℝ³`. -/
noncomputable def coords : WithLp 2 (ℝ × Euc 2) ≃ₗᵢ[ℝ] Euc 3 :=
  let A : WithLp 2 (ℝ × Euc 2) →ₗᵢ[ℝ] Euc 3 :=
    { toFun := fun q => !₂[q.fst, q.snd 0, q.snd 1]
      map_add' := fun q r => by ext i; fin_cases i <;> simp
      map_smul' := fun s q => by ext i; fin_cases i <;> simp
      norm_map' := fun q => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Fin.sum_univ_two, add_assoc] }
  LinearIsometryEquiv.ofSurjective A fun x => ⟨WithLp.toLp 2 (x 0, !₂[x 1, x 2]), by
    ext i; fin_cases i <;> simp [A]⟩

/-- **The example is vertically rigid** for all factors. -/
theorem screw_vertically_rigid : VerticallyRigidFor (Set.Ioi 0) screw := by
  refine (vertically_rigid_three_iff screw continuous_screw _ subset_rfl not_countable_Ioi_zero).2
    (Or.inl ⟨coords.toIsometryEquiv, 0, 1, 1, fun v => v 0, one_ne_zero, by fun_prop, fun s v => ?_⟩)
  change screw !₂[s, v 0, v 1] = _
  simp [screw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- If a translation by `t q` changes `screw` to `e^{kt} screw + c(t)` for all `t`, then `k = 0` and
the first coordinate of `q` is `0`. -/
lemma screw_direction {q : Euc 3} {k : ℝ} {c : ℝ → ℝ}
    (h : ∀ (t : ℝ) (x : Euc 3), screw (x + t • q) = Real.exp (k * t) * screw x + c t) :
    q 0 = 0 ∧ k = 0 := by
  have key : ∀ t s : ℝ, Real.exp (s + t * q 0) * Real.cos (s + t * q 0) =
      Real.exp (k * t) * (Real.exp s * Real.cos s) := by
    intro t s
    have h1 := h t !₂[s, 1, 0]
    have h2 := h t !₂[s, 0, 0]
    simp [screw] at h1 h2
    linarith
  have h0 : q 0 = 0 := by
    by_contra hq
    have h1 := key (Real.pi / 2 / q 0) (Real.pi / 2)
    rw [div_mul_cancel₀ _ hq, Real.cos_pi_div_two, add_halves, Real.cos_pi] at h1
    have := Real.exp_pos Real.pi
    linarith
  refine ⟨h0, ?_⟩
  have h1 := key 1 0
  rw [h0] at h1
  simp at h1
  exact (Real.exp_eq_one_iff k).1 h1.symm

lemma screw_not_linear_along {q : Euc 3} (hq : q ≠ 0) (γ : ℝ)
    (h : ∀ (t : ℝ) (x : Euc 3), screw (x + t • q) = screw x + γ * t) : False := by
  obtain ⟨h0, -⟩ := screw_direction (q := q) (k := 0) (c := fun t => γ * t)
    (fun t x => by rw [h, zero_mul, Real.exp_zero, one_mul])
  have key : ∀ s : ℝ, Real.exp s * (q 1 * Real.cos s - q 2 * Real.sin s) = γ := fun s => by
    have h1 := h 1 !₂[s, 0, 0]
    simp [screw, h0] at h1
    exact h1
  have h1 := key 0
  have h2 := key Real.pi
  have h3 := key (Real.pi / 2)
  simp at h1 h2 h3
  have hpos := Real.exp_pos Real.pi
  have hq1 : q 1 = 0 := by nlinarith
  have hq2 : q 2 = 0 := by
    rcases h3 with h3
    have : Real.exp (Real.pi / 2) * q 2 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos _).ne'
  exact hq (by ext i; fin_cases i <;> simp [h0, hq1, hq2])

/-- An isometry between Euclidean spaces maps lines with a given direction to lines with a given
direction. -/
lemma exists_direction {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (U : V ≃ᵢ W) {e : V} (he : e ≠ 0) :
    ∃ q : W, q ≠ 0 ∧ ∀ (t : ℝ) x, U (U.symm x + t • e) = x + t • q := by
  let A := U.toRealAffineIsometryEquiv
  refine ⟨A.linearIsometryEquiv e, fun h => he (by simpa using h), fun t x => ?_⟩
  have h1 := A.map_vadd (U.symm x) (t • e)
  have h2 : A (U.symm x) = x := U.apply_symm_apply x
  rw [h2, map_smul, vadd_eq_add, vadd_eq_add, add_comm, add_comm _ x] at h1
  exact h1

/-- **The rotation is needed**: the example has none of the listed forms with `B = 0`, in any
orthonormal coordinates. -/
theorem screw_not_flat : ¬ (FormOneFlat 3 screw ∨ FormTwoFlat 3 screw ∨ IsAffine 3 screw) := by
  rintro (⟨U, κ, k, G, hk, -, h⟩ | ⟨-, U, κ, β, k, G, hk, -, h⟩ | ⟨w, κ, h⟩)
  · obtain ⟨q, -, hq⟩ := exists_direction U (e := WithLp.toLp 2 ((1 : ℝ), (0 : Euc 2))) (fun h0 => by
      have := congrArg WithLp.fst h0
      simp at this)
    refine hk (screw_direction (q := q) (k := k) (c := fun t => κ - Real.exp (k * t) * κ)
      fun t x => ?_).2
    obtain ⟨⟨s, v⟩, rfl⟩ := (U.surjective.comp (WithLp.toLp_surjective 2)) x
    have h1 := hq t (U (WithLp.toLp 2 (s, v)))
    rw [U.symm_apply_apply] at h1
    have h2 : (WithLp.toLp 2 (s, v) + t • WithLp.toLp 2 ((1 : ℝ), (0 : Euc 2)) : WithLp 2 (ℝ × Euc 2)) =
        WithLp.toLp 2 (s + t, v) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change s + t * 1 = s + t; ring
      · change v + t • (0 : Euc 2) = v; simp
    rw [h2] at h1
    simp only [Function.comp_apply]
    rw [← h1]
    erw [h, h]
    rw [mul_add, Real.exp_add]; ring
  · obtain ⟨q, hq0, hq⟩ := exists_direction U
      (e := WithLp.toLp 2 ((1 : ℝ), (0 : WithLp 2 (ℝ × Euc 1)))) (fun h0 => by
        have := congrArg WithLp.fst h0
        simp at this)
    refine screw_not_linear_along hq0 β fun t x => ?_
    obtain ⟨⟨y, r⟩, rfl⟩ := (U.surjective.comp (WithLp.toLp_surjective 2)) x
    have h1 := hq t (U (WithLp.toLp 2 (y, r)))
    rw [U.symm_apply_apply] at h1
    have h2 : (WithLp.toLp 2 (y, r) + t • WithLp.toLp 2 ((1 : ℝ), (0 : WithLp 2 (ℝ × Euc 1))) :
        WithLp 2 (ℝ × WithLp 2 (ℝ × Euc 1))) = WithLp.toLp 2 (y + t, r) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change y + t * 1 = y + t; ring
      · change r + t • (0 : WithLp 2 (ℝ × Euc 1)) = r; simp
    rw [h2] at h1
    simp only [Function.comp_apply]
    rw [← h1]
    have h3 := h (y + t) r.fst r.snd
    have h4 := h y r.fst r.snd
    refine h3.trans (Eq.trans ?_ (congrArg (· + β * t) h4.symm))
    ring
  · refine screw_not_linear_along (q := !₂[0, 1, 0]) (fun h0 => ?_) (⟪w, !₂[0, 1, 0]⟫) fun t x => ?_
    · have := congrFun (congrArg WithLp.ofLp h0) 1
      simp at this
    · rw [h, h, inner_add_right, real_inner_smul_right]; ring

/-- The function `e^x (2 + sin 2πx)` of one variable. -/
noncomputable def wave (x : ℝ) : ℝ := Real.exp x * (2 + Real.sin (2 * Real.pi * x))

lemma continuous_wave : Continuous wave := by unfold wave; fun_prop

/-- `wave` is vertically rigid for the infinite countable set of factors `e^j`, `j ∈ ℤ`. -/
theorem wave_rigid_countable :
    VerticallyRigidFor (Set.range fun j : ℤ => Real.exp j) wave := by
  rintro _ ⟨j, rfl⟩
  obtain ⟨e⟩ := graph_comp_isometry (IsometryEquiv.addRight (j : ℝ)) wave
  have h : (fun x => wave (IsometryEquiv.addRight (j : ℝ) x)) = fun x => Real.exp j * wave x := by
    ext x
    change wave (x + j) = _
    unfold wave
    have : 2 * Real.pi * (x + j) = 2 * Real.pi * x + j * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.exp_add]
    ring
  rw [h] at e
  exact ⟨e⟩

/-- The values at the natural numbers. -/
lemma wave_nat (n : ℕ) : wave n = Real.exp n * 2 := by
  unfold wave
  have : 2 * Real.pi * (n : ℝ) = 0 + n * (2 * Real.pi) := by ring
  rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_zero, add_zero]

/-- **Uncountability cannot be dropped**: `wave` is not vertically rigid for any uncountable set of
positive factors, although it is for `{e^j | j ∈ ℤ}`. -/
theorem wave_not_rigid (C : Set ℝ) (hCpos : C ⊆ Set.Ioi 0) (hC : ¬ C.Countable) :
    ¬ VerticallyRigidFor C wave := by
  intro h
  have w0 : wave 0 = 2 := by simpa using wave_nat 0
  have w1 : wave 1 = Real.exp 1 * 2 := by simpa using wave_nat 1
  have w2 : wave 2 = Real.exp 1 * Real.exp 1 * 2 := by
    rw [← Real.exp_add]; norm_num
    simpa using wave_nat 2
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  rcases vertical_necessity continuous_wave hCpos hC h with ⟨w, κ, hw⟩ | ⟨x₀, u, b, κ, k, Ω, hN⟩
  · have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    rw [w0] at h0
    rw [w1] at h1
    rw [w2] at h2
    simp at h0 h1 h2
    nlinarith [mul_pos (sub_pos.2 he) (sub_pos.2 he)]
  have hu : u * u = 1 := by
    have := hN.norm_u
    rw [Real.norm_eq_abs] at this
    rw [← abs_mul_abs_self, this, one_mul]
  have hb : b = 0 := by
    have h1 := hN.inner_b_u
    have h2 : u * b = 0 := by simpa using h1
    calc b = u * u * b := by rw [hu, one_mul]
      _ = 0 := by rw [mul_assoc, h2, mul_zero]
  -- `wave` would be a constant plus an exponential
  set K := k * u
  set M := Real.exp (-(K * x₀)) * (wave x₀ - κ)
  have hall : ∀ x, wave x = κ + Real.exp (K * x) * M := by
    intro x
    have h1 := hN.flow ((x - x₀) * u) 0
    rw [map_zero, add_zero, add_zero, inner_zero_right, add_zero, sub_zero, smul_eq_mul, mul_assoc,
      hu, mul_one, add_sub_cancel] at h1
    rw [h1]
    have h2 : Real.exp (k * ((x - x₀) * u)) = Real.exp (K * x) * Real.exp (-(K * x₀)) := by
      rw [← Real.exp_add]; congr 1; simp only [K]; ring
    rw [h2]; simp only [M]; ring
  have a0 := hall 0
  have a1 := hall 1
  have a2 := hall 2
  rw [w0, mul_zero, Real.exp_zero, one_mul] at a0
  rw [w1, mul_one] at a1
  rw [w2, mul_two K, Real.exp_add] at a2
  have hrel : (Real.exp 1 - 1) * (Real.exp K - Real.exp 1) = 0 := by
    linear_combination (-(1 : ℝ) / 2) * a2 + (Real.exp K + 1) / 2 * a1 - Real.exp K / 2 * a0
  have hK : Real.exp K = Real.exp 1 := by
    rcases mul_eq_zero.1 hrel with h | h <;> linarith
  have hK1 : K = 1 := Real.exp_injective hK
  rw [hK] at a1
  have hM : M = 2 := by
    have : (Real.exp 1 - 1) * (M - 2) = 0 := by linear_combination a0 - a1
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have hκ : κ = 0 := by linarith
  have h4 := hall (1 / 4)
  have h5 : wave (1 / 4) = Real.exp (1 / 4) * 3 := by
    unfold wave
    have : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]; norm_num
  rw [h5, hκ, hM, hK1, one_mul, zero_add] at h4
  have := Real.exp_pos (1 / 4)
  linarith

/-- The line as the one-dimensional Euclidean space. -/
noncomputable def lineIsometry : ℝ ≃ₗᵢ[ℝ] Euc 1 :=
  let A : ℝ →ₗᵢ[ℝ] Euc 1 :=
    { toFun := fun x => !₂[x]
      map_add' := fun x y => by ext i; fin_cases i; simp
      map_smul' := fun s x => by ext i; fin_cases i; simp
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp }
  LinearIsometryEquiv.ofSurjective A fun x => ⟨x 0, by ext i; fin_cases i; simp [A]⟩

/-- `e^x (2 + sin 2πx)` as a function on the one-dimensional Euclidean space. -/
noncomputable def waveOne (x : Euc 1) : ℝ := wave (x 0)

lemma waveOne_rigid_iff (C : Set ℝ) : VerticallyRigidFor C waveOne ↔ VerticallyRigidFor C wave := by
  have h : ∀ c : ℝ, GraphIsometric (fun x => c * waveOne x) waveOne ↔
      GraphIsometric (fun x => c * wave x) wave := fun c => by
    obtain ⟨a⟩ := graph_comp_isometry lineIsometry.toIsometryEquiv fun x => c * waveOne x
    obtain ⟨b⟩ := graph_comp_isometry lineIsometry.toIsometryEquiv waveOne
    exact ⟨fun ⟨e⟩ => ⟨a.trans (e.trans b.symm)⟩, fun ⟨e⟩ => ⟨a.symm.trans (e.trans b)⟩⟩
  exact forall₂_congr fun c _ => h c

/-- **Uncountability cannot be dropped from Theorem A**: the continuous function `waveOne` is
vertically rigid for the infinite set `{e^j | j ∈ ℤ}` and is not in the list. -/
theorem waveOne_rigid_not_listed :
    VerticallyRigidFor (Set.range fun j : ℤ => Real.exp j) waveOne ∧
      ¬ (FormOne 1 waveOne ∨ FormTwo 1 waveOne ∨ IsAffine 1 waveOne) :=
  ⟨(waveOne_rigid_iff _).2 wave_rigid_countable, fun h =>
    wave_not_rigid _ subset_rfl not_countable_Ioi_zero
      ((waveOne_rigid_iff _).1 (listed_vertically_rigid h))⟩

/-! ## The definitions of the source papers -/

section Source

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two graphs are isometric if and only if an isometry of the whole space `E × ℝ` maps one onto the
other. This is the form of Definition 1.6 of Balka and Elekes (arXiv:1109.4951). -/
theorem graphIsometric_iff_ambient (f g : E → ℝ) :
    GraphIsometric f g ↔ ∃ φ : Sp E ≃ᵢ Sp E, φ '' graph f = graph g := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨A, τ, h⟩ := exists_extension e
    refine ⟨A.toIsometryEquiv.trans (IsometryEquiv.addRight τ), Set.ext fun q => ⟨?_, fun hq => ?_⟩⟩
    · rintro ⟨p, hp, rfl⟩
      exact (h p).1 hp
    · obtain ⟨p, rfl⟩ := (A.toIsometryEquiv.trans (IsometryEquiv.addRight τ)).surjective q
      exact ⟨p, (h p).2 hq, rfl⟩
  · rintro ⟨φ, h⟩
    rw [GraphIsometric, ← h]
    exact ⟨⟨φ.toEquiv.image (graph f), fun p q => φ.isometry.edist_eq p q⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The graphs of `-f` and `f` are isometric. -/
lemma graphIsometric_neg (f : E → ℝ) : GraphIsometric (fun x => -f x) f := by
  refine ⟨⟨⟨fun p => ⟨pt p.1.fst (-p.1.snd), ?_⟩, fun p => ⟨pt p.1.fst (-p.1.snd), ?_⟩,
    fun p => ?_, fun p => ?_⟩, ?_⟩⟩
  · have h : p.1.snd = -f p.1.fst := p.2
    change -p.1.snd = f p.1.fst
    rw [h, neg_neg]
  · exact congrArg Neg.neg p.2
  · exact Subtype.ext (sp_ext rfl (neg_neg _))
  · exact Subtype.ext (sp_ext rfl (neg_neg _))
  · refine Isometry.of_dist_eq fun p q => ?_
    change dist (pt p.1.fst (-p.1.snd)) (pt q.1.fst (-q.1.snd)) = dist p.1 q.1
    rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
    change √(dist p.1.fst q.1.fst ^ 2 + dist (-p.1.snd) (-q.1.snd) ^ 2) = _
    rw [dist_neg_neg]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Vertical rigidity for all `c > 0` is the same as for all `c ≠ 0`, as remarked by Balka and
Elekes after their definition. -/
theorem vertically_rigid_ne_zero_iff (f : E → ℝ) :
    VerticallyRigidFor {c | c ≠ 0} f ↔ VerticallyRigidFor (Set.Ioi 0) f := by
  refine ⟨fun h c hc => h c (ne_of_gt hc), fun h c hc => ?_⟩
  rcases lt_or_gt_of_ne (show c ≠ 0 from hc) with hc | hc
  · obtain ⟨a⟩ := h (-c) (neg_pos.2 hc)
    obtain ⟨b⟩ := graphIsometric_neg fun x => -c * f x
    have : (fun x => -(-c * f x)) = fun x => c * f x := by ext x; ring
    rw [this] at b
    exact ⟨b.trans a⟩
  · exact h c hc

end Source

end RigidFunctions
