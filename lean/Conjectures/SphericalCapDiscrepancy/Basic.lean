import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Points on the two-sphere, distance products and cap counts

Definitions for the spherical cap discrepancy of near-minimizers of the distance
product, the coordinates `(t, φ)` adapted to a pole, the dictionary between point
tuples and polynomials of degree at most `n`, and the mean of the logarithm of the
distance product over a latitude circle.
-/

namespace SphericalCapDiscrepancy

open Real Polynomial

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
abbrev S2 := Metric.sphere (0 : E3) 1

variable {n : ℕ}

/-- `P_X(y) = ∏ |y - x_i|`. -/
noncomputable def prodDist (X : Fin n → S2) (y : S2) : ℝ := ∏ i, dist y (X i)

/-- `P(X) = max_y P_X(y)`. -/
noncomputable def Pmax (X : Fin n → S2) : ℝ := ⨆ y, prodDist X y

/-- `A_n = min_X P(X)`. -/
noncomputable def Amin (n : ℕ) : ℝ := ⨅ X : Fin n → S2, Pmax X

/-- The number of indices `i` with `|x_i - u|² ≤ 4x`: points of the closed cap. -/
noncomputable def capCount (X : Fin n → S2) (u : S2) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun i => dist (X i) u ^ 2 ≤ 4 * x).card

/-- `D(X) = sup_C |N_X(C) - n x|` over closed caps `C = C(u, x)`, `0 ≤ x ≤ 1`. -/
noncomputable def disc (X : Fin n → S2) : ℝ :=
  sSup {d | ∃ u : S2, ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ d = |(capCount X u x : ℝ) - n * x|}

/-- `𝒟_n(b) = sup { D(X) : P(X) ≤ e^b A_n }`. -/
noncomputable def Dsup (n : ℕ) (b : ℝ) : ℝ :=
  sSup {d | ∃ X : Fin n → S2, Pmax X ≤ exp b * Amin n ∧ d = disc X}

/-- `U_n(b) = (3 b n² / 2)^{1/3}`. -/
noncomputable def Ulead (n : ℕ) (b : ℝ) : ℝ := (3 * b * (n : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3)

/-! ## Compactness -/

instance : Nontrivial S2 := by
  refine ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨-EuclideanSpace.single 0 1, by simp⟩, ?_⟩⟩
  intro h
  have := congrArg (fun v : S2 => (v : E3) 0) h
  norm_num at this

instance : Nonempty S2 := inferInstance

instance : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)

lemma continuous_prodDist : Continuous fun p : (Fin n → S2) × S2 => prodDist p.1 p.2 := by
  unfold prodDist
  exact continuous_finsetProd _ fun i _ =>
    continuous_snd.dist ((continuous_apply i).comp continuous_fst)

lemma bddAbove_prodDist (X : Fin n → S2) : BddAbove (Set.range (prodDist X)) :=
  (isCompact_range (continuous_prodDist.comp (Continuous.prodMk_right X))).bddAbove

lemma prodDist_le_Pmax (X : Fin n → S2) (y : S2) : prodDist X y ≤ Pmax X :=
  le_ciSup (bddAbove_prodDist X) y

lemma Pmax_le {X : Fin n → S2} {c : ℝ} (h : ∀ y, prodDist X y ≤ c) : Pmax X ≤ c :=
  ciSup_le h

lemma continuous_Pmax : Continuous (Pmax : (Fin n → S2) → ℝ) := by
  have h := isCompact_univ.continuous_sSup (f := fun (X : Fin n → S2) y => prodDist X y)
    continuous_prodDist
  simp only [Set.image_univ] at h
  exact h

lemma infinite_S2 : Infinite S2 := by
  have : Function.Injective fun t : Set.Icc (0 : ℝ) 1 =>
      (⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![t.1, √(1 - t.1 ^ 2), 0], by
        have h1 : 0 ≤ 1 - t.1 ^ 2 := by
          nlinarith [t.2.1, t.2.2]
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, sq_sqrt h1]⟩ : S2) := by
    intro a b h
    have := congrArg (fun v : S2 => (v : E3) 0) h
    simpa [Subtype.ext_iff] using this
  have : Infinite (Set.Icc (0 : ℝ) 1) := (Set.Icc_infinite zero_lt_one).to_subtype
  exact Infinite.of_injective _ ‹Function.Injective _›

lemma Pmax_pos (X : Fin n → S2) : 0 < Pmax X := by
  classical
  have := infinite_S2
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (Finset.univ.image X)
  refine lt_of_lt_of_le ?_ (prodDist_le_Pmax X y)
  refine Finset.prod_pos fun i _ => dist_pos.2 fun h => hy ?_
  simp [h]

/-- The minimum `A_n` is attained. -/
lemma exists_Pmax_eq_Amin (n : ℕ) : ∃ X : Fin n → S2, Pmax X = Amin n := by
  obtain ⟨X, -, hX⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_Pmax (n := n)).continuousOn
  refine ⟨X, le_antisymm (le_ciInf fun Y => hX (Set.mem_univ _)) ?_⟩
  exact ciInf_le ⟨0, by rintro _ ⟨Y, rfl⟩; exact (Pmax_pos Y).le⟩ X

lemma Amin_le (X : Fin n → S2) : Amin n ≤ Pmax X :=
  ciInf_le ⟨0, by rintro _ ⟨Y, rfl⟩; exact (Pmax_pos Y).le⟩ X

lemma Amin_pos (n : ℕ) : 0 < Amin n := by
  obtain ⟨X, hX⟩ := exists_Pmax_eq_Amin n
  exact hX ▸ Pmax_pos X

/-! ## Coordinates about a pole -/

/-- The point at area fraction `t` from the south pole, with longitude `φ`. -/
noncomputable def ptE (t φ : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![2 * (√t * √(1 - t)) * cos φ, 2 * (√t * √(1 - t)) * sin φ, 2 * t - 1]

lemma ptE_norm {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (φ : ℝ) : ‖ptE t φ‖ = 1 := by
  have h2 : 0 ≤ 1 - t := by linarith
  have : ‖ptE t φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ptE, Fin.sum_univ_three, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Real.norm_eq_abs, sq_abs, mul_pow]
    rw [sq_sqrt h0, sq_sqrt h2]
    linear_combination (4 * t * (1 - t)) * sin_sq_add_cos_sq φ
  nlinarith [norm_nonneg (ptE t φ)]

/-- `ptE` as a point of the sphere, with `t` clamped to `[0, 1]`. -/
noncomputable def pt (t φ : ℝ) : S2 :=
  ⟨ptE (max 0 (min t 1)) φ, by
    rw [mem_sphere_zero_iff_norm]
    exact ptE_norm (le_max_left _ _) (max_le zero_le_one (min_le_right _ _)) φ⟩

lemma pt_val {t φ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (pt t φ : E3) = ptE t φ := by
  simp [pt, min_eq_left h1, max_eq_right h0]

/-- The south pole. -/
noncomputable def south : S2 := pt 0 0

lemma exists_pt (y : S2) : ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ φ : ℝ, y = pt t φ := by
  set v : E3 := y.1 with hv
  have hn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h1 : ‖v‖ = 1 := by simp [hv]
    have h2 := EuclideanSpace.norm_sq_eq v
    rw [h1, Fin.sum_univ_three] at h2
    simpa [sq_abs] using h2.symm
  set t := (v 2 + 1) / 2 with ht
  have h2 : v 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hv2 : -1 ≤ v 2 ∧ v 2 ≤ 1 := by
    constructor <;> nlinarith
  have ht0 : 0 ≤ t := by rw [ht]; linarith [hv2.1]
  have ht1 : t ≤ 1 := by rw [ht]; linarith [hv2.2]
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have hnz : ‖z‖ = 2 * (√t * √(1 - t)) := by
    have e1 : ‖z‖ ^ 2 = (2 * (√t * √(1 - t))) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, mul_pow, sq_sqrt ht0,
        sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - t)]
      simp only [hz, ht]
      linear_combination hn
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 e1
  refine ⟨t, ⟨ht0, ht1⟩, z.arg, Subtype.ext ?_⟩
  rw [pt_val ht0 ht1]
  have c0 : 2 * (√t * √(1 - t)) * cos z.arg = v 0 := by
    rw [← hnz, Complex.norm_mul_cos_arg]
  have c1 : 2 * (√t * √(1 - t)) * sin z.arg = v 1 := by
    rw [← hnz, Complex.norm_mul_sin_arg]
  have c2 : 2 * t - 1 = v 2 := by rw [ht]; ring
  change v = ptE t z.arg
  ext i
  fin_cases i <;> simp [ptE, c0, c1, c2]

/-! ## Spinor form of the chord length -/

/-- The linear factor whose modulus is half a chord length. -/
noncomputable def lin (a b : ℂ) (t φ : ℝ) : ℂ :=
  b * ((√t : ℂ) * Complex.exp (φ * Complex.I)) - a * (√(1 - t) : ℂ)

/-- The spinor of a point at area fraction `τ` and longitude `ψ`. -/
noncomputable def spinA (τ ψ : ℝ) : ℂ := (√τ : ℂ) * Complex.exp (ψ * Complex.I)

/-- Second coordinate of the spinor. -/
noncomputable def spinB (τ : ℝ) : ℂ := (√(1 - τ) : ℂ)

lemma dist_pt_pt {t τ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (g0 : 0 ≤ τ) (g1 : τ ≤ 1) (φ ψ : ℝ) :
    dist (pt t φ) (pt τ ψ) = 2 * ‖lin (spinA τ ψ) (spinB τ) t φ‖ := by
  have h2 : 0 ≤ 1 - t := by linarith
  have g2 : 0 ≤ 1 - τ := by linarith
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [Subtype.dist_eq, pt_val h0 h1, pt_val g0 g1, EuclideanSpace.dist_sq_eq, mul_pow,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [ptE, lin, spinA, spinB, Fin.sum_univ_three, WithLp.equiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.dist_eq, sq_abs, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have e1 := sq_sqrt h0
  have e2 := sq_sqrt h2
  have e3 := sq_sqrt g0
  have e4 := sq_sqrt g2
  have p1 := sin_sq_add_cos_sq φ
  have p2 := sin_sq_add_cos_sq ψ
  set a := √t
  set b := √(1 - t)
  set c := √τ
  set d := √(1 - τ)
  have e5 : t = a ^ 2 := e1.symm
  have e6 : τ = c ^ 2 := e3.symm
  have f1 : b ^ 2 = 1 - a ^ 2 := by rw [e2, e5]
  have f2 : d ^ 2 = 1 - c ^ 2 := by rw [e4, e6]
  rw [e5, e6]
  linear_combination (4 * a ^ 2 * b ^ 2 - 4 * a ^ 2 * d ^ 2) * p1
    + (4 * c ^ 2 * d ^ 2 - 4 * c ^ 2 * b ^ 2) * p2
    + 4 * (a ^ 2 - c ^ 2) * f1 - 4 * (a ^ 2 - c ^ 2) * f2

/-- The height of `x` seen from the pole `u`: `|x - u|² / 4`. -/
noncomputable def height (u x : S2) : ℝ := dist x u ^ 2 / 4

lemma height_nonneg (u x : S2) : 0 ≤ height u x := by unfold height; positivity

lemma height_le_one (u x : S2) : height u x ≤ 1 := by
  have h : dist (x : E3) (u : E3) ≤ 2 := by
    rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    simp
    norm_num
  have h' : dist x u ≤ 2 := h
  have h0 : 0 ≤ dist x u := dist_nonneg
  unfold height; nlinarith

lemma height_south_pt {τ ψ : ℝ} (g0 : 0 ≤ τ) (g1 : τ ≤ 1) : height south (pt τ ψ) = τ := by
  unfold height south
  rw [dist_comm, dist_pt_pt le_rfl zero_le_one g0 g1]
  have : ‖lin (spinA τ ψ) (spinB τ) 0 0‖ = √τ := by
    simp [lin, spinA, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (sqrt_nonneg τ)]
  rw [this, mul_pow, sq_sqrt g0]; ring

lemma capCount_eq (X : Fin n → S2) (u : S2) (x : ℝ) :
    capCount X u x = (Finset.univ.filter fun i => height u (X i) ≤ x).card := by
  unfold capCount height
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h <;> linarith

/-! ## Frames -/

/-- A linear isometry taking the south pole to `u`. -/
noncomputable def frame (u : S2) : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ ((south : E3) - (u : E3)))ᗮ.reflection

lemma frame_south (u : S2) : frame u (south : E3) = (u : E3) :=
  Submodule.reflection_sub (by
    rw [mem_sphere_zero_iff_norm.1 south.2, mem_sphere_zero_iff_norm.1 u.2])

/-- The action of the frame on the sphere. -/
noncomputable def act (e : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ S2 where
  toFun x := ⟨e x.1, by simp [mem_sphere_zero_iff_norm.1 x.2]⟩
  invFun x := ⟨e.symm x.1, by simp [mem_sphere_zero_iff_norm.1 x.2]⟩
  left_inv x := by simp
  right_inv x := by simp

lemma dist_act (e : E3 ≃ₗᵢ[ℝ] E3) (x y : S2) : dist (act e x) (act e y) = dist x y :=
  e.dist_map x.1 y.1

lemma act_south (u : S2) : act (frame u) south = u := Subtype.ext (frame_south u)

lemma prodDist_act (e : E3 ≃ₗᵢ[ℝ] E3) (X : Fin n → S2) (y : S2) :
    prodDist (fun i => act e (X i)) (act e y) = prodDist X y := by
  simp [prodDist, dist_act]

lemma Pmax_act (e : E3 ≃ₗᵢ[ℝ] E3) (X : Fin n → S2) :
    Pmax (fun i => act e (X i)) = Pmax X := by
  unfold Pmax
  rw [← (act e).iSup_comp (g := fun y => prodDist (fun i => act e (X i)) y)]
  simp [prodDist_act]

/-! ## Polynomials and the sphere -/

/-- The weighted value of a polynomial of degree at most `n` at the point `(t, φ)`:
`∑ p_k t^{k/2} (1-t)^{(n-k)/2} e^{ikφ}`. -/
noncomputable def ws (n : ℕ) (p : ℂ[X]) (t φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    p.coeff k * ((√t : ℂ) ^ k * (√(1 - t) : ℂ) ^ (n - k)) * Complex.exp (φ * Complex.I) ^ k

lemma continuous_ws (n : ℕ) (p : ℂ[X]) : Continuous fun q : ℝ × ℝ => ws n p q.1 q.2 := by
  unfold ws
  fun_prop

/-- For `t < 1` the weighted value is `(1-t)^{n/2} p(z)` with `|z|² = t/(1-t)`. -/
lemma ws_eq_eval {p : ℂ[X]} (hp : p.natDegree ≤ n) {t : ℝ} (ht : t < 1) (φ : ℝ) :
    ws n p t φ = (√(1 - t) : ℂ) ^ n *
      p.eval (((√t / √(1 - t) : ℝ) : ℂ) * Complex.exp (φ * Complex.I)) := by
  have h : (√(1 - t) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, sqrt_eq_zero']
    linarith
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e : (√(1 - t) : ℂ) ^ n = (√(1 - t) : ℂ) ^ (n - k) * (√(1 - t) : ℂ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [e, Complex.ofReal_div, mul_pow, div_pow]
  have h' := pow_ne_zero k h
  field_simp

lemma natDegree_prod_linear_le (α β : Fin n → ℂ) :
    (∏ i, (C (β i) * X - C (α i))).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ i ∈ Finset.univ, (C (β i) * X - C (α i)).natDegree ≤ 1 := by
    intro i _
    refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C (α i)).le.trans zero_le_one))
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  exact (Finset.sum_le_sum h).trans (by simp)

/-- A product of `n` linear factors, expanded homogeneously. -/
lemma ws_prod (α β : Fin n → ℂ) {t : ℝ} (ht : t ≤ 1) (φ : ℝ) :
    ws n (∏ i, (C (β i) * X - C (α i))) t φ = ∏ i, lin (α i) (β i) t φ := by
  have hdeg := natDegree_prod_linear_le α β
  generalize hp : (∏ i, (C (β i) * X - C (α i))) = p at hdeg ⊢
  have key : Set.EqOn (fun t => ws n p t φ) (fun t => ∏ i, lin (α i) (β i) t φ)
      (Set.Iio 1) := by
    intro s hs
    have h : (√(1 - s) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, sqrt_eq_zero']
      have : s < 1 := hs
      linarith
    simp only
    rw [ws_eq_eval hdeg hs, ← hp, eval_prod,
      show (√(1 - s) : ℂ) ^ n = ∏ _i : Fin n, (√(1 - s) : ℂ) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [eval_sub, eval_mul, eval_C, eval_X, lin, Complex.ofReal_div]
    field_simp
  have c1 : Continuous fun s => ws n p s φ := by
    unfold ws
    fun_prop
  have c2 : Continuous fun s => ∏ i, lin (α i) (β i) s φ := by
    refine continuous_finsetProd _ fun i _ => ?_
    unfold lin
    fun_prop
  have h2 := key.closure c1 c2
  rw [closure_Iio] at h2
  exact h2 ht

/-- Every tuple is the zero tuple of a polynomial: its distance product is the
weighted modulus of a product of linear factors. -/
lemma exists_spinors (X : Fin n → S2) :
    ∃ τ ψ : Fin n → ℝ, (∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, X i = pt (τ i) (ψ i) := by
  choose τ hτ ψ h using fun i => exists_pt (X i)
  exact ⟨τ, ψ, hτ, h⟩

/-- The polynomial of a tuple. -/
noncomputable def tuplePoly (τ ψ : Fin n → ℝ) : ℂ[X] :=
  ∏ i, (C (spinB (τ i)) * X - C (spinA (τ i) (ψ i)))

lemma prodDist_eq_ws {τ ψ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (φ : ℝ) :
    prodDist (fun i => pt (τ i) (ψ i)) (pt t φ) = 2 ^ n * ‖ws n (tuplePoly τ ψ) t φ‖ := by
  unfold tuplePoly prodDist
  rw [ws_prod _ _ h1, norm_prod,
    show (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => dist_pt_pt h0 h1 (hτ i).1 (hτ i).2 _ _

/-! ## Means over latitude circles -/

/-- Mean over the longitude of `log` of one chord. -/
noncomputable def chordMean (t τ : ℝ) : ℝ := log (max (t * (1 - τ)) (τ * (1 - t))) / 2

lemma circleAverage_log_norm_mul_sub {r : ℝ} (hr : r ≠ 0) (b a : ℂ) (h : b ≠ 0 ∨ a ≠ 0) :
    circleAverage (fun z => log ‖b * z - a‖) 0 r = log (max (‖b‖ * |r|) ‖a‖) := by
  rcases eq_or_ne b 0 with hb | hb
  · have ha : a ≠ 0 := h.resolve_left (not_not.2 hb)
    simp [hb, circleAverage_const]
  have e : (fun z => log ‖b * z - a‖) =ᶠ[Filter.codiscreteWithin (Metric.sphere 0 |r|)]
      fun z => log ‖b‖ + log ‖z - a / b‖ := by
    filter_upwards [compl_singleton_mem_codiscreteWithin (s := Metric.sphere (0 : ℂ) |r|) (a / b)]
      with z hz
    have hz' : z - a / b ≠ 0 := sub_ne_zero.2 hz
    rw [show b * z - a = b * (z - a / b) by field_simp, norm_mul,
      log_mul (norm_ne_zero_iff.2 hb) (norm_ne_zero_iff.2 hz')]
  rw [circleAverage_congr_codiscreteWithin e hr,
    circleAverage_fun_add (circleIntegrable_const _ _ _) (circleIntegrable_log_norm_sub_const r),
    circleAverage_const, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr]
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hr' : 0 < |r| := abs_pos.2 hr
  rw [zero_sub, norm_neg, norm_div]
  have e2 : r⁻¹ = r⁻¹ := rfl
  have e3 : log⁺ (r⁻¹ * (‖a‖ / ‖b‖)) = log⁺ (|r|⁻¹ * (‖a‖ / ‖b‖)) := by
    rcases abs_choice r with h | h <;> rw [h]
    rw [inv_neg, neg_mul, posLog_neg]
  rw [e3, ← log_abs r]
  rcases le_total ‖a‖ (‖b‖ * |r|) with h1 | h1
  · rw [max_eq_left h1, (posLog_eq_zero_iff _).2, log_mul hb'.ne' hr'.ne']
    · ring
    rw [abs_of_nonneg (by positivity), inv_mul_eq_div, div_div, div_le_one (by positivity)]
    exact h1
  · have ha : 0 < ‖a‖ := lt_of_lt_of_le (by positivity) h1
    have h2 : 1 ≤ |r|⁻¹ * (‖a‖ / ‖b‖) := by
      rw [inv_mul_eq_div, div_div, one_le_div (by positivity)]
      exact h1
    rw [max_eq_right h1, posLog_eq_log (h2.trans (le_abs_self _)),
      log_mul (inv_ne_zero hr'.ne') (div_pos ha hb').ne', log_inv, log_div ha.ne' hb'.ne']
    ring

lemma norm_spinA {τ ψ : ℝ} : ‖spinA τ ψ‖ = √τ := by
  simp [spinA, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (sqrt_nonneg τ)]

lemma norm_spinB {τ : ℝ} : ‖spinB τ‖ = √(1 - τ) := by
  simp [spinB, abs_of_nonneg (sqrt_nonneg _)]

/-- The mean over the longitude of the logarithm of one linear factor. -/
lemma mean_log_lin {t τ ψ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ φ in (0 : ℝ)..2 * π, log ‖lin (spinA τ ψ) (spinB τ) t φ‖
      = 2 * π * chordMean t τ := by
  obtain ⟨t0, t1⟩ := ht
  have t1' : 0 < 1 - t := by linarith
  have τ1 : 0 ≤ 1 - τ := by linarith [hτ.2]
  have hne : spinB τ ≠ 0 ∨ spinA τ ψ * (√(1 - t) : ℂ) ≠ 0 := by
    rcases lt_or_eq_of_le hτ.2 with h | h
    · left
      rw [← norm_ne_zero_iff, norm_spinB, Ne, sqrt_eq_zero']
      linarith
    · right
      rw [← norm_ne_zero_iff, norm_mul, norm_spinA, h, Complex.norm_real,
        Real.norm_of_nonneg (sqrt_nonneg _), sqrt_one, one_mul]
      exact (sqrt_pos.2 t1').ne'
  have h := circleAverage_log_norm_mul_sub (r := √t) (sqrt_pos.2 t0).ne' _ _ hne
  rw [circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h
  have e : (fun φ => log ‖lin (spinA τ ψ) (spinB τ) t φ‖) = fun φ =>
      log ‖spinB τ * circleMap 0 √t φ - spinA τ ψ * (√(1 - t) : ℂ)‖ := by
    ext φ
    simp [lin, circleMap]
  rw [e, h, chordMean]
  congr 1
  rw [norm_mul, norm_spinA, norm_spinB, abs_of_nonneg (sqrt_nonneg _), Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), ← sqrt_mul τ1, ← sqrt_mul hτ.1,
    ← sqrt_monotone.map_max, log_sqrt, mul_comm t]
  exact le_max_of_le_left (mul_nonneg τ1 t0.le)

end SphericalCapDiscrepancy
