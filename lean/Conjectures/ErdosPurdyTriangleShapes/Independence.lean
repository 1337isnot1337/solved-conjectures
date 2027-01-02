import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.ComputeDegree

/-!
# Independence of the two remaining rotations

For `cos α = u`, `cos β = 2 u / (1 + u)` and `cos Δ = -(1 + u) / 2`, where `α` has finite order and
`-1/3 < u < 1`, `u ≠ 0`, the angles `β` and `Δ` satisfy no integer relation.
-/

namespace ErdosPurdyTriangleShapes

open Polynomial

/-! ### Cosine polynomials -/

lemma aeval_num {A : Type*} [CommRing A] (x : A) (k : ℤ) : aeval x (C k : ℤ[X]) = (k : A) := by
  rw [aeval_C, eq_intCast]

/-- Monic integer polynomials with `p n (z + 1 / z) = z ^ n + 1 / z ^ n`. -/
noncomputable def cosP : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => X
  | n + 2 => X * cosP (n + 1) - cosP n

lemma cos_add_two (θ : Real.Angle) (n : ℕ) :
    ((n + 2) • θ).cos = 2 * θ.cos * ((n + 1) • θ).cos - (n • θ).cos := by
  have h1 : (n + 2) • θ = (n + 1) • θ + θ := by rw [show n + 2 = n + 1 + 1 by ring, succ_nsmul]
  have h2 : n • θ = (n + 1) • θ + -θ := by rw [succ_nsmul]; abel
  rw [h1, h2, Real.Angle.cos_add, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg]
  ring

lemma cosP_cos (θ : Real.Angle) : ∀ n, aeval (2 * θ.cos) (cosP n) = 2 * (n • θ).cos
  | 0 => by rw [cosP, aeval_num]; simp
  | 1 => by simp [cosP]
  | n + 2 => by
    rw [cosP, map_sub, map_mul, aeval_X, cosP_cos θ (n + 1), cosP_cos θ n, cos_add_two]; ring

lemma cosP_inv {K : Type*} [Field K] {y : K} (hy : y ≠ 0) :
    ∀ n, aeval (y + y⁻¹) (cosP n) = y ^ n + y⁻¹ ^ n
  | 0 => by rw [cosP, aeval_num]; norm_num
  | 1 => by simp [cosP]
  | n + 2 => by
    rw [cosP, map_sub, map_mul, aeval_X, cosP_inv hy (n + 1), cosP_inv hy n]
    have h1 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    linear_combination (y ^ n + y⁻¹ ^ n) * h1

lemma cosP_degree : ∀ n, (cosP (n + 1) - X ^ (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) ∧
    (cosP n).degree < ((n + 1 : ℕ) : WithBot ℕ)
  | 0 => by
    constructor
    · simp [cosP]
    · simp only [cosP]
      exact lt_of_le_of_lt (degree_C_le (a := (2 : ℤ))) (by norm_num)
  | n + 1 => by
    obtain ⟨h1, h2⟩ := cosP_degree n
    have h3 : (cosP (n + 1)).degree < ((n + 1 + 1 : ℕ) : WithBot ℕ) := by
      have : cosP (n + 1) = (cosP (n + 1) - X ^ (n + 1)) + X ^ (n + 1) := by ring
      rw [this]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt (h1.trans ?_) ?_)
      · exact_mod_cast Nat.lt_succ_self _
      · rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self _
    refine ⟨?_, h3⟩
    have : cosP (n + 1 + 1) - X ^ (n + 1 + 1) = X * (cosP (n + 1) - X ^ (n + 1)) - cosP n := by
      rw [cosP]; ring
    rw [this]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ (h2.trans ?_))
    · rw [degree_mul, degree_X]
      have : ((n + 1 + 1 : ℕ) : WithBot ℕ) = 1 + (n + 1 : ℕ) := by push_cast; ring
      rw [this]
      exact WithBot.add_lt_add_left (by simp) h1
    · exact_mod_cast Nat.lt_succ_self _

/-- No real number below `-2` is a root of `cosP n - 2`. -/
lemma cosP_ne_two {x : ℝ} (hx : x < -2) {n : ℕ} (hn : 0 < n) : aeval x (cosP n) ≠ 2 := by
  set s := √(x ^ 2 - 4) with hs
  have h0 : 0 ≤ x ^ 2 - 4 := by nlinarith
  have hs2 : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt h0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set y := (x - s) / 2 with hy
  have hy1 : y < -1 := by rw [hy]; linarith
  have hy0 : y ≠ 0 := by linarith
  have hx' : x = y + y⁻¹ := by
    have : y * x = y * y + 1 := by rw [hy]; nlinarith
    field_simp; linarith
  rw [hx', cosP_inv hy0]
  intro h
  have h1 : (y ^ n - 1) ^ 2 = 0 := by
    have h2 : y ^ n * y⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
    have h3 : y⁻¹ ^ n = 2 - y ^ n := by linarith
    rw [h3] at h2; linarith
  have h4 : y ^ n = 1 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h1
    linarith
  have h5 : |y| ^ n = 1 := by rw [← abs_pow, h4, abs_one]
  have h6 : 1 < |y| := by rw [abs_of_neg (by linarith)]; linarith
  exact (one_lt_pow₀ h6 hn.ne').ne' h5

/-! ### The cosine is not integral -/

section Integral

variable {α : Real.Angle} {u : ℝ}

lemma toCircle_nsmul (θ : Real.Angle) (n : ℕ) : (n • θ).toCircle = θ.toCircle ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Real.Angle.toCircle_add, ih, pow_succ]

lemma toCircle_inj {a b : Real.Angle} (h : a.toCircle = b.toCircle) : a = b := by
  rw [← Real.Angle.arg_toCircle a, h, Real.Angle.arg_toCircle]

/-- The complex number on the unit circle. -/
noncomputable def ez (θ : Real.Angle) : ℂ := (θ.toCircle : ℂ)

lemma ez_primitive (θ : Real.Angle) : IsPrimitiveRoot (ez θ) (addOrderOf θ) := by
  have key : ∀ l : ℕ, ez θ ^ l = 1 ↔ l • θ = 0 := by
    intro l
    unfold ez
    rw [← Circle.coe_pow, Circle.coe_eq_one, ← toCircle_nsmul]
    exact ⟨fun h => toCircle_inj (h.trans Real.Angle.toCircle_zero.symm), fun h => by rw [h]; simp⟩
  refine ⟨(key _).2 (addOrderOf_nsmul_eq_zero θ), fun l hl => ?_⟩
  exact addOrderOf_dvd_of_nsmul_eq_zero ((key l).1 hl)

lemma ez_add_inv (θ : Real.Angle) : ez θ + (ez θ)⁻¹ = ((2 * θ.cos : ℝ) : ℂ) := by
  unfold ez
  rw [← Circle.coe_inv, ← Real.Angle.toCircle_neg, Real.Angle.coe_toCircle, Real.Angle.coe_toCircle,
    Real.Angle.cos_neg, Real.Angle.sin_neg]
  push_cast; ring

/-- A cosine of finite order strictly between `-1` and `1`, other than zero, is not integral. -/
lemma not_integral_cos (hα : α.cos = u) (hfin : 0 < addOrderOf α) (h1 : -1 < u) (h2 : u < 1)
    (h0 : u ≠ 0) : ¬ IsIntegral ℤ u := by
  intro hint
  set z := ez α with hz
  have hp := ez_primitive α
  have hzint : IsIntegral ℚ z := (hp.isIntegral hfin).tower_top
  let K := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hzint
  have : NumberField K := ⟨⟩
  set g : K := IntermediateField.AdjoinSimple.gen ℚ z
  have hg : (g : ℂ) = z := IntermediateField.AdjoinSimple.coe_gen ℚ z
  set x : K := (g + g⁻¹) / 2
  have hx : (x : ℂ) = u := by
    have h3 : (x : ℂ) = ((g : ℂ) + (g : ℂ)⁻¹) / 2 := by push_cast [x]; rfl
    rw [h3, hg, ez_add_inv, hα]; push_cast; ring
  have hxint : IsIntegral ℤ x := by
    have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
    refine (isIntegral_algHom_iff ((algebraMap K ℂ).toIntAlgHom) hinj).1 ?_
    change IsIntegral ℤ (x : ℂ)
    rw [hx]
    exact hint.map (Complex.ofRealHom.toIntAlgHom)
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at hx
    exact h0 (Complex.ofReal_eq_zero.1 hx.symm)
  have hg1 : g ^ addOrderOf α = 1 := by
    apply Subtype.ext
    push_cast
    rw [hg]; exact hp.pow_eq_one
  obtain ⟨n, hn, hxn⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx0 hxint (by
    intro φ
    have h4 : ‖φ g‖ = 1 := by
      have : (φ g) ^ addOrderOf α = 1 := by rw [← map_pow, hg1, map_one]
      exact Complex.norm_eq_one_of_pow_eq_one this hfin.ne'
    change ‖φ ((g + g⁻¹) / 2)‖ ≤ 1
    rw [map_div₀, map_add, map_inv₀, norm_div]
    have h5 := norm_add_le (φ g) (φ g)⁻¹
    rw [norm_inv, h4] at h5
    have : ‖φ 2‖ = 2 := by rw [map_ofNat]; simp
    rw [this, div_le_one two_pos]
    norm_num at h5 ⊢; exact h5)
  have h6 : (u : ℂ) ^ n = 1 := by rw [← hx]; exact_mod_cast congrArg Subtype.val hxn
  have h7 : u ^ n = 1 := by exact_mod_cast h6
  have h8 : |u| ^ n = 1 := by rw [← abs_pow, h7, abs_one]
  have h9 : |u| < 1 := abs_lt.2 ⟨h1, h2⟩
  exact (pow_lt_one₀ (abs_nonneg _) h9 (by omega)).ne h8

end Integral

/-! ### The relation with a nonzero multiple of `Δ` -/

/-- `X ^ n * cosP n (4 + 4 / X)` as an integer polynomial. -/
noncomputable def revP : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4 * X + C 4
  | n + 2 => (C 4 * X + C 4) * revP (n + 1) - X ^ 2 * revP n

lemma revP_eval {x : ℝ} (hx : x ≠ 0) : ∀ n, aeval x (revP n) = x ^ n * aeval (4 + 4 / x) (cosP n)
  | 0 => by rw [revP, cosP, aeval_num, aeval_num]; simp
  | 1 => by
    rw [revP, cosP, map_add, map_mul, aeval_num, aeval_X, aeval_X]; push_cast; field_simp
  | n + 2 => by
    rw [revP, cosP, map_sub, map_mul, map_mul, map_sub, map_mul, aeval_X, revP_eval hx (n + 1),
      revP_eval hx n]
    have h1 : aeval x (C 4 * X + C 4 : ℤ[X]) = x * (4 + 4 / x) := by
      rw [map_add, map_mul, aeval_num, aeval_X]; push_cast; field_simp
    have h2 : aeval x (X ^ 2 : ℤ[X]) = x ^ 2 := by simp
    rw [h1, h2]; ring

lemma revP_natDegree : ∀ n, (revP n).natDegree ≤ n
  | 0 => by simp only [revP]; exact (natDegree_C _).le
  | 1 => by simp only [revP]; compute_degree
  | n + 2 => by
    rw [revP]
    have h1 := revP_natDegree (n + 1)
    have h2 := revP_natDegree n
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have : (C 4 * X + C 4 : ℤ[X]).natDegree ≤ 1 := by compute_degree
      omega
    · refine natDegree_mul_le.trans ?_
      have : (X ^ 2 : ℤ[X]).natDegree ≤ 2 := by compute_degree
      omega

lemma integral_of_relation {x : ℝ} (hx : x ≠ 0) {a b : ℕ}
    (h : aeval x (cosP (a + 1)) = aeval (4 + 4 / x) (cosP b)) : IsIntegral ℤ x := by
  refine ⟨X ^ (a + 1 + b) + (X ^ b * (cosP (a + 1) - X ^ (a + 1)) - revP b), ?_, ?_⟩
  · refine monic_X_pow_add ?_
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · rw [degree_mul, degree_X_pow]
      have : ((a + 1 + b : ℕ) : WithBot ℕ) = (b : ℕ) + (a + 1 : ℕ) := by push_cast; ring
      rw [this]
      exact WithBot.add_lt_add_left (by simp) (cosP_degree a).1
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := revP_natDegree b
      exact_mod_cast (show (revP b).natDegree < a + 1 + b by omega)
  · rw [← aeval_def, map_add, map_sub, map_mul, map_sub, revP_eval hx, h]
    simp only [map_pow, aeval_X]
    rw [← h]; ring

/-! ### The case without `Δ` -/

/-- `((X + 1) ^ 2) ^ n * cosP n (4 (X ^ 2 + 1) / (X + 1) ^ 2)` as an integer polynomial. -/
noncomputable def homP : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4 * (X ^ 2 + 1)
  | n + 2 => C 4 * (X ^ 2 + 1) * homP (n + 1) - ((X + 1) ^ 2) ^ 2 * homP n

lemma homP_eval {z : ℂ} (hz : z + 1 ≠ 0) : ∀ n,
    aeval z (homP n) = ((z + 1) ^ 2) ^ n * aeval (4 * (z ^ 2 + 1) / (z + 1) ^ 2) (cosP n)
  | 0 => by rw [homP, cosP, aeval_num, aeval_num]; simp
  | 1 => by
    rw [homP, cosP, map_mul, aeval_num, aeval_X]
    simp only [map_add, map_pow, map_one, aeval_X]; push_cast; field_simp
  | n + 2 => by
    rw [homP, cosP, map_sub, map_mul, map_mul, map_mul, map_sub, map_mul, aeval_X,
      homP_eval hz (n + 1), homP_eval hz n, aeval_num]
    simp only [map_add, map_pow, map_one, aeval_X]; push_cast
    generalize aeval (4 * (z ^ 2 + 1) / (z + 1) ^ 2) (cosP (n + 1)) = p
    generalize aeval (4 * (z ^ 2 + 1) / (z + 1) ^ 2) (cosP n) = q
    field_simp
    ring

lemma ez_ne {θ : Real.Angle} (h : θ.cos ≠ -1) : ez θ + 1 ≠ 0 := by
  intro h1
  have h2 : ez θ = -1 := by linear_combination h1
  have h3 := ez_add_inv θ
  rw [h2] at h3
  have h4 : ((2 * θ.cos : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) := by rw [← h3]; push_cast; norm_num
  have := Complex.ofReal_injective h4
  exact h (by linarith)

lemma ez_ratio {θ : Real.Angle} (h : θ.cos ≠ -1) :
    4 * (ez θ ^ 2 + 1) / (ez θ + 1) ^ 2 = ((4 * θ.cos / (1 + θ.cos) : ℝ) : ℂ) := by
  have h1 := ez_ne h
  have h0 : ez θ ≠ 0 := Circle.coe_ne_zero _
  have h2 := ez_add_inv θ
  have h3 : ((1 + θ.cos : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; intro h4; exact h (by linarith)
  have h4 : ez θ ^ 2 + 1 = ez θ * ((2 * θ.cos : ℝ) : ℂ) := by rw [← h2]; field_simp
  rw [Complex.ofReal_div, div_eq_div_iff (pow_ne_zero _ h1) h3, h4]
  have h5 : (ez θ + 1) ^ 2 = ez θ * (2 * ((1 + θ.cos : ℝ) : ℂ)) := by
    push_cast at h4 ⊢; linear_combination h4
  rw [h5]; push_cast; ring

lemma aeval_real (x : ℝ) (p : ℤ[X]) : aeval (x : ℂ) p = ((aeval x p : ℝ) : ℂ) :=
  (aeval_algebraMap_apply ℂ x p)

/-- The relation passes to every angle of the same finite order. -/
lemma conj_relation {θ η : Real.Angle} (h : addOrderOf θ = addOrderOf η) (hθ : 0 < addOrderOf θ)
    (h1 : θ.cos ≠ -1) (h2 : η.cos ≠ -1) {b : ℕ}
    (hb : aeval (4 * θ.cos / (1 + θ.cos)) (cosP b) = 2) :
    aeval (4 * η.cos / (1 + η.cos)) (cosP b) = 2 := by
  set G : ℤ[X] := homP b - C 2 * ((X + 1) ^ 2) ^ b
  have key : ∀ {φ : Real.Angle}, φ.cos ≠ -1 → (aeval (ez φ) G = 0 ↔
      aeval (4 * φ.cos / (1 + φ.cos)) (cosP b) = 2) := by
    intro φ hφ
    have hne := ez_ne hφ
    simp only [G, map_sub, map_mul, aeval_num, homP_eval hne, ez_ratio hφ, aeval_real]
    simp only [map_add, map_pow, map_one, aeval_X]
    have h3 : ((ez φ + 1) ^ 2) ^ b ≠ 0 := by positivity
    rw [mul_comm, ← sub_mul, mul_eq_zero, or_iff_left h3, sub_eq_zero]
    rw [show ((2 : ℤ) : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_inj]
  rw [← key h2]
  have h4 := (key h1).2 hb
  have h5 := ez_primitive θ
  have h6 := ez_primitive η
  rw [← h] at h6
  have h7 : minpoly ℤ (ez θ) ∣ G := minpoly.isIntegrallyClosed_dvd (h5.isIntegral hθ) h4
  rw [← cyclotomic_eq_minpoly h5 hθ, cyclotomic_eq_minpoly h6 hθ] at h7
  obtain ⟨Q, hQ⟩ := h7
  rw [hQ, map_mul, minpoly.aeval, zero_mul]

lemma order_angle {c l : ℕ} (hl : 0 < l) (h : c.gcd l = 1) :
    addOrderOf ((2 * Real.pi * c / l : ℝ) : Real.Angle) = l := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h1 := AddCircle.addOrderOf_div_of_gcd_eq_one (p := 2 * Real.pi) hl h
  rw [show (2 * Real.pi * c / l : ℝ) = c / l * (2 * Real.pi) by ring]
  exact h1

lemma cos_bound {c l k : ℕ} (hl : 0 < l) (hc : 2 * c + k = l) (hk : 0 < k) (h : 7 * k ≤ 2 * l) :
    ((2 * Real.pi * c / l : ℝ) : Real.Angle).cos < -1 / 3 ∧
      ((2 * Real.pi * c / l : ℝ) : Real.Angle).cos ≠ -1 := by
  have hl' : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have h1 : (2 * Real.pi * c / l : ℝ) = Real.pi - Real.pi * k / l := by
    have : (2 * c + k : ℝ) = l := by exact_mod_cast hc
    field_simp; linarith
  have h2 : 0 < Real.pi * k / l := by positivity
  have h3 : Real.pi * k / l ≤ 1 := by
    rw [div_le_one hl']
    have : (7 * k : ℝ) ≤ 2 * l := by exact_mod_cast h
    have := Real.pi_lt_d2
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    nlinarith
  rw [Real.Angle.cos_coe, h1, Real.cos_pi_sub]
  have h4 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * k / l)
  refine ⟨by nlinarith, fun h5 => ?_⟩
  have h6 : Real.cos (Real.pi * k / l) = 1 := by linarith
  have h7 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) h2
  rw [Real.cos_zero, h6] at h7
  exact lt_irrefl _ h7

lemma exists_conj {l : ℕ} (h5 : 5 ≤ l) (h6 : l ≠ 6) (h10 : l ≠ 10) :
    ∃ η : Real.Angle, addOrderOf η = l ∧ η.cos < -1 / 3 ∧ η.cos ≠ -1 := by
  have go : ∀ c k : ℕ, 2 * c + k = l → 0 < k → 7 * k ≤ 2 * l → c.gcd l = 1 →
      ∃ η : Real.Angle, addOrderOf η = l ∧ η.cos < -1 / 3 ∧ η.cos ≠ -1 := fun c k h1 h2 h3 h4 =>
    ⟨_, order_angle (by omega) h4, cos_bound (by omega) h1 h2 h3⟩
  rcases Nat.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · refine go (m - 1) 2 (by omega) two_pos (by omega) ?_
      have h1 : Nat.gcd (m - 1) 2 = 1 := by
        rw [Nat.gcd_comm]; exact (Nat.coprime_two_left).2 ⟨q - 1, by omega⟩
      have h2 : l = 2 + (m - 1) * 2 := by omega
      rw [h2, Nat.gcd_add_mul_left_right, h1]
    · refine go (m - 2) 4 (by omega) (by norm_num) (by omega) ?_
      have h1 : Nat.gcd (m - 2) 4 = 1 := by
        rw [Nat.gcd_comm, show 4 = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).2 ⟨q - 1, by omega⟩)
      have h2 : l = 4 + (m - 2) * 2 := by omega
      rw [h2, Nat.gcd_add_mul_left_right, h1]
  · refine go m 1 (by omega) one_pos (by omega) ?_
    rw [hm, mul_comm, add_comm, Nat.gcd_add_mul_left_right, Nat.gcd_one_right]

lemma not_integral_rat {q : ℚ} (hq : q.den ≠ 1) : ¬ IsIntegral ℤ ((q : ℚ) : ℝ) := by
  intro h
  have h1 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff ((algebraMap ℚ ℝ).toIntAlgHom) (algebraMap ℚ ℝ).injective).1 h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  apply hq
  rw [← hz]; simp

lemma cosP_integral {x : ℝ} {b : ℕ} (hb : 0 < b) (h : aeval x (cosP b) = 2) : IsIntegral ℤ x := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  refine ⟨X ^ (n + 1) + ((cosP (n + 1) - X ^ (n + 1)) - C 2), ?_, ?_⟩
  · refine monic_X_pow_add (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (cosP_degree n).1 ?_))
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos n)
  · rw [← aeval_def, map_add, map_sub, map_sub, aeval_num, h]
    simp only [map_pow, aeval_X]; push_cast; ring

lemma cos_mul_two (θ : Real.Angle) : ((2 : ℕ) • θ).cos = 2 * θ.cos ^ 2 - 1 := by
  have := cos_add_two θ 0
  simp only [zero_add, one_nsmul, zero_nsmul, Real.Angle.cos_zero] at this
  rw [this]; ring

lemma cos_mul_three (θ : Real.Angle) : ((3 : ℕ) • θ).cos = 4 * θ.cos ^ 3 - 3 * θ.cos := by
  have := cos_add_two θ 1
  simp only [one_nsmul, Nat.reduceAdd, cos_mul_two] at this
  rw [this]; ring

lemma cos_mul_four (θ : Real.Angle) : ((4 : ℕ) • θ).cos = 8 * θ.cos ^ 4 - 8 * θ.cos ^ 2 + 1 := by
  have := cos_add_two θ 2
  simp only [Nat.reduceAdd, cos_mul_two, cos_mul_three] at this
  rw [this]; ring

lemma cos_mul_five (θ : Real.Angle) :
    ((5 : ℕ) • θ).cos = 16 * θ.cos ^ 5 - 20 * θ.cos ^ 3 + 5 * θ.cos := by
  have := cos_add_two θ 3
  simp only [Nat.reduceAdd, cos_mul_four, cos_mul_three] at this
  rw [this]; ring

lemma nsmul_cos {θ : Real.Angle} {n : ℕ} (h : n • θ = 0) : (n • θ).cos = 1 := by
  rw [h, Real.Angle.cos_zero]

lemma order_ge_five {α : Real.Angle} (h1 : -1 / 3 < α.cos) (h2 : α.cos < 1) (h0 : α.cos ≠ 0)
    (hl : 0 < addOrderOf α) : 5 ≤ addOrderOf α := by
  have h := nsmul_cos (addOrderOf_nsmul_eq_zero α)
  by_contra hc
  have hlt : addOrderOf α < 5 := not_le.1 hc
  generalize addOrderOf α = l at *
  interval_cases l
  · rw [one_nsmul] at h; linarith
  · rw [cos_mul_two] at h; nlinarith
  · rw [cos_mul_three] at h
    have h3 : (α.cos - 1) * (2 * α.cos + 1) ^ 2 = 0 := by linear_combination h
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · have := pow_eq_zero_iff two_ne_zero |>.1 h4; linarith
  · rw [cos_mul_four] at h
    have h3 : α.cos ^ 2 * ((α.cos - 1) * (α.cos + 1)) = 0 := by linear_combination h / 8
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h0 (pow_eq_zero_iff two_ne_zero |>.1 h4)
    · rcases mul_eq_zero.1 h4 with h5 | h5 <;> linarith

lemma cos_one {θ : Real.Angle} (h : θ.cos = 1) : θ = 0 := by
  rw [← Real.Angle.cos_zero, Real.Angle.cos_eq_iff_eq_or_eq_neg, neg_zero, or_self] at h
  exact h

lemma half_order {α : Real.Angle} {n : ℕ} (hn : 0 < n) (h : addOrderOf α = 2 * n) :
    (n • α).cos = -1 := by
  have h1 := nsmul_cos (addOrderOf_nsmul_eq_zero α)
  rw [h, mul_nsmul', cos_mul_two] at h1
  have h2 : ((n • α).cos - 1) * ((n • α).cos + 1) = 0 := by linear_combination h1 / 2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exfalso
    have h4 : n • α = 0 := cos_one (by linarith)
    have := addOrderOf_dvd_of_nsmul_eq_zero h4
    rw [h] at this
    have := Nat.le_of_dvd hn this
    omega
  · linarith

lemma no_beta {α : Real.Angle} (h1 : -1 / 3 < α.cos) (h2 : α.cos < 1) (h0 : α.cos ≠ 0)
    (hl : 0 < addOrderOf α) {b : ℕ} (hb : 0 < b) :
    aeval (4 * α.cos / (1 + α.cos)) (cosP b) ≠ 2 := by
  intro h
  have h5 := order_ge_five h1 h2 h0 hl
  have hne : α.cos ≠ -1 := by linarith
  by_cases h6 : addOrderOf α = 6
  · have h7 := half_order (n := 3) (by norm_num) h6
    rw [cos_mul_three] at h7
    have h8 : (α.cos + 1) * (2 * α.cos - 1) ^ 2 = 0 := by linear_combination h7
    have h9 : α.cos = 1 / 2 := by
      rcases mul_eq_zero.1 h8 with h9 | h9
      · linarith
      · have := pow_eq_zero_iff two_ne_zero |>.1 h9; linarith
    have h10 := cosP_integral hb h
    rw [h9, show (4 * (1 / 2) / (1 + 1 / 2) : ℝ) = ((4 / 3 : ℚ) : ℝ) by norm_num] at h10
    exact not_integral_rat (by norm_num) h10
  by_cases h10 : addOrderOf α = 10
  · have h7 := half_order (n := 5) (by norm_num) h10
    rw [cos_mul_five] at h7
    have h8 : (α.cos + 1) * (4 * α.cos ^ 2 - 2 * α.cos - 1) ^ 2 = 0 := by linear_combination h7
    have h9 : 4 * α.cos ^ 2 - 2 * α.cos - 1 = 0 := by
      rcases mul_eq_zero.1 h8 with h9 | h9
      · exact absurd (by linarith) hne
      · exact pow_eq_zero_iff two_ne_zero |>.1 h9
    have h10 := (cosP_integral hb h).pow 2
    have h11 : (4 * α.cos / (1 + α.cos)) ^ 2 = ((16 / 5 : ℚ) : ℝ) := by
      have : 1 + α.cos ≠ 0 := by linarith
      push_cast; field_simp; linear_combination 16 * h9
    rw [h11] at h10
    exact not_integral_rat (by norm_num) h10
  obtain ⟨η, e1, e2, e3⟩ := exists_conj h5 h6 h10
  refine cosP_ne_two ?_ hb (conj_relation e1.symm hl hne e3 h)
  have e4 : 0 < 1 + η.cos := by
    have h12 : -1 ≤ η.cos := by rw [← Real.Angle.cos_toReal]; exact Real.neg_one_le_cos _
    have := lt_of_le_of_ne h12 (Ne.symm e3)
    linarith
  rw [div_lt_iff₀ e4]; linarith

/-- The rotations by `Δ` and `β` are independent over the integers. -/
theorem independent {α β Δ : Real.Angle} (h1 : -1 / 3 < α.cos) (h2 : α.cos < 1) (h0 : α.cos ≠ 0)
    (hl : 0 < addOrderOf α) (hβ : β.cos = 2 * α.cos / (1 + α.cos))
    (hΔ : Δ.cos = -(1 + α.cos) / 2) {j k : ℤ} (h : j • Δ = k • β) : j = 0 ∧ k = 0 := by
  have hn : ∀ (θ : Real.Angle) (i : ℤ), (i • θ).cos = (i.natAbs • θ).cos := by
    intro θ i
    rcases Int.natAbs_eq i with hi | hi
    · conv_lhs => rw [hi, natCast_zsmul]
    · conv_lhs => rw [hi, neg_zsmul, natCast_zsmul, Real.Angle.cos_neg]
  have h3 : aeval (2 * Δ.cos) (cosP j.natAbs) = aeval (2 * β.cos) (cosP k.natAbs) := by
    rw [cosP_cos, cosP_cos, ← hn, ← hn, h]
  have hu : 1 + α.cos ≠ 0 := by linarith
  have hX : 2 * Δ.cos = -(1 + α.cos) := by rw [hΔ]; ring
  have hY : 2 * β.cos = 4 * α.cos / (1 + α.cos) := by rw [hβ]; ring
  have hj : j = 0 := by
    by_contra hj
    obtain ⟨a, ha⟩ : ∃ a, j.natAbs = a + 1 := ⟨j.natAbs - 1, by omega⟩
    have h4 : 2 * β.cos = 4 + 4 / (2 * Δ.cos) := by rw [hX, hY]; field_simp; ring
    rw [ha, h4] at h3
    have h5 := integral_of_relation (by rw [hX]; exact neg_ne_zero.2 hu) h3
    refine not_integral_cos rfl hl (by linarith) h2 h0 ?_
    have h6 : α.cos = -(2 * Δ.cos) - 1 := by rw [hX]; ring
    rw [h6]
    exact h5.neg.sub isIntegral_one
  refine ⟨hj, ?_⟩
  by_contra hk
  refine no_beta h1 h2 h0 hl (b := k.natAbs) (by omega) ?_
  rw [← hY, ← h3, hj, Int.natAbs_zero, cosP, aeval_num]; norm_num

end ErdosPurdyTriangleShapes
