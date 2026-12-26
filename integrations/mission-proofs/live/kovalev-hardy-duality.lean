import Definitions.Def_Prove2MeKovalevHardyDuality

open Prove2MeKovalevHardyDuality
open scoped BigOperators


/-!
Exact rational certificates for results/kovalev-hardy-duality/PROOF.md,
Sections 3--5.  The analytic estimates connecting these comparisons to
Gaussian moments and Hardy norms are not asserted here.
-/

namespace KovalevRationalCertificate
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def logLower (q : Rat) : Rat :=
  2 * ((List.range 10).foldl
    (fun s j => s + q ^ (2*j+1) / ((2*j+1 : Nat) : Rat)) 0)

def logUpper (q : Rat) : Rat :=
  logLower q + 2*q^21 / (21*(1-q*q))

def atanLower (q : Rat) : Rat :=
  (List.range 10).foldl
    (fun s j => s + (if j % 2 = 0 then 1 else -1) *
      q ^ (2*j+1) / ((2*j+1 : Nat) : Rat)) 0

def atanUpper (q : Rat) : Rat := atanLower q + q^21/21

def piLower : Rat := 16*atanLower (1/5) - 4*atanUpper (1/239)
def piUpper : Rat := 16*atanUpper (1/5) - 4*atanLower (1/239)
def log320Lower : Rat := 8*logLower (1/3) + logLower (1/9)
def log320Upper : Rat := 8*logUpper (1/3) + logUpper (1/9)
def log30Lower : Rat := 5*logLower (1/3) - logUpper (1/31)
def log30Upper : Rat := 5*logUpper (1/3) - logLower (1/31)
def h30 : Rat := (List.range 30).foldl (fun s j => s + 1 / ((j+1 : Nat) : Rat)) 0
def gammaLower : Rat := h30 - log30Upper - 1/60
def gammaUpper : Rat := h30 - log30Lower - 1/62

theorem pi_comparison : 3 < piLower ∧ piLower < piUpper ∧ piUpper < 355/113 := by decide +kernel
theorem log320_comparison : 721/125 < log320Lower ∧ log320Lower < log320Upper ∧ log320Upper < 5769/1000 := by decide +kernel
theorem gamma_comparison : 577/1000 < gammaLower ∧ gammaLower < gammaUpper ∧ gammaUpper < 289/500 := by decide +kernel

def lowerL : Rat := 519/100
def upperL : Rat := 649/125

theorem L_lower_comparison : lowerL < log320Lower - gammaUpper := by decide +kernel
theorem L_upper_comparison : log320Upper - gammaLower < upperL := by decide +kernel

def rootBound : Rat := 250663/100000
theorem root_comparison : 2*(355/113 : Rat) < rootBound^2 := by decide +kernel

def c : Rat := 1/40
def z : Rat := 1/160
def w : Rat := z*z/4
def i0Upper : Rat := 1/(1-w)
def i0PrimeUpper : Rat := 2*w/(z*(1-w)^2)
def sUpper : Rat := w/(1-w)^2
def sPrimeUpper : Rat := 2*w*(1+w)/(z*(1-w)^3)
def kDifferenceLower : Rat :=
  1/z - upperL*(i0Upper+i0PrimeUpper) - sUpper - sPrimeUpper

theorem k_difference_positive : 0 < kDifferenceLower := by decide +kernel

def aLower : Rat := c*(1+z)*kDifferenceLower/(2*rootBound)
def bLower : Rat := (1+z)*lowerL/rootBound
def a0 : Rat := 7767/10000
def b0 : Rat := 2083/1000

theorem a_comparison : 0 < a0 ∧ a0 < aLower := by decide +kernel
theorem b_comparison : 0 < b0 ∧ b0 < bLower := by decide +kernel
theorem dimension_threshold : (2*500000 : Nat) = 1000^2 := by decide

def factor : Rat := 1-1/1000
def vLower : Rat := (a0*a0+c*(factor*b0)^2)^2+2*a0^4
def gap : Rat := vLower - (355/113 : Rat)^2/8

theorem quartic_exact : vLower = 1974576784456084845603270321/1600000000000000000000000000 := by decide +kernel
theorem gap_exact : gap = 8370960719747393508158728849/20430400000000000000000000000000 := by decide +kernel
theorem gap_positive : 0 < gap := by decide +kernel

#print axioms pi_comparison
#print axioms log320_comparison
#print axioms gamma_comparison
#print axioms L_lower_comparison
#print axioms L_upper_comparison
#print axioms root_comparison
#print axioms k_difference_positive
#print axioms a_comparison
#print axioms b_comparison
#print axioms dimension_threshold
#print axioms quartic_exact
#print axioms gap_exact
#print axioms gap_positive
end
end KovalevRationalCertificate


/-! The finite-dimensional fourth moment and the real inequalities used to
transfer the Gaussian estimates to Kovalev's counterfamily. -/

namespace KovalevHardySeparation

theorem pointwise_lower {u c x : ℝ} (hu : 0 ≤ u) (hc : 0 < c) (hx : 0 < x) :
    min x 1 / Real.sqrt (u+c)  ≤  x / Real.sqrt (u+c*x) := by
  have pos : 0 < u+c := by positivity
  have posx : 0 < u+c*x := by positivity
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 pos) (Real.sqrt_pos.2 posx)).2
  by_cases h : x ≤ 1
  · rw [min_eq_left h]
    apply mul_le_mul_of_nonneg_left _ hx.le
    apply Real.sqrt_le_sqrt
    nlinarith
  · have h1 : 1 ≤ x := by linarith
    rw [min_eq_right h1,one_mul]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt posx.le,Real.sq_sqrt pos.le]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ (x+1)*u+c*x by positivity)]

theorem chi_square_threshold (k : ℕ) (hk : 500000 ≤ k) :
    (999/1000 : ℝ)  ≤  1-1/Real.sqrt (2*k) := by
  have h : (500000 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (1000 : ℝ) ≤ Real.sqrt (2*k) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hp : 0 < Real.sqrt (2*k) := by linarith
  have := (div_le_iff₀ hp).2 (show (1 : ℝ) ≤ 1/1000*Real.sqrt (2*k) by linarith)
  linarith

noncomputable def gradient (k : ℕ) (u v : ℝ) : Fin (k+1) → ℝ :=
  Fin.cases u (fun _ => Real.sqrt ((1/40 : ℝ)/k)*v)

def fourthTrace {n : ℕ} (g : Fin n → ℝ) : ℝ :=
  (∑ i,g i^2)^2+2*∑ i,g i^4

noncomputable def fourthExpression (k : ℕ) (u v : ℝ) : ℝ :=
  (u^2+1/40*v^2)^2+2*u^4+2*(1/40)^2/(k : ℝ)*v^4

theorem gradient_fourth (k : ℕ) (hk : 0 < k) (u v : ℝ) :
    fourthTrace (gradient k u v)=fourthExpression k u v := by
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  have sq := Real.sq_sqrt (show 0 ≤ (1/40 : ℝ)/k by positivity)
  have fourth : Real.sqrt ((1/40 : ℝ)/k)^4=((1/40 : ℝ)/k)^2 := by
    rw [show (4 : ℕ)=2*2 by decide,pow_mul,sq]
  simp only [fourthTrace,gradient,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,sq,fourth,fourthExpression]
  field_simp [h.ne']
  ring

theorem strict_separation (k : ℕ) (u v : ℝ)
    (hu : 7767/10000 ≤ u) (hv : (999/1000)*(2083/1000) ≤ v) :
    Real.pi^2/8 < fourthExpression k u v := by
  have piUpper : Real.pi < (355/113 : ℝ) :=
    Real.pi_lt_d20.trans (by norm_num)
  have hg : (355/113 : ℚ)^2/8 < KovalevRationalCertificate.vLower :=
    sub_pos.mp KovalevRationalCertificate.gap_positive
  have gap : (355/113 : ℝ)^2/8 < (KovalevRationalCertificate.vLower : ℝ) := by
    calc
      (355/113 : ℝ)^2/8 = (((355/113 : ℚ)^2/8 : ℚ) : ℝ) := by norm_num
      _ < _ := Rat.cast_lt.mpr hg
  have base : (KovalevRationalCertificate.vLower : ℝ) =
      ((7767/10000)^2+1/40*((999/1000)*(2083/1000))^2)^2+2*(7767/10000)^4 := by
    norm_num [KovalevRationalCertificate.vLower,KovalevRationalCertificate.a0,
      KovalevRationalCertificate.b0,KovalevRationalCertificate.factor,KovalevRationalCertificate.c]
  calc
    Real.pi^2/8 < (355/113 : ℝ)^2/8 := by gcongr
    _ < (KovalevRationalCertificate.vLower : ℝ) := gap
    _  ≤  (u^2+1/40*v^2)^2+2*u^4 := by rw [base]; gcongr
    _  ≤  fourthExpression k u v := le_add_of_nonneg_right (by positivity)

theorem gradient_separation (k : ℕ) (hk : 500000 ≤ k) (a b u v : ℝ)
    (ha : 7767/10000 ≤ a) (hb : 2083/1000 ≤ b) (hu : a ≤ u)
    (hv : (1-1/Real.sqrt (2*k))*b ≤ v) :
    Real.pi^2/8 < fourthTrace (gradient k u v) := by
  rw [gradient_fourth k (by omega)]
  apply strict_separation _ _ _ (ha.trans hu)
  exact (mul_le_mul (chi_square_threshold k hk) hb (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 999/1000).trans (chi_square_threshold k hk))).trans hv

theorem normalized_fourth_moment {n : ℕ} (hn : 0 < n) {m c h : ℝ} (hm : 0 < m)
    (g : Fin n → ℝ) (hc : c^4=8*((n : ℝ)+2)*m^4/(Real.pi^2*n^3))
    (hh : h^4=fourthTrace g/(n*((n : ℝ)+2))) :
    (c*((n : ℝ)/m*h))^4=8*fourthTrace g/Real.pi^2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_pow,mul_pow,div_pow,hc,hh]
  field_simp [hm.ne',hnR.ne',Real.pi_ne_zero,(show (0 : ℝ) < n+2 by positivity).ne']

theorem lower_inequality_fails {scaled dual V : ℝ} (hpos : 0 ≤ scaled)
    (hdual : dual=1) (hmoment : scaled^4=8*V/Real.pi^2) (hV : Real.pi^2/8 < V) :
    dual < scaled := by
  rw [hdual]
  have large : 1 < scaled^4 := by
    rw [hmoment]
    apply (lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    linarith
  by_contra! h
  have upper : scaled^4  ≤  (1:ℝ)^4 := pow_le_pow_left₀ hpos h _
  norm_num at upper
  exact large.not_ge upper

end KovalevHardySeparation


/-!
# Kovalev's conjecture on the dual of the first Hardy norm

For a real matrix `A` of order `n` and a uniformly distributed unit vector `U` in `ℝⁿ`, put
`‖A‖_{H^p} = (𝔼 |A U| ^ p) ^ (1 / p)`, and let `‖A‖_{H^1_*}` be the supremum of `tr(Aᵀ B) / n`
over the real matrices `B` with `‖B‖_{H^1}  ≤  1`.  Conjecture 6.1 of L. V. Kovalev, *Hardy-type
norms of matrices* (arXiv:2607.17373v1), says that `c_n ‖A‖_{H^4}  ≤  ‖A‖_{H^1_*}  ≤  ‖A‖_{H^4}` for
every real `A` of order `n > 2`, where `c_n` is `sourceConstant n`.  We prove that the lower
inequality fails for a positive diagonal matrix in every order `n  ≥  1001`.

* `uniform_diagonal_violation`: the failure in every order `n  ≥  500001`, the range of the written
  proof, for the norms `hardy` and `dualHone`, in which `U` is the direction of a standard Gaussian
  vector.
* `uniform_diagonal_violation_sphere`: the same for `sphereHardy` and `sphereDual`, in which `U`
  has the uniform probability measure on the unit sphere of `EuclideanSpace ℝ (Fin n)`.  The two
  definitions agree by `sphereHardy_eq` and `sphereDual_eq`.
* `diagonal_violation`, `diagonal_violation_sphere`: both statements for `n  ≥  1001`.
* `isLUB_dualHone`, `isLUB_sphereDual`: the sets whose supremum defines the dual norms are bounded
  above.
* `conjecture_false`: the negation of the conjecture.

## Outline

Let `Z` be a standard Gaussian vector in `ℝⁿ`, where `n = k + 1`.

1. The length and the direction of `Z` are independent (`integral_radius_mul_unit`), and the
   direction is uniform on the sphere (`integral_unit`).
2. Let `W` be a function of `Z` with `|W|  ≤  1` whose `i`-th component is odd in `Zᵢ` for every `i`.
   Then `∑ᵢ 𝔼[Wᵢ Zᵢ] Cᵢᵢ = 𝔼[W · C Z]  ≤  𝔼 |C Z|` for every matrix `C` (`sum_diag_le`).  So the
   diagonal matrix with entries `n 𝔼[Wᵢ Zᵢ] / 𝔼 |Z|` has dual norm at most one.
3. We take `W = (Z₀, δ Y / |Y|) / √(Z₀² + δ²)` with `δ = 4 / 27`, where `Y` consists of the last
   `k` coordinates of `Z` (`dualField`).  Then `𝔼[W₀ Z₀] = √(2 / π) intA δ`, and the other
   `𝔼[Wᵢ Zᵢ]` add up to `√(2 / π) δ intB δ 𝔼 |Y|`, where `𝔼 |Y|  ≥  √k (1 - 1 / k)`.
4. The fundamental theorem of calculus gives a lower bound for `intA δ` in terms of `intB δ`
   (`one_le_intA_intB`), and one for `intB δ` in terms of a logarithm and Euler's constant
   (`le_intB`).
5. Hence `𝔼 |D Z| ^ 4 > π² / 8` for the diagonal matrix `D` with entries `𝔼[Wᵢ Zᵢ]`
   (`lt_fourthTrace`).  By the normalization in `Conjectures.KovalevHardySeparation`, this is the
   strict inequality.

In the written proof `W` is `B Z / |B Z|` for a diagonal matrix `B`, and the one-dimensional
integrals are bounded through modified Bessel functions.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace KovalevHardyDuality

open Prove2MeKovalevHardyDuality

/-! ## The norms

The definitions down to `sourceConstant` repeat those of
`integrations/prove2me/Definitions/Def_Prove2MeKovalevHardyDuality.lean`. -/

/-! ## The density of the Gaussian vector -/

instance (n : ℕ) : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance

/-- The product Gaussian measure has the product density. -/
lemma gauss_eq_withDensity (n : ℕ) : gauss n =
    volume.withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  have hint : Integrable fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 1 (x i) :=
    Integrable.fintype_prod (μ := fun _ => volume) fun _ => integrable_gaussianPDFReal 0 1
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hint.restrict
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg fun i _ =>
      setIntegral_nonneg (hs i) fun x _ => gaussianPDFReal_nonneg _ _ _]
  simp [gaussianReal_apply_eq_integral]

lemma prod_gaussianPDFReal {n : ℕ} (x : Fin n → ℝ) : ∏ i, gaussianPDFReal 0 1 (x i) =
    (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, x i ^ 2) / 2) := by
  simp only [gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum]
  simp [Finset.sum_div, neg_div]

lemma integral_gauss {n : ℕ} (h : (Fin n → ℝ) → ℝ) : ∫ x, h x ∂gauss n =
    ∫ x, (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, x i ^ 2) / 2) * h x := by
  rw [gauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    prod_gaussianPDFReal]

/-! ## Polar coordinates -/

/-- An integral over a normed space of a function of the norm times a function of the direction
splits into a spherical and a radial integral.  Mathlib's `integral_fun_norm_addHaar` is the case
`G = 1`, and the proof is the same. -/
lemma integral_norm_mul_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (F : ℝ → ℝ) (G : E → ℝ) :
    ∫ x, F ‖x‖ * G (‖x‖⁻¹ • x) ∂μ = (∫ u : Metric.sphere (0 : E) 1, G u ∂μ.toSphere) *
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * F r := by
  calc
    ∫ x, F ‖x‖ * G (‖x‖⁻¹ • x) ∂μ
      = ∫ x : ({(0)}ᶜ : Set E), F ‖x.1‖ * G (‖x.1‖⁻¹ • x.1) ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          fun x => F ‖x‖ * G (‖x‖⁻¹ • x), restrict_compl_singleton]
    _ = ∫ p, G p.1 * F p.2 ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)) := by
        simpa [mul_comm] using μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _)
          fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) => G p.1 * F p.2
    _ = (∫ u : Metric.sphere (0 : E) 1, G u ∂μ.toSphere) *
          ∫ r : Ioi (0 : ℝ), F r ∂.volumeIoiPow (Module.finrank ℝ E - 1) :=
        integral_prod_mul (fun u : Metric.sphere (0 : E) 1 => G u) fun r : Ioi (0 : ℝ) => F r
    _ = _ := by
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul
            (measurable_subtype_coe.pow_const _).real_toNNReal,
          integral_subtype_comap measurableSet_Ioi fun a =>
            Real.toNNReal (a ^ (Module.finrank ℝ E - 1)) • F a]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        simp only [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]

lemma norm_toLp {n : ℕ} (x : Fin n → ℝ) : ‖WithLp.toLp 2 x‖ = euclidean x := by
  simp [EuclideanSpace.norm_eq, euclidean]

lemma euclidean_nonneg {n : ℕ} (x : Fin n → ℝ) : 0  ≤  euclidean x := Real.sqrt_nonneg _

lemma euclidean_sq {n : ℕ} (x : Fin n → ℝ) : euclidean x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] lemma unit_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    unit x i = x i / euclidean x := rfl

lemma unit_eq {n : ℕ} (x : Fin n → ℝ) :
    unit x = (‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)).ofLp := by
  ext i
  simp [unit_apply, norm_toLp, div_eq_inv_mul, mul_comm]

/-- The integral of `F` against the radial part of the standard Gaussian density in `ℝⁿ`. -/
noncomputable def radial (n : ℕ) (F : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-r ^ 2 / 2) * F r)

/-- `integral_norm_mul_direction` for the standard Gaussian measure. -/
lemma integral_radius_direction {n : ℕ} (hn : 0 < n) (F : ℝ → ℝ) (G : (Fin n → ℝ) → ℝ) :
    ∫ x, F (euclidean x) * G (unit x) ∂gauss n =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G u.1.ofLp
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) * radial n F := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key := integral_norm_mul_direction (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun r => (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-r ^ 2 / 2) * F r) (fun x => G x.ofLp)
  rw [finrank_euclideanSpace_fin] at key
  rw [radial, ← key, integral_gauss,
    ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← unit_eq, norm_toLp, euclidean_sq]
  ring

/-- The uniform probability measure on the unit sphere of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def uniformSphere (n : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- The total mass of the Gaussian measure, computed in polar coordinates. -/
lemma sphere_mul_radial {n : ℕ} (hn : 0 < n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
      radial n (fun _ => 1) = 1 := by
  simpa using (integral_radius_direction hn (fun _ => 1) (fun _ => 1)).symm

/-- The direction of a standard Gaussian vector is uniformly distributed on the sphere. -/
lemma integral_unit {n : ℕ} (hn : 0 < n) (G : (Fin n → ℝ) → ℝ) :
    ∫ x, G (unit x) ∂gauss n = ∫ u, G u.1.ofLp ∂uniformSphere n := by
  have h := integral_radius_direction hn (fun _ => 1) G
  simp only [one_mul] at h
  rw [h, uniformSphere, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, mul_comm,
    ← measureReal_def, eq_inv_of_mul_eq_one_right (sphere_mul_radial hn)]

lemma integral_radius {n : ℕ} (hn : 0 < n) (F : ℝ → ℝ) : ∫ x, F (euclidean x) ∂gauss n =
    radial n F / radial n (fun _ => 1) := by
  have h := integral_radius_direction hn F (fun _ => 1)
  simp only [mul_one, integral_const, smul_eq_mul] at h
  rw [h, eq_inv_of_mul_eq_one_left (sphere_mul_radial hn)]
  field_simp

/-- The length and the direction of a standard Gaussian vector are independent. -/
lemma integral_radius_mul_unit {n : ℕ} (hn : 0 < n) (F : ℝ → ℝ) (G : (Fin n → ℝ) → ℝ) :
    ∫ x, F (euclidean x) * G (unit x) ∂gauss n =
      (∫ x, F (euclidean x) ∂gauss n) * ∫ x, G (unit x) ∂gauss n := by
  have hG := integral_radius_direction hn (fun _ => 1) G
  have h1 := sphere_mul_radial hn
  simp only [one_mul] at hG
  rw [integral_radius_direction hn F G, integral_radius hn, hG]
  field_simp [right_ne_zero_of_mul_eq_one h1]

lemma integral_pow_mul_exp (s : ℕ) : ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-r ^ 2 / 2) =
    (1 / 2 : ℝ) ^ (-((s : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((s : ℝ) + 1) / 2) := by
  rw [← integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s) (b := 1 / 2) (by norm_num)
    (by linarith [s.cast_nonneg (α := ℝ)]) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [Real.rpow_natCast, Real.rpow_two]
  congr 2
  ring

/-- The mean length of a standard Gaussian vector. -/
lemma integral_euclidean {n : ℕ} (hn : 0 < n) : ∫ x, euclidean x ∂gauss n =
    √2 * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) := by
  have hK : (√(2 * Real.pi))⁻¹ ^ n ≠ 0 := by positivity
  have h1 : radial n (fun _ => 1) = (√(2 * Real.pi))⁻¹ ^ n *
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2) := by
    rw [radial, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  have h2 : radial n (fun r => r) = (√(2 * Real.pi))⁻¹ ^ n *
      ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-r ^ 2 / 2) := by
    rw [radial, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have : r ^ n = r ^ (n - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [this]
    ring
  have hcast : (((n - 1 : ℕ) : ℝ) + 1) = n := by
    rw [Nat.cast_pred hn]; ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_radius hn (fun r => r), h1, h2, mul_div_mul_left _ _ hK, integral_pow_mul_exp,
    integral_pow_mul_exp, hcast]
  have hG : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (1 / 2 : ℝ) ^ (-((n : ℝ) + 1) / 2) = √2 * (1 / 2 : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [show -((n : ℝ) + 1) / 2 = -(1 / 2) + -(n : ℝ) / 2 by ring,
      Real.rpow_add (by norm_num), Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num), inv_inv]
  rw [hpow]
  field_simp

/-! ## Moments of quadratic forms -/

/-- A mean of a function of `|G|` for a standard normal `G`, as an integral on the half-line. -/
lemma integral_abs_gaussian (f : ℝ → ℝ) : ∫ x, f |x| ∂gaussianReal 0 1 =
    √(2 / Real.pi) * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * f r := by
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • f |x| =
      (√(2 * Real.pi))⁻¹ * (Real.exp (-|x| ^ 2 / 2) * f |x|) := fun x => by
    simp [gaussianPDFReal, mul_assoc]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [h]
  rw [integral_const_mul, integral_comp_abs (f := fun r => Real.exp (-r ^ 2 / 2) * f r),
    ← mul_assoc]
  congr 1
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  field_simp
  norm_num

lemma integral_pow_add_two (s : ℕ) : ∫ r in Ioi (0 : ℝ), r ^ (s + 2) * Real.exp (-r ^ 2 / 2) =
    (s + 1) * ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-r ^ 2 / 2) := by
  have hs : (0 : ℝ) < ((s : ℝ) + 1) / 2 := by positivity
  rw [integral_pow_mul_exp, integral_pow_mul_exp]
  push_cast
  rw [show ((s : ℝ) + 2 + 1) / 2 = ((s : ℝ) + 1) / 2 + 1 by ring, Real.Gamma_add_one hs.ne',
    show -((s : ℝ) + 2 + 1) / 2 = -((s : ℝ) + 1) / 2 + -1 by ring, Real.rpow_add (by norm_num)]
  norm_num
  ring

lemma integral_even_pow_add_two (s : ℕ) (hs : Even s) : ∫ x, x ^ (s + 2) ∂gaussianReal 0 1 =
    (s + 1) * ∫ x, x ^ s ∂gaussianReal 0 1 := by
  have h (t : ℕ) (ht : Even t) : ∫ x, x ^ t ∂gaussianReal 0 1 =
      √(2 / Real.pi) * ∫ r in Ioi (0 : ℝ), r ^ t * Real.exp (-r ^ 2 / 2) := by
    simp_rw [mul_comm (_ ^ t)]
    rw [← integral_abs_gaussian (fun x => x ^ t)]
    simp_rw [ht.pow_abs]
  rw [h _ (hs.add even_two), h _ hs, integral_pow_add_two]
  ring

lemma integral_sq_gaussian : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using integral_even_pow_add_two 0 (by decide)

lemma integral_fourth_gaussian : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have := integral_even_pow_add_two 2 (by decide)
  rw [integral_sq_gaussian] at this
  norm_num at this ⊢
  exact this

lemma memLp_sq_gaussian : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine Integrable.of_integral_ne_zero ?_
  simp_rw [← pow_mul]
  norm_num [integral_fourth_gaussian]

lemma variance_sq_gaussian : Var[fun x => x ^ 2; gaussianReal 0 1] = 2 := by
  rw [variance_eq_sub memLp_sq_gaussian, integral_sq_gaussian]
  simp only [Pi.pow_apply, ← pow_mul]
  norm_num [integral_fourth_gaussian]

lemma memLp_quadratic {n : ℕ} (w : Fin n → ℝ) :
    MemLp (fun x : Fin n → ℝ => ∑ i, w i * x i ^ 2) 2 (gauss n) := by
  refine memLp_finsetSum _ fun i _ => ?_
  exact (memLp_sq_gaussian.const_mul (w i)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)

lemma integral_quadratic {n : ℕ} (w : Fin n → ℝ) :
    ∫ x, ∑ i, w i * x i ^ 2 ∂gauss n = ∑ i, w i := by
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    memLp_sq_gaussian.integrable one_le_two
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h := integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
      hi.aestronglyMeasurable
    rw [integral_const_mul, gauss, h, integral_sq_gaussian, mul_one]
  · exact fun i _ => (integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) hi).const_mul _

/-- The second moment of `∑ᵢ wᵢ Zᵢ²`. -/
lemma integral_quadratic_sq {n : ℕ} (w : Fin n → ℝ) :
    ∫ x, (∑ i, w i * x i ^ 2) ^ 2 ∂gauss n = (∑ i, w i) ^ 2 + 2 * ∑ i, w i ^ 2 := by
  have h := variance_eq_sub (memLp_quadratic w)
  have h2 : Var[fun x : Fin n → ℝ => ∑ i, w i * x i ^ 2; gauss n] = 2 * ∑ i, w i ^ 2 := by
    have := variance_sum_pi (μ := fun _ : Fin n => gaussianReal 0 1)
      (X := fun i x => w i * x ^ 2) fun i => memLp_sq_gaussian.const_mul (w i)
    simp only [variance_const_mul, variance_sq_gaussian] at this
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => mul_comm (w i ^ 2) 2, ← this, gauss]
    congr 1
    ext x
    simp
  rw [h2, integral_quadratic] at h
  simp only [Pi.pow_apply] at h
  linarith

/-! ## Integrability and the mean length -/

lemma memLp_coord {n : ℕ} (i : Fin n) : MemLp (fun x : Fin n → ℝ => x i) 2 (gauss n) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)

lemma integrable_coord {n : ℕ} (i : Fin n) : Integrable (fun x : Fin n → ℝ => x i) (gauss n) :=
  (memLp_coord i).integrable one_le_two

@[fun_prop] lemma measurable_euclidean {n : ℕ} : Measurable (euclidean (n := n)) := by
  unfold euclidean; fun_prop

lemma measurable_mulVec {n : ℕ} (C : Mat n) : Measurable fun x : Fin n → ℝ => C.mulVec x := by
  rw [measurable_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

lemma integrable_euclidean_mulVec {n : ℕ} (C : Mat n) :
    Integrable (fun x => euclidean (C.mulVec x)) (gauss n) := by
  have hm : Measurable fun x => euclidean (C.mulVec x) :=
    measurable_euclidean.comp (measurable_mulVec C)
  refine MemLp.integrable one_le_two
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_)
  simp_rw [euclidean_sq]
  refine integrable_finsetSum _ fun i _ => MemLp.integrable_sq ?_
  change MemLp (fun x : Fin n → ℝ => ∑ j, C i j * x j) 2 (gauss n)
  exact memLp_finsetSum _ fun j _ => (memLp_coord j).const_mul (C i j)

lemma integrable_euclidean (n : ℕ) : Integrable (euclidean (n := n)) (gauss n) := by
  simpa using integrable_euclidean_mulVec (1 : Mat n)

/-- The mean length of a standard Gaussian vector in dimension `k` is at least
`√k (1 - 1 / k)`. -/
lemma le_integral_euclidean {k : ℕ} (hk : 0 < k) :
    √k * (1 - 1 / k)  ≤  ∫ x, euclidean x ∂gauss k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkR
  have hs2 : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hkR.le
  set w : Fin k → ℝ := fun _ => 1 / k
  have hw1 : ∑ i, w i = 1 := by simp [w, hkR.ne']
  have hw2 : ∑ i, w i ^ 2 = 1 / k := by simp [w]; field_simp
  have hi := memLp_quadratic w
  have hq : ∀ x : Fin k → ℝ, ∑ i, w i * x i ^ 2 = (euclidean x / √k) ^ 2 := fun x => by
    rw [div_pow, euclidean_sq, hs2, ← Finset.mul_sum]
    ring
  have hpt : ∀ x : Fin k → ℝ, √k * ((3 * ∑ i, w i * x i ^ 2 - (∑ i, w i * x i ^ 2) ^ 2) / 2)  ≤ 
      euclidean x := fun x => by
    have ht : 0  ≤  euclidean x / √k := div_nonneg (euclidean_nonneg x) hs.le
    have h : (3 * (euclidean x / √k) ^ 2 - ((euclidean x / √k) ^ 2) ^ 2) / 2  ≤ 
        euclidean x / √k := by
      nlinarith [mul_nonneg ht (mul_nonneg (sq_nonneg (euclidean x / √k - 1))
        (by linarith : 0  ≤  euclidean x / √k + 2))]
    rw [hq]
    calc _  ≤  √k * (euclidean x / √k) := mul_le_mul_of_nonneg_left h hs.le
      _ = euclidean x := by field_simp
  refine le_trans (le_of_eq ?_) (integral_mono ?_ (integrable_euclidean k) hpt)
  · rw [integral_const_mul, integral_div, integral_sub ((hi.integrable one_le_two).const_mul 3)
      hi.integrable_sq, integral_const_mul, integral_quadratic, integral_quadratic_sq, hw1, hw2]
    ring
  · exact ((((hi.integrable one_le_two).const_mul 3).sub hi.integrable_sq).div_const 2).const_mul _

/-! ## The bound for the dual norm -/

/-- The Gaussian measure is invariant under a change of sign of one coordinate. -/
lemma measurePreserving_reflect {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun x : Fin n → ℝ => Function.update x i (-x i)) (gauss n) (gauss n) := by
  have h := measurePreserving_pi (fun _ : Fin n => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
    (f := fun j => if j = i then fun x => -x else id) fun j => by
      split_ifs
      · exact ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
      · exact MeasurePreserving.id _
  have hf : (fun x : Fin n → ℝ => Function.update x i (-x i)) =
      fun x j => (if j = i then fun x : ℝ => -x else id) (x j) := by
    ext x j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hf]
  exact h

lemma integral_comp_reflect {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (gauss n)) :
    ∫ x, f (Function.update x i (-x i)) ∂gauss n = ∫ x, f x ∂gauss n := by
  have h := measurePreserving_reflect i
  rw [← integral_map h.aemeasurable (by rwa [h.map_eq]), h.map_eq]

/-- Let `W` be a function of the Gaussian vector `Z` with `|W|  ≤  1` whose `i`-th component is odd
in the `i`-th coordinate, for every `i`.  Then `∑ᵢ 𝔼[Wᵢ Zᵢ] Cᵢᵢ  ≤  𝔼 |C Z|` for every matrix `C`. -/
lemma sum_diag_le {n : ℕ} (W : (Fin n → ℝ) → Fin n → ℝ) (hW : Measurable W)
    (hW1 : ∀ x, ∑ i, W x i ^ 2  ≤  1) (hodd : ∀ i x, W (Function.update x i (-x i)) i = -W x i)
    (C : Mat n) :
    ∑ i, (∫ x, W x i * x i ∂gauss n) * C i i  ≤  ∫ x, euclidean (C.mulVec x) ∂gauss n := by
  have hWi : ∀ i x, ‖W x i‖  ≤  1 := fun i x => by
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (W x j)) (Finset.mem_univ i)).trans (hW1 x)
  have hWm : ∀ i, Measurable fun x => W x i := fun i => (measurable_pi_apply i).comp hW
  have hint : ∀ i j, Integrable (fun x => W x i * x j) (gauss n) := fun i j =>
    (integrable_coord j).bdd_mul (hWm i).aestronglyMeasurable (ae_of_all _ (hWi i))
  have hoff : ∀ i j, j ≠ i → ∫ x, W x i * x j ∂gauss n = 0 := fun i j hij => by
    have h := integral_comp_reflect i (hint i j).aestronglyMeasurable
    simp only [hodd, Function.update_of_ne hij, neg_mul, integral_neg] at h
    linarith
  calc
    ∑ i, (∫ x, W x i * x i ∂gauss n) * C i i
      = ∑ i, ∑ j, (∫ x, W x i * x j ∂gauss n) * C i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [hoff i j hj, zero_mul]) (by simp)]
    _ = ∫ x, ∑ i, ∑ j, W x i * x j * C i j ∂gauss n := by
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => (hint i j).mul_const (C i j)).symm
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
          (integral_finsetSum _ fun j _ => (hint i j).mul_const (C i j)).symm
        exact (integral_mul_const _ _).symm
    _  ≤  ∫ x, euclidean (C.mulVec x) ∂gauss n := by
        refine integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (hint i j).mul_const (C i j)) (integrable_euclidean_mulVec C) fun x => ?_
        calc
          ∑ i, ∑ j, W x i * x j * C i j = ∑ i, W x i * C.mulVec x i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          _  ≤  √(∑ i, W x i ^ 2) * √(∑ i, C.mulVec x i ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
          _  ≤  1 * √(∑ i, C.mulVec x i ^ 2) := by
            gcongr
            exact Real.sqrt_le_one.2 (hW1 x)
          _ = euclidean (C.mulVec x) := one_mul _

/-! ## Two integrals on the half-line -/

lemma integrableOn_pow_mul_exp (s : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ s * Real.exp (-r ^ 2 / 2)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow_mul_exp]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((s : ℝ) + 1) / 2 by positivity)
  positivity

/-- `∫₀^∞ e^{-r²/2} r² / √(r² + δ²) dr` -/
noncomputable def intA (δ : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * (r ^ 2 / √(r ^ 2 + δ ^ 2))

/-- `∫₀^∞ e^{-r²/2} / √(r² + δ²) dr` -/
noncomputable def intB (δ : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * (1 / √(r ^ 2 + δ ^ 2))

section OneDim

variable {δ : ℝ}

lemma root_pos (hδ : 0 < δ) (r : ℝ) : 0 < √(r ^ 2 + δ ^ 2) := by positivity

lemma root_sq (δ r : ℝ) : √(r ^ 2 + δ ^ 2) ^ 2 = r ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)

lemma le_root (δ r : ℝ) : r  ≤  √(r ^ 2 + δ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])

lemma width_le_root (δ r : ℝ) : δ  ≤  √(r ^ 2 + δ ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])

lemma hasDerivAt_root (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => √(r ^ 2 + δ ^ 2)) (r / √(r ^ 2 + δ ^ 2)) r := by
  have h := ((hasDerivAt_pow 2 r).add_const (δ ^ 2)).sqrt (by positivity)
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

lemma hasDerivAt_exp_half (r : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (-r ^ 2 / 2)) (Real.exp (-r ^ 2 / 2) * -r) r := by
  have h := (hasDerivAt_pow 2 r).neg.div_const 2
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
  have hc : (-(2 * r) / 2 : ℝ) = -r := by ring
  simp only [hc] at h
  simpa using h.exp

lemma integrableOn_B (hδ : 0 < δ) : IntegrableOn
    (fun r : ℝ => Real.exp (-r ^ 2 / 2) * (1 / √(r ^ 2 + δ ^ 2))) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_pow_mul_exp 0).const_mul (1 / δ))
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun r => ?_)
  have h : 1 / √(r ^ 2 + δ ^ 2)  ≤  1 / δ := one_div_le_one_div_of_le hδ (width_le_root δ r)
  rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul, mul_comm]
  gcongr

lemma integrableOn_A (δ : ℝ) : IntegrableOn
    (fun r : ℝ => Real.exp (-r ^ 2 / 2) * (r ^ 2 / √(r ^ 2 + δ ^ 2))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_pow_mul_exp 1)
    (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r (hr : 0 < r) => ?_))
  have h : r ^ 2 / √(r ^ 2 + δ ^ 2)  ≤  r := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
    nlinarith [mul_le_mul_of_nonneg_left (le_root δ r) hr.le]
  rw [Real.norm_of_nonneg (by positivity), pow_one, mul_comm r]
  gcongr

/-- The fundamental theorem of calculus on `(0, ∞)` as an inequality. -/
lemma sub_le_integral_Ioi {F F' G φ : ℝ → ℝ} {l : ℝ} (hcont : Continuous F)
    (hderiv : ∀ x, 0 < x → HasDerivAt F (F' x) x) (hφ : IntegrableOn φ (Ioi 0))
    (hle : ∀ x, 0 < x → F' x  ≤  φ x) (hG : ∀ x, 0  ≤  x → G x  ≤  F x) (hlim : Tendsto G atTop (𝓝 l)) :
    l - F 0  ≤  ∫ x in Ioi 0, φ x := by
  refine le_of_tendsto_of_tendsto (hlim.sub_const _)
    (intervalIntegral_tendsto_integral_Ioi 0 hφ tendsto_id) ?_
  filter_upwards [eventually_ge_atTop 0] with M hM
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hM hcont.continuousOn
    (fun x hx => (hderiv x hx.1).hasDerivWithinAt)
    ((integrableOn_Icc_iff_integrableOn_Ioc).2 (hφ.mono_set Ioc_subset_Ioi_self))
    fun x hx => hle x hx.1
  exact (sub_le_sub_right (hG M hM) _).trans h

/-- A linear lower bound for `intA` in terms of `intB`.  With `R = √(r² + δ²)`, the derivative of
`(r (R - r) / 2 - 1) e^{-r²/2}` is at most the combination of the two integrands. -/
lemma one_le_intA_intB (hδ : 0 < δ) :
    1  ≤  (1 - δ ^ 2 / 4) * intA δ + δ ^ 2 / 2 * intB δ := by
  have hlim : Tendsto (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    simpa [neg_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).neg
  have hA := (integrableOn_A δ).const_mul (1 - δ ^ 2 / 4)
  have hB := (integrableOn_B hδ).const_mul (δ ^ 2 / 2)
  have key := sub_le_integral_Ioi
    (F := fun r => (r * (√(r ^ 2 + δ ^ 2) - r) / 2 - 1) * Real.exp (-r ^ 2 / 2))
    (by fun_prop)
    (fun r _ => ((((hasDerivAt_id r).mul ((hasDerivAt_root hδ r).sub (hasDerivAt_id r))).div_const
      2).sub_const 1).mul (hasDerivAt_exp_half r))
    (hA.add hB) ?_ ?_ hlim
  · rw [integral_add' hA hB, integral_const_mul, integral_const_mul] at key
    simpa [intA, intB] using key
  · intro r hr
    simp only [id, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    have hR := root_pos hδ r
    have hsq := root_sq δ r
    set R := √(r ^ 2 + δ ^ 2)
    have hδ2 : δ ^ 2 = R ^ 2 - r ^ 2 := by linarith
    rw [hδ2, ← sub_nonneg]
    have : (1 - (R ^ 2 - r ^ 2) / 4) * (Real.exp (-r ^ 2 / 2) * (r ^ 2 / R)) +
        (R ^ 2 - r ^ 2) / 2 * (Real.exp (-r ^ 2 / 2) * (1 / R)) -
        ((1 * (R - r) + r * (r / R - 1)) / 2 * Real.exp (-r ^ 2 / 2) +
          (r * (R - r) / 2 - 1) * (Real.exp (-r ^ 2 / 2) * -r)) =
        Real.exp (-r ^ 2 / 2) * (r ^ 2 * (R - r) ^ 2 / (4 * R)) := by
      field_simp
      ring
    rw [this]
    positivity
  · intro r hr
    have : 0  ≤  r * (√(r ^ 2 + δ ^ 2) - r) / 2 :=
      div_nonneg (mul_nonneg hr (sub_nonneg.2 (le_root δ r))) two_pos.le
    nlinarith [Real.exp_pos (-r ^ 2 / 2)]

lemma integrableOn_log_mul_exp :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 0) := by
  have hpow : ∀ (s : ℝ), -1 < s →
      IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(1/2:ℝ)*t)) (Ioi 0) := by
    intro s hs
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s)
      (b := (1/2 : ℝ)) hs (by norm_num) (by norm_num)
    simpa using h
  have h1 := (hpow (-1/2) (by norm_num)).const_mul (2:ℝ)
  have h2 := (hpow (1/2) (by norm_num)).const_mul (2:ℝ)
  refine Integrable.mono' (h1.add h2) (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hlog : |Real.log t| ≤ 2 * (t ^ (-1/2 : ℝ) + t ^ (1/2 : ℝ)) := by
    rw [abs_le]
    constructor
    · by_cases h1 : 1 ≤ t
      · have hl : 0 ≤ Real.log t := Real.log_nonneg h1
        have hp : 0 ≤ t ^ (-1/2 : ℝ) := Real.rpow_nonneg ht.le _
        have hp2 : 0 ≤ t ^ (1/2 : ℝ) := Real.rpow_nonneg ht.le _
        linarith
      · have hle : t ≤ 1 := le_of_not_ge h1
        have hinv : (0:ℝ) < t⁻¹ := inv_pos.mpr ht
        have hge : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr hle
        have h := Real.log_le_rpow_div hinv.le (show (0:ℝ) < 1/2 by norm_num)
        have hloginv : Real.log t⁻¹ = -Real.log t := Real.log_inv t
        have hrw : (t⁻¹) ^ (1/2 : ℝ) = t ^ (-1/2 : ℝ) := by
          rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
          norm_num
        rw [hloginv, hrw] at h
        have h' : t ^ (-1/2 : ℝ) / (1/2:ℝ) = 2 * t ^ (-1/2 : ℝ) := by ring
        rw [h'] at h
        have hp : 0 ≤ t ^ (1/2 : ℝ) := Real.rpow_nonneg ht.le _
        linarith
    · by_cases h1 : 1 ≤ t
      · have h := Real.log_le_rpow_div ht.le (show (0:ℝ) < 1/2 by norm_num)
        have h' : t ^ (1/2 : ℝ) / (1/2:ℝ) = 2 * t ^ (1/2 : ℝ) := by ring
        rw [h'] at h
        have hp : 0 ≤ t ^ (-1/2 : ℝ) := Real.rpow_nonneg ht.le _
        have hp2 : 0 ≤ t ^ (1/2 : ℝ) := Real.rpow_nonneg ht.le _
        linarith
      · have hle : t ≤ 1 := le_of_not_ge h1
        have hl : Real.log t ≤ 0 := Real.log_nonpos ht.le hle
        have hp : 0 ≤ t ^ (-1/2 : ℝ) := Real.rpow_nonneg ht.le _
        have hp2 : 0 ≤ t ^ (1/2 : ℝ) := Real.rpow_nonneg ht.le _
        linarith
  have hexp : Real.exp (-t) ≤ Real.exp (-(1/2:ℝ) * t) := Real.exp_le_exp.mpr (by linarith)
  calc |Real.log t| * Real.exp (-t)
      ≤ |Real.log t| * Real.exp (-(1/2:ℝ) * t) := by gcongr
    _ ≤ (2 * (t ^ (-1/2 : ℝ) + t ^ (1/2 : ℝ))) * Real.exp (-(1/2:ℝ) * t) := by
        gcongr
    _ = 2 * (t ^ (-1/2 : ℝ) * Real.exp (-(1/2:ℝ) * t)) +
          2 * (t ^ (1/2 : ℝ) * Real.exp (-(1/2:ℝ) * t)) := by ring

lemma exp_mul_log_eqOn {x : ℝ} (hx : 0 < x) :
    EqOn (fun t : ℝ => Real.log t * Real.exp (-t) - Real.log x * Real.exp (-t))
      (fun t => Real.exp (-t) * Real.log (t / x)) (Ioi 0) := fun t (ht : 0 < t) => by
  simp only [Real.log_div ht.ne' hx.ne']
  ring

lemma integrableOn_exp_mul_log {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * Real.log (t / x)) (Ioi 0) :=
  (integrableOn_log_mul_exp.sub ((integrableOn_exp_neg_Ioi 0).const_mul _)).congr_fun
    (exp_mul_log_eqOn hx) measurableSet_Ioi

lemma integral_log_mul_exp_neg :
    (∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t)) =
      -Real.eulerMascheroniConstant := by
  have hc := (Complex.hasDerivAt_GammaIntegral (s := (1:ℂ)) (by norm_num)).real_of_complex
  have hI : (∫ t in Ioi (0:ℝ), ((t:ℂ) ^ ((1:ℂ) - 1) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)))).re
      = ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) := by
    have hcast : (fun t : ℝ => ((t:ℂ) ^ ((1:ℂ) - 1) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ))))
        = fun t : ℝ => ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      funext t; norm_num [Complex.ofReal_mul]
    have h := integral_ofReal (f := fun t : ℝ => Real.log t * Real.exp (-t))
      (μ := volume.restrict (Ioi (0:ℝ))) (𝕜 := ℂ)
    rw [hcast]
    have hg := congrArg Complex.re h
    simpa using hg
  rw [hI] at hc
  have heq : (fun x : ℝ => (Complex.GammaIntegral (↑x)).re) =ᶠ[𝓝 (1:ℝ)] Real.Gamma := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hx
    show (Complex.GammaIntegral (x:ℂ)).re = Real.Gamma x
    rw [← Complex.Gamma_eq_integral (by exact_mod_cast hx), Complex.Gamma_ofReal]
    rfl
  have hreal : HasDerivAt Real.Gamma
      (∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t)) 1 :=
    hc.congr_of_eventuallyEq heq.symm
  have huniq := hreal.unique Real.hasDerivAt_Gamma_one
  linarith

/-- A lower bound by Euler's constant: the integrand is nonpositive on `(0, x]`, and its integral
over `(0, ∞)` is the left side. -/
lemma neg_log_sub_le {x : ℝ} (hx : 0 < x) : -Real.log x - Real.eulerMascheroniConstant  ≤ 
    ∫ t in Ioi x, Real.exp (-t) * Real.log (t / x) := by
  have hint := integrableOn_exp_mul_log hx
  have h3 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.log (t / x) =
      -Real.log x - Real.eulerMascheroniConstant := by
    have hγ : Real.eulerMascheroniConstant =
        -(∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t)) := by
      linarith [integral_log_mul_exp_neg]
    rw [← setIntegral_congr_fun measurableSet_Ioi (exp_mul_log_eqOn hx),
      integral_sub integrableOn_log_mul_exp ((integrableOn_exp_neg_Ioi 0).const_mul _),
      integral_const_mul, integral_exp_neg_Ioi_zero, hγ]
    ring
  rw [← h3, ← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx.le))]
  have h4 : ∫ t in Ioc 0 x, Real.exp (-t) * Real.log (t / x)  ≤  0 :=
    setIntegral_nonpos measurableSet_Ioc fun t ht => mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le (Real.log_nonpos (div_nonneg ht.1.le hx.le) ((div_le_one hx).2 ht.2))
  linarith

/-- A logarithmic lower bound for `intB`.  With `R = √(r² + δ²)` and `x = δ² / 8`, the derivative
of `e^{-r²/2} log ((r + R) / δ) + (e^x / 2) ∫_x^{r²/2 + x} e^{-t} log (t / x) dt` is at most
`e^{-r²/2} / R`, because `(4 r² + δ²) / δ²  ≤  ((r + R) / δ)²`. -/
lemma le_intB (hδ : 0 < δ) : Real.exp (δ ^ 2 / 8) / 2 *
    (Real.log (8 / δ ^ 2) - Real.eulerMascheroniConstant)  ≤  intB δ := by
  obtain ⟨x, hxδ⟩ : ∃ x, x = δ ^ 2 / 8 := ⟨_, rfl⟩
  have hx : 0 < x := by rw [hxδ]; positivity
  set P : ℝ → ℝ := fun y => ∫ t in x..y, Real.exp (-t) * Real.log (t / x) with hP
  have hcont : ∀ y, 0 < y → ContinuousAt (fun t : ℝ => Real.exp (-t) * Real.log (t / x)) y :=
    fun y hy => (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).continuousAt.mul
      ((continuousAt_id.div_const x).log (div_pos hy hx).ne')
  have hPd : ∀ y, x  ≤  y → HasDerivAt P (Real.exp (-y) * Real.log (y / x)) y := fun y hy => by
    refine intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable
      fun t ht => (hcont t ?_).continuousWithinAt)
      (Measurable.stronglyMeasurable (by fun_prop)).stronglyMeasurableAtFilter
      (hcont y (hx.trans_le hy))
    rw [uIcc_of_le hy] at ht
    exact hx.trans_le ht.1
  have hl : ∀ r : ℝ, 0 < r + √(r ^ 2 + δ ^ 2) := fun r => by
    have : -r < √(r ^ 2 + δ ^ 2) := by
      refine lt_of_le_of_ne (by simpa using le_root δ (-r)) fun h => ?_
      have := root_sq δ r
      rw [← h] at this
      nlinarith [pow_pos hδ 2]
    linarith
  have hF : ∀ r : ℝ, HasDerivAt (fun r => Real.exp (-r ^ 2 / 2) *
      Real.log ((r + √(r ^ 2 + δ ^ 2)) / δ) + Real.exp x / 2 * P (r ^ 2 / 2 + x))
      (Real.exp (-r ^ 2 / 2) * -r * Real.log ((r + √(r ^ 2 + δ ^ 2)) / δ) +
        Real.exp (-r ^ 2 / 2) * (1 / √(r ^ 2 + δ ^ 2)) + Real.exp x / 2 *
          (Real.exp (-(r ^ 2 / 2 + x)) * Real.log ((r ^ 2 / 2 + x) / x) * r)) r := fun r => by
    have h1 := (((hasDerivAt_id r).add (hasDerivAt_root hδ r)).div_const δ).log
      (div_pos (hl r) hδ).ne'
    have h2 : HasDerivAt (fun r : ℝ => r ^ 2 / 2 + x) r r := by
      have h := ((hasDerivAt_pow 2 r).div_const 2).add_const x
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
      have hc : (2 * r) / 2 = r := by ring
      simp only [hc] at h
      simpa using h
    have h3 := (hPd (r ^ 2 / 2 + x) (by nlinarith [sq_nonneg r])).comp r h2
    convert ((hasDerivAt_exp_half r).mul h1).add (h3.const_mul (Real.exp x / 2)) using 2
    case e'_4 =>
      ext <;> rfl
    case e'_5 =>
      ext
      rfl
    case e'_8 =>
      simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, id_eq]
    case e'_9 =>
      simp only [Pi.add_apply, id_eq]
      have hS : √(r ^ 2 + δ ^ 2) ≠ 0 := (root_pos hδ r).ne'
      have hRS : r + √(r ^ 2 + δ ^ 2) ≠ 0 := (hl r).ne'
      have heq : (1 + r / √(r ^ 2 + δ ^ 2)) / δ /
          ((r + √(r ^ 2 + δ ^ 2)) / δ) = 1 / √(r ^ 2 + δ ^ 2) := by
        field_simp
        ring
      rw [heq]
  have hlim : Tendsto (fun r : ℝ => Real.exp x / 2 * P (r ^ 2 / 2 + x)) atTop
      (𝓝 (Real.exp x / 2 * ∫ t in Ioi x, Real.exp (-t) * Real.log (t / x))) :=
    (intervalIntegral_tendsto_integral_Ioi x
      ((integrableOn_exp_mul_log hx).mono_set (Ioi_subset_Ioi hx.le))
      (tendsto_atTop_add_const_right _ x
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos))).const_mul _
  have key := sub_le_integral_Ioi (continuous_iff_continuousAt.2 fun r => (hF r).continuousAt)
    (fun r _ => hF r) (integrableOn_B hδ) ?_ ?_ hlim
  · have h0 : √((0 : ℝ) ^ 2 + δ ^ 2) = δ := by simp [Real.sqrt_sq hδ.le]
    simp only [h0, zero_add, div_self hδ.ne', Real.log_one, mul_zero] at key
    have hP0 : P ((0 : ℝ) ^ 2 / 2 + x) = 0 := by simp [hP]
    rw [hP0, mul_zero, sub_zero] at key
    refine le_trans ?_ key
    rw [← hxδ, show 8 / δ ^ 2 = x⁻¹ by rw [hxδ, inv_div], Real.log_inv]
    exact mul_le_mul_of_nonneg_left (neg_log_sub_le hx) (by positivity)
  · intro r hr
    have hle : Real.log ((r ^ 2 / 2 + x) / x)  ≤  2 * Real.log ((r + √(r ^ 2 + δ ^ 2)) / δ) := by
      rw [show 2 * Real.log ((r + √(r ^ 2 + δ ^ 2)) / δ) =
        Real.log (((r + √(r ^ 2 + δ ^ 2)) / δ) ^ 2) by simp [Real.log_pow]]
      refine Real.log_le_log (by positivity) ?_
      rw [hxδ, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (le_root δ r) hr.le, root_sq δ r, pow_pos hδ 2]
    have hexp : Real.exp x * Real.exp (-(r ^ 2 / 2 + x)) = Real.exp (-r ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h := mul_le_mul_of_nonneg_left hle (mul_nonneg hr.le (Real.exp_pos (-r ^ 2 / 2)).le)
    rw [← hexp] at h ⊢
    linarith
  · intro r hr
    have : 1  ≤  (r + √(r ^ 2 + δ ^ 2)) / δ := (one_le_div hδ).2 (by linarith [width_le_root δ r])
    linarith [mul_nonneg (Real.exp_pos (-r ^ 2 / 2)).le (Real.log_nonneg this)]

end OneDim

/-! ## The numerical inequality, at width `4 / 27` -/

/-- An upper bound for Euler's constant from the harmonic number of order 128. -/
lemma euler_lt : Real.eulerMascheroniConstant < 5.43315 - 7 * Real.log 2 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 128
  have hH : (harmonic 128 : ℝ)  ≤  5.43315 := by
    have : harmonic 128  ≤  543315 / 100000 := by decide +kernel
    calc (harmonic 128 : ℝ)  ≤  ((543315 / 100000 : ℚ) : ℝ) := by exact_mod_cast this
      _ = 5.43315 := by norm_num
  rw [Real.eulerMascheroniSeq', if_neg (by norm_num),
    show ((128 : ℕ) : ℝ) = 2 ^ 7 by norm_num, Real.log_pow] at h
  push_cast at h
  linarith

lemma lt_intB : 2.6659 < intB (4 / 27) := by
  refine lt_of_lt_of_le ?_ (le_intB (by norm_num))
  have h1 : (1 + 2 / 729 : ℝ)  ≤  Real.exp ((4 / 27) ^ 2 / 8) := by
    have := Real.add_one_le_exp ((4 / 27 : ℝ) ^ 2 / 8)
    norm_num at this ⊢
    linarith
  have h2 : Real.log (8 / (4 / 27) ^ 2) = 6 * Real.log 3 - Real.log 2 := by
    rw [show (8 / (4 / 27) ^ 2 : ℝ) = 3 ^ 6 / 2 by norm_num, Real.log_div (by norm_num)
      (by norm_num), Real.log_pow]
    norm_num
  have h3 := Real.log_three_gt_d9
  have h4 := Real.log_two_gt_d9
  have h5 := euler_lt
  rw [h2]
  nlinarith

/-- The numerical comparison behind the counterexamples, for `δ² = 16 / 729`. -/
lemma fourth_gap {A B : ℝ} (hB : 2.6659 < B) (hAB : 1  ≤  (1 - 4 / 729) * A + 8 / 729 * B) :
    Real.pi ^ 4 / 32 < (A ^ 2 + 16 / 729 * (999 / 1000 * B) ^ 2) ^ 2 + 2 * A ^ 4 := by
  have hpi : Real.pi ^ 4 < 97.4092 := by
    calc Real.pi ^ 4 < 3.141593 ^ 4 := by
          gcongr
          exact Real.pi_lt_d6
      _ < 97.4092 := by norm_num
  have h1 := sq_nonneg (A - 0.9761)
  have h2 := sq_nonneg (B - 2.6659)
  have h3 := sq_nonneg (A ^ 2 + 16 / 729 * (999 / 1000 * B) ^ 2 - 1.1084)
  have h4 := sq_nonneg (A ^ 2 - 0.9761 ^ 2)
  nlinarith

/-! ## The vector field and its diagonal functional -/

/-- The first coordinate of a Gaussian vector is independent of the others. -/
lemma integral_head_tail {k : ℕ} (f : ℝ → ℝ) (h : (Fin k → ℝ) → ℝ) :
    ∫ x, f (x 0) * h (Fin.tail x) ∂gauss (k + 1) =
      (∫ t, f t ∂gaussianReal 0 1) * ∫ y, h y ∂gauss k := by
  rw [← integral_prod_mul]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0).integral_comp
    (MeasurableEquiv.measurableEmbedding _) fun p : ℝ × (Fin k → ℝ) => f p.1 * h p.2

/-- The vector `(x₀, δ y / |y|) / √(x₀² + δ²)`, where `x₀` is the first coordinate of `x` and `y`
is the vector of the other ones. -/
noncomputable def dualField (δ : ℝ) {k : ℕ} (x : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (x 0 / √(x 0 ^ 2 + δ ^ 2)) fun i => δ / √(x 0 ^ 2 + δ ^ 2) * unit (Fin.tail x) i

lemma sum_unit_sq_le {n : ℕ} (y : Fin n → ℝ) : ∑ i, unit y i ^ 2  ≤  1 := by
  simp only [unit_apply, div_pow, ← Finset.sum_div, euclidean_sq]
  exact div_self_le_one _

lemma sum_unit_mul {n : ℕ} (y : Fin n → ℝ) : ∑ i, unit y i * y i = euclidean y := by
  have h : ∑ i, unit y i * y i = euclidean y ^ 2 / euclidean y := by
    rw [euclidean_sq, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [unit_apply]; ring
  rw [h, sq, mul_self_div_self]

lemma unit_update_neg {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    unit (Function.update y i (-y i)) i = -unit y i := by
  have h : euclidean (Function.update y i (-y i)) = euclidean y := by
    unfold euclidean
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp [unit_apply, h, neg_div]

section Field

variable {δ : ℝ} {k : ℕ}

lemma sum_dualField_sq_le (hδ : 0 < δ) (x : Fin (k + 1) → ℝ) : ∑ i, dualField δ x i ^ 2  ≤  1 := by
  have h := sum_unit_sq_le (Fin.tail x)
  simp only [Fin.sum_univ_succ, dualField, Fin.cons_zero, Fin.cons_succ, mul_pow, div_pow,
    ← Finset.mul_sum, root_sq]
  have hpos : 0 < x 0 ^ 2 + δ ^ 2 := by positivity
  calc x 0 ^ 2 / (x 0 ^ 2 + δ ^ 2) + δ ^ 2 / (x 0 ^ 2 + δ ^ 2) * ∑ i, unit (Fin.tail x) i ^ 2
       ≤  x 0 ^ 2 / (x 0 ^ 2 + δ ^ 2) + δ ^ 2 / (x 0 ^ 2 + δ ^ 2) * 1 := by gcongr
    _ = 1 := by field_simp

lemma dualField_update_neg (i : Fin (k + 1)) (x : Fin (k + 1) → ℝ) :
    dualField δ (Function.update x i (-x i)) i = -dualField δ x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [dualField, neg_div]
  · simp only [dualField, Fin.cons_succ, Fin.tail_update_succ]
    rw [show -x j.succ = -Fin.tail x j from rfl, unit_update_neg,
      Function.update_of_ne (Fin.succ_ne_zero j).symm, mul_neg]

lemma measurable_unit {n : ℕ} : Measurable (unit (n := n)) := by
  rw [measurable_pi_iff]
  intro i
  simp only [unit_apply]
  fun_prop

lemma measurable_dualField : Measurable (dualField δ (k := k)) := by
  have ht : Measurable (Fin.tail : (Fin (k + 1) → ℝ) → Fin k → ℝ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  rw [measurable_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [dualField, Fin.cons_zero]
    fun_prop
  · simp only [dualField, Fin.cons_succ]
    exact Measurable.mul (by fun_prop) ((measurable_pi_apply j).comp (measurable_unit.comp ht))

/-- The numbers `𝔼[Wᵢ Zᵢ]`, where `Z` is a standard Gaussian vector and `W = dualField δ Z`. -/
noncomputable def dualDiag (δ : ℝ) (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  ∫ x, dualField δ x i * x i ∂gauss (k + 1)

lemma integrable_dualField_mul (hδ : 0 < δ) (i : Fin (k + 1)) :
    Integrable (fun x => dualField δ x i * x i) (gauss (k + 1)) := by
  refine (integrable_coord i).bdd_mul (c := 1)
    ((measurable_pi_apply i).comp measurable_dualField).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (dualField δ x j)) (Finset.mem_univ i)).trans
    (sum_dualField_sq_le hδ x)

lemma dualDiag_zero : dualDiag δ k 0 = √(2 / Real.pi) * intA δ := by
  have h := integral_head_tail (k := k) (fun t => t ^ 2 / √(t ^ 2 + δ ^ 2)) fun _ => 1
  have h2 := integral_abs_gaussian fun t => t ^ 2 / √(t ^ 2 + δ ^ 2)
  simp only [sq_abs, mul_one, integral_const, probReal_univ, smul_eq_mul] at h h2
  rw [dualDiag, intA, ← h2, ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [dualField, Fin.cons_zero]
  ring

lemma sum_dualDiag_succ (hδ : 0 < δ) : ∑ i : Fin k, dualDiag δ k i.succ =
    √(2 / Real.pi) * (δ * intB δ) * ∫ y, euclidean y ∂gauss k := by
  have h := integral_head_tail (k := k) (fun t => δ * (1 / √(t ^ 2 + δ ^ 2))) euclidean
  have h2 := integral_abs_gaussian fun t => 1 / √(t ^ 2 + δ ^ 2)
  simp only [sq_abs] at h2
  rw [integral_const_mul, h2] at h
  simp only [dualDiag]
  rw [← integral_finsetSum _ fun i _ => integrable_dualField_mul hδ _, intB,
    show √(2 / Real.pi) * (δ * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
      (1 / √(r ^ 2 + δ ^ 2))) = δ * (√(2 / Real.pi) * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
      (1 / √(r ^ 2 + δ ^ 2))) by ring, ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [dualField, Fin.cons_succ]
  rw [← sum_unit_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Fin.tail]; ring

lemma dualDiag_pos (hδ : 0 < δ) (i : Fin (k + 1)) : 0 < dualDiag δ k i := by
  have hpos : ∀ x : Fin (k + 1) → ℝ, x i ≠ 0 → 0 < dualField δ x i * x i := fun x => by
    refine Fin.cases (fun h0 => ?_) (fun j hj => ?_) i
    · have := root_pos hδ (x 0)
      simp only [dualField, Fin.cons_zero]
      rw [div_mul_eq_mul_div, ← sq]
      positivity
    · have := root_pos hδ (x 0)
      have hy : 0 < euclidean (Fin.tail x) := Real.sqrt_pos.2 <| Finset.sum_pos'
        (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
      have : dualField δ x j.succ * x j.succ =
          δ * x j.succ ^ 2 / (√(x 0 ^ 2 + δ ^ 2) * euclidean (Fin.tail x)) := by
        simp only [dualField, Fin.cons_succ, unit_apply]
        rw [show Fin.tail x j = x j.succ from rfl]
        field_simp
      rw [this]
      positivity
  have hae : ∀ᵐ x ∂gauss (k + 1), x i ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : NNReal) ≠ 0)
    exact Measure.ae_eval_ne (fun _ : Fin (k + 1) => gaussianReal 0 1) i 0
  have hnn : 0 ≤ᵐ[gauss (k + 1)] fun x => dualField δ x i * x i :=
    hae.mono fun x hx => (hpos x hx).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h => ?_
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_dualField_mul hδ i)).1 h.symm
  obtain ⟨x, hx1, hx2⟩ := (hae.and h0).exists
  exact (hpos x hx1).ne' hx2

end Field

/-! ## The two norms in terms of the Gaussian vector -/

lemma euclidean_smul {n : ℕ} {s : ℝ} (hs : 0  ≤  s) (v : Fin n → ℝ) :
    euclidean (s • v) = s * euclidean v := by
  simp only [euclidean, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

lemma euclidean_smul_unit {n : ℕ} (x : Fin n → ℝ) : euclidean x • unit x = x := by
  ext i
  by_cases h : euclidean x = 0
  · have h2 : ∑ i, x i ^ 2 = 0 := by rw [← euclidean_sq, h]; norm_num
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 i (Finset.mem_univ i)
    simp [h, pow_eq_zero_iff two_ne_zero |>.1 this]
  · simp only [Pi.smul_apply, unit_apply, smul_eq_mul]
    field_simp

lemma euclidean_mulVec {n : ℕ} (C : Mat n) (x : Fin n → ℝ) :
    euclidean (C.mulVec x) = euclidean x * euclidean (C.mulVec (unit x)) := by
  conv_lhs => rw [← euclidean_smul_unit x, Matrix.mulVec_smul, euclidean_smul (euclidean_nonneg x)]

lemma hardy_smul {n : ℕ} {p s : ℝ} (hp : p ≠ 0) (hs : 0  ≤  s) (a : Mat n) :
    hardy p (s • a) = s * hardy p a := by
  simp only [hardy, Matrix.smul_mulVec, euclidean_smul hs,
    Real.mul_rpow hs (euclidean_nonneg _), integral_const_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg hs p)
    (integral_nonneg fun x => Real.rpow_nonneg (euclidean_nonneg _) p), ← Real.rpow_mul hs,
    mul_one_div_cancel hp, Real.rpow_one]

lemma hardy_nonneg {n : ℕ} (p : ℝ) (a : Mat n) : 0  ≤  hardy p a :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (euclidean_nonneg _) p) _

/-- `𝔼 |C Z| = 𝔼 |Z| ‖C‖_{H^1}`. -/
lemma integral_euclidean_mulVec {n : ℕ} (hn : 0 < n) (C : Mat n) :
    ∫ x, euclidean (C.mulVec x) ∂gauss n = (∫ x, euclidean x ∂gauss n) * hardy 1 C := by
  simp only [hardy, Real.rpow_one, div_one]
  rw [← integral_radius_mul_unit hn (fun r => r) fun u => euclidean (C.mulVec u)]
  exact integral_congr_ae (ae_of_all _ fun x => euclidean_mulVec C x)

/-- `𝔼 |Z| ^ 4 = n (n + 2)`. -/
lemma integral_euclidean_fourth (n : ℕ) :
    ∫ x, euclidean x ^ 4 ∂gauss n = (n : ℝ) * ((n : ℝ) + 2) := by
  have h := integral_quadratic_sq (n := n) fun _ => 1
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← euclidean_sq, ← pow_mul] at h
  norm_num at h
  rw [h]
  ring

/-- The fourth Hardy norm of a diagonal matrix. -/
lemma hardy_four_diagonal {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    hardy 4 (Matrix.diagonal g) ^ 4 =
      KovalevHardySeparation.fourthTrace g / ((n : ℝ) * ((n : ℝ) + 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : hardy 4 (Matrix.diagonal g) ^ 4 =
      ∫ x, euclidean ((Matrix.diagonal g).mulVec (unit x)) ^ 4 ∂gauss n := by
    have hr : ∀ t : ℝ, t ^ (4 : ℝ) = t ^ 4 := fun t => by exact_mod_cast Real.rpow_natCast t 4
    simp only [hardy, hr]
    rw [← hr, ← Real.rpow_mul (integral_nonneg fun x => by positivity)]
    norm_num
  have h2 := integral_radius_mul_unit hn (fun r => r ^ 4)
    fun u => euclidean ((Matrix.diagonal g).mulVec u) ^ 4
  simp only [← mul_pow, ← euclidean_mulVec] at h2
  rw [integral_euclidean_fourth] at h2
  have h3 : ∫ x, euclidean ((Matrix.diagonal g).mulVec x) ^ 4 ∂gauss n =
      KovalevHardySeparation.fourthTrace g := by
    have h := integral_quadratic_sq fun i => g i ^ 2
    simp only [← pow_mul] at h
    norm_num at h
    rw [KovalevHardySeparation.fourthTrace, ← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [show euclidean ((Matrix.diagonal g).mulVec x) ^ 4 =
      (euclidean ((Matrix.diagonal g).mulVec x) ^ 2) ^ 2 by ring, euclidean_sq]
    simp only [Matrix.mulVec_diagonal, mul_pow]
  rw [h1, eq_div_iff (by positivity), mul_comm, ← h2, h3]

/-- The fourth power of the constant, in terms of `𝔼 |Z|`. -/
lemma sourceConstant_pow {n : ℕ} (hn : 0 < n) : sourceConstant n ^ 4 =
    8 * ((n : ℝ) + 2) * (∫ x, euclidean x ∂gauss n) ^ 4 / (Real.pi ^ 2 * (n : ℝ) ^ 3) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((2 : ℝ) ^ ((5 : ℝ) / 4)) ^ 4 = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have h2 : (((n : ℝ) + 2) ^ ((1 : ℝ) / 4)) ^ 4 = n + 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h3 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le, ← Real.rpow_natCast]
    norm_num
  have h4 : √Real.pi ^ 4 = Real.pi ^ 2 := by
    rw [show √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 by ring, Real.sq_sqrt Real.pi_pos.le]
  have h5 : √(2 : ℝ) ^ 4 = 4 := by
    rw [show √(2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]
    norm_num
  rw [integral_euclidean hn, sourceConstant, div_pow, mul_pow, mul_pow, div_pow, mul_pow, h1, h2,
    h3, h4, h5]
  field_simp
  ring

/-! ## The counterexamples -/

/-- For `k  ≥  1000`, the fourth moment of `D Z` exceeds `π² / 8`, where `D` is the diagonal matrix
with entries `dualDiag (4 / 27) k`. -/
lemma lt_fourthTrace {k : ℕ} (hk : 1000  ≤  k) :
    Real.pi ^ 2 / 8 < KovalevHardySeparation.fourthTrace (dualDiag (4 / 27) k) := by
  have hδ : (0 : ℝ) < 4 / 27 := by norm_num
  have hkR : (1000 : ℝ)  ≤  k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hB := lt_intB
  have hAB : 1  ≤  (1 - 4 / 729) * intA (4 / 27) + 8 / 729 * intB (4 / 27) := by
    have h := one_le_intA_intB hδ
    norm_num at h ⊢
    exact h
  have hgap := fourth_gap hB hAB
  set A := intA (4 / 27)
  set B := intB (4 / 27)
  set s := √(2 / Real.pi)
  have hs : s ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have hE : √k * (999 / 1000)  ≤  ∫ y, euclidean y ∂gauss k := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      (le_integral_euclidean (by omega))
    have : 1 / (k : ℝ)  ≤  1 / 1000 := one_div_le_one_div_of_le (by norm_num) hkR
    linarith
  have hT : s ^ 2 * (16 / 729 * (999 / 1000 * B) ^ 2)  ≤ 
      ∑ i : Fin k, dualDiag (4 / 27) k i.succ ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin k => dualDiag (4 / 27) k i.succ)
    rw [sum_dualDiag_succ hδ, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (s * (4 / 27 * B) * (√k * (999 / 1000))) ^ 2  ≤ 
        (s * (4 / 27 * B) * ∫ y, euclidean y ∂gauss k) ^ 2 := by
      have hB0 : 0  ≤  B := by linarith
      gcongr
    have h3 : (s * (4 / 27 * B) * (√k * (999 / 1000))) ^ 2 =
        k * (s ^ 2 * (16 / 729 * (999 / 1000 * B) ^ 2)) := by
      simp only [mul_pow, Real.sq_sqrt hk0.le]
      ring
    exact le_of_mul_le_mul_left (h3 ▸ h2.trans h1) hk0
  have hU : 0  ≤  ∑ i : Fin k, dualDiag (4 / 27) k i.succ ^ 4 :=
    Finset.sum_nonneg fun i _ => by positivity
  rw [KovalevHardySeparation.fourthTrace, Fin.sum_univ_succ, Fin.sum_univ_succ, dualDiag_zero]
  calc
    Real.pi ^ 2 / 8 = (s ^ 2) ^ 2 * (Real.pi ^ 4 / 32) := by
      rw [hs]
      field_simp
      norm_num
    _ < (s ^ 2) ^ 2 * ((A ^ 2 + 16 / 729 * (999 / 1000 * B) ^ 2) ^ 2 + 2 * A ^ 4) := by
      have : 0 < s ^ 2 := by rw [hs]; positivity
      gcongr
    _ = ((s * A) ^ 2 + s ^ 2 * (16 / 729 * (999 / 1000 * B) ^ 2)) ^ 2 + 2 * ((s * A) ^ 4 + 0) := by
      ring
    _  ≤  _ := by gcongr

/-- In every order `n  ≥  1001` there is a positive diagonal matrix `A` such that
`tr(Aᵀ B) / n  ≤  1` whenever `‖B‖_{H^1}  ≤  1`, while `c_n ‖A‖_{H^4} > 1`. -/
theorem exists_diagonal (n : ℕ) (hn : 1001  ≤  n) : ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
    (∀ b : Mat n, hardy 1 b  ≤  1 →
      (∑ i : Fin n, ∑ j : Fin n, Matrix.diagonal a i j * b i j) / (n : ℝ)  ≤  1) ∧
    1 < sourceConstant n * hardy 4 (Matrix.diagonal a) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hδ : (0 : ℝ) < 4 / 27 := by norm_num
  have hn0 : 0 < k + 1 := k.succ_pos
  have hnR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn0
  set m := ∫ x, euclidean x ∂gauss (k + 1) with hm
  have hm0 : 0 < m := by
    rw [hm, integral_euclidean hn0]
    have h1 := Real.Gamma_pos_of_pos (show 0 < (((k + 1 : ℕ) : ℝ) + 1) / 2 by positivity)
    have h2 := Real.Gamma_pos_of_pos (show 0 < ((k + 1 : ℕ) : ℝ) / 2 by positivity)
    positivity
  have hs : 0 < ((k + 1 : ℕ) : ℝ) / m := div_pos hnR hm0
  refine ⟨(((k + 1 : ℕ) : ℝ) / m) • dualDiag (4 / 27) k, fun i => mul_pos hs (dualDiag_pos hδ i),
    fun b hb => ?_, ?_⟩
  · have h := sum_diag_le (dualField (4 / 27)) measurable_dualField (sum_dualField_sq_le hδ)
      dualField_update_neg b
    rw [integral_euclidean_mulVec hn0, ← hm] at h
    have h1 : ∑ i, ∑ j,
        Matrix.diagonal ((((k + 1 : ℕ) : ℝ) / m) • dualDiag (4 / 27) k) i j * b i j =
        ((k + 1 : ℕ) : ℝ) / m * ∑ i, dualDiag (4 / 27) k i * b i i := by
      simp [Matrix.diagonal_apply, Finset.mul_sum, mul_assoc]
    rw [h1, div_le_one hnR]
    calc
      ((k + 1 : ℕ) : ℝ) / m * ∑ i, dualDiag (4 / 27) k i * b i i
         ≤  ((k + 1 : ℕ) : ℝ) / m * (m * 1) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hb hm0.le)) hs.le
      _ = ((k + 1 : ℕ) : ℝ) := by field_simp
  · rw [Matrix.diagonal_smul, hardy_smul (by norm_num) hs.le]
    refine KovalevHardySeparation.lower_inequality_fails (mul_nonneg ?_ (mul_nonneg hs.le
      (hardy_nonneg _ _))) rfl (KovalevHardySeparation.normalized_fourth_moment hn0 hm0 _
      (sourceConstant_pow hn0) (hardy_four_diagonal hn0 _)) (lt_fourthTrace (by omega))
    have h1 := Real.Gamma_pos_of_pos (show 0 < (((k + 1 : ℕ) : ℝ) + 1) / 2 by positivity)
    have h2 := Real.Gamma_pos_of_pos (show 0 < ((k + 1 : ℕ) : ℝ) / 2 by positivity)
    unfold sourceConstant
    positivity

/-- The lower inequality of the conjecture fails for a positive diagonal matrix in every order
`n  ≥  1001`. -/
theorem diagonal_violation (n : ℕ) (hn : 1001  ≤  n) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      dualHone (Matrix.diagonal a) < sourceConstant n * hardy 4 (Matrix.diagonal a) := by
  obtain ⟨a, ha, hle, hlt⟩ := exists_diagonal n hn
  refine ⟨a, ha, lt_of_le_of_lt (csSup_le ⟨_, 0, ?_, rfl⟩ ?_) hlt⟩
  · simp [hardy, euclidean]
  · rintro v ⟨b, hb, rfl⟩
    exact hle b hb

/-- The lower inequality of the conjecture fails for a positive diagonal matrix in every order
`n  ≥  500001`, the range stated in the written proof. -/
theorem uniform_diagonal_violation (n : ℕ) (hn : 500001  ≤  n) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      dualHone (Matrix.diagonal a) < sourceConstant n * hardy 4 (Matrix.diagonal a) :=
  diagonal_violation n (by omega)

/-! ## The dual norm is a genuine supremum -/

/-- Each entry of `b` is bounded by a multiple of the mean of `|b Z|`. -/
lemma abs_entry_mul_le {n : ℕ} (b : Mat n) (i j : Fin n) :
    |b i j| * ∫ t, |t| ∂gaussianReal 0 1  ≤  ∫ x, euclidean (b.mulVec x) ∂gauss n := by
  have hi := integrable_euclidean_mulVec b
  have hi' := (measurePreserving_reflect j).integrable_comp_of_integrable hi
  have habs : ∀ v : Fin n → ℝ, |v i|  ≤  euclidean v := fun v =>
    Real.abs_le_sqrt (Finset.single_le_sum (fun l _ => sq_nonneg (v l)) (Finset.mem_univ i))
  have hpt : ∀ x : Fin n → ℝ, 2 * |b i j| * |x j|  ≤ 
      euclidean (b.mulVec x) + euclidean (b.mulVec (Function.update x j (-x j))) := fun x => by
    have h : b.mulVec x i - b.mulVec (Function.update x j (-x j)) i = 2 * b i j * x j := by
      have hx : x - Function.update x j (-x j) = Pi.single j (2 * x j) := by
        ext l
        by_cases hl : l = j
        · subst hl; simp; ring
        · simp [hl]
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub, hx, Matrix.mulVec_single]
      simp
      ring
    calc 2 * |b i j| * |x j| = |b.mulVec x i - b.mulVec (Function.update x j (-x j)) i| := by
          rw [h, abs_mul, abs_mul, abs_two]
      _  ≤  |b.mulVec x i| + |b.mulVec (Function.update x j (-x j)) i| := abs_sub _ _
      _  ≤  _ := add_le_add (habs _) (habs _)
  have hx : Integrable (fun x : Fin n → ℝ => |x j|) (gauss n) := (integrable_coord j).abs
  have h := integral_mono (hx.const_mul (2 * |b i j|)) (hi.add hi') hpt
  have hj := integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := j)
    (f := fun t : ℝ => |t|) (by fun_prop)
  rw [integral_const_mul, integral_add' hi hi', gauss, hj, ← gauss] at h
  simp only [Function.comp_def, integral_comp_reflect j hi.aestronglyMeasurable] at h
  linarith

/-- For every matrix of positive order, the pairings in the definition of `dualHone` are bounded
above, so that `dualHone` is their least upper bound and not a default value of `sSup`. -/
theorem isLUB_dualHone {n : ℕ} (hn : 0 < n) (a : Mat n) :
    IsLUB {v : ℝ | ∃ b : Mat n, hardy 1 b  ≤  1 ∧
      v = (∑ i : Fin n, ∑ j : Fin n, a i j * b i j) / (n : ℝ)} (dualHone a) := by
  refine isLUB_csSup ⟨_, 0, by simp [hardy, euclidean], rfl⟩ ?_
  have hc : 0 < ∫ t, |t| ∂gaussianReal 0 1 := by
    have h := Real.Gamma_pos_of_pos (show (0 : ℝ) < (((1 : ℕ) : ℝ) + 1) / 2 by positivity)
    have h1 := integral_pow_mul_exp 1
    simp only [pow_one] at h1
    simp_rw [integral_abs_gaussian fun t => t, mul_comm (Real.exp _), h1]
    positivity
  refine ⟨(∑ i, ∑ j, |a i j| * ((∫ x, euclidean x ∂gauss n) / ∫ t, |t| ∂gaussianReal 0 1)) / n, ?_⟩
  rintro v ⟨b, hb, rfl⟩
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    ((le_abs_self _).trans (abs_mul _ _).le).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))) n.cast_nonneg
  rw [le_div_iff₀ hc]
  refine (abs_entry_mul_le b i j).trans ?_
  rw [integral_euclidean_mulVec hn]
  exact mul_le_of_le_one_right (integral_nonneg euclidean_nonneg) hb

/-! ## The norms of the source -/

/-- `uniformSphere n` is a probability measure for `n > 0`. -/
lemma isProbabilityMeasure_uniformSphere {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformSphere n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_⟩
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [-Measure.toSphere_apply_univ]) (measure_ne_top _ _)

/-- The Hardy norm `(𝔼 |A U| ^ p) ^ (1 / p)` for a uniformly distributed unit vector `U`. -/
noncomputable def sphereHardy {n : ℕ} (p : ℝ) (a : Mat n) : ℝ :=
  (∫ u, ‖Matrix.toEuclideanLin a u.1‖ ^ p ∂uniformSphere n) ^ (1 / p)

/-- The dual of `sphereHardy 1` for the pairing `tr(Aᵀ B) / n`. -/
noncomputable def sphereDual {n : ℕ} (a : Mat n) : ℝ :=
  sSup {v : ℝ | ∃ b : Mat n, sphereHardy 1 b  ≤  1 ∧ v = (a.transpose * b).trace / n}

/-- The average over the direction of a Gaussian vector is the average over the sphere. -/
theorem sphereHardy_eq {n : ℕ} (hn : 0 < n) (p : ℝ) (a : Mat n) :
    sphereHardy p a = hardy p a := by
  have h (u : EuclideanSpace ℝ (Fin n)) :
      ‖Matrix.toEuclideanLin a u‖ = euclidean (a.mulVec u.ofLp) := norm_toLp _
  simp only [sphereHardy, hardy, h]
  rw [integral_unit hn fun u => euclidean (a.mulVec u) ^ p]

lemma trace_transpose_mul {n : ℕ} (a b : Mat n) :
    (a.transpose * b).trace = ∑ i, ∑ j, a i j * b i j := by
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

theorem sphereDual_eq {n : ℕ} (hn : 0 < n) (a : Mat n) : sphereDual a = dualHone a := by
  simp only [sphereDual, dualHone, sphereHardy_eq hn, trace_transpose_mul]

/-- `isLUB_dualHone` for the norms as the source defines them. -/
theorem isLUB_sphereDual {n : ℕ} (hn : 0 < n) (a : Mat n) :
    IsLUB {v : ℝ | ∃ b : Mat n, sphereHardy 1 b  ≤  1 ∧ v = (a.transpose * b).trace / n}
      (sphereDual a) := by
  simpa only [sphereDual_eq hn, sphereHardy_eq hn, trace_transpose_mul] using isLUB_dualHone hn a

/-- `diagonal_violation` for the norms as the source defines them. -/
theorem diagonal_violation_sphere (n : ℕ) (hn : 1001  ≤  n) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      sphereDual (Matrix.diagonal a) < sourceConstant n * sphereHardy 4 (Matrix.diagonal a) := by
  obtain ⟨a, ha, h⟩ := diagonal_violation n hn
  have hn0 : 0 < n := by omega
  exact ⟨a, ha, by rwa [sphereDual_eq hn0, sphereHardy_eq hn0]⟩

/-- `uniform_diagonal_violation` for the norms as the source defines them. -/
theorem uniform_diagonal_violation_sphere (n : ℕ) (hn : 500001  ≤  n) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      sphereDual (Matrix.diagonal a) < sourceConstant n * sphereHardy 4 (Matrix.diagonal a) :=
  diagonal_violation_sphere n (by omega)

/-- Kovalev's Conjecture 6.1 is false: its lower inequality fails. -/
theorem conjecture_false : ¬ ∀ n : ℕ, 2 < n → ∀ a : Mat n,
    sourceConstant n * sphereHardy 4 a  ≤  sphereDual a ∧ sphereDual a  ≤  sphereHardy 4 a := by
  intro h
  obtain ⟨a, -, ha⟩ := diagonal_violation_sphere 1001 le_rfl
  exact (h 1001 (by norm_num) (Matrix.diagonal a)).1.not_gt ha

end KovalevHardyDuality

theorem solution (n : ℕ) (_hn : 500001 ≤ n) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      Prove2MeKovalevHardyDuality.dualHone (Matrix.diagonal a) <
        Prove2MeKovalevHardyDuality.sourceConstant n *
          Prove2MeKovalevHardyDuality.hardy 4 (Matrix.diagonal a) :=
  KovalevHardyDuality.uniform_diagonal_violation n _hn
