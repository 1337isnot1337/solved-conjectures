import Conjectures.BerndtssonZeros.Psh
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Zeros close to the reals: definitions

Points of `ℂⁿ` are functions `Fin n → ℂ`. Lengths in the statements are Euclidean.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal ContDiff

namespace BerndtssonZeros

variable {n : ℕ}

/-- The Euclidean length of a real vector. -/
noncomputable def euc (x : Fin n → ℝ) : ℝ := √(∑ i, x i ^ 2)

/-- The real part `x` of `z = x + iy`. -/
def reV (z : Fin n → ℂ) : Fin n → ℝ := fun i => (z i).re

/-- The imaginary part `y` of `z = x + iy`. -/
def imV (z : Fin n → ℂ) : Fin n → ℝ := fun i => (z i).im

/-- The point `x + iy`. -/
def cpx (x y : Fin n → ℝ) : Fin n → ℂ := fun i => ⟨x i, y i⟩

/-- The tube domain `T(K) = {x + iy : x ∈ K}`. -/
def Tube (K : Set (Fin n → ℝ)) : Set (Fin n → ℂ) := {z | reV z ∈ K}

/-- Open convex cones with vertex `0`. -/
structure IsOpenConvexCone (K : Set (Fin n → ℝ)) : Prop where
  isOpen : IsOpen K
  convex : Convex ℝ K
  smul_mem : ∀ s : ℝ, 0 < s → ∀ x ∈ K, s • x ∈ K
  nonempty : K.Nonempty

/-- The relation `K' ⋐ K`: `K'` is a nonempty open cone with `closure K' \ {0} ⊆ K`. -/
structure WellInside (K' K : Set (Fin n → ℝ)) : Prop where
  isOpen : IsOpen K'
  nonempty : K'.Nonempty
  smul_mem : ∀ s : ℝ, 0 < s → ∀ x ∈ K', s • x ∈ K'
  closure_subset : closure K' \ {0} ⊆ K

/-- The set `S` contains no line. -/
def ContainsNoLine (S : Set (Fin n → ℝ)) : Prop :=
  ∀ p v : Fin n → ℝ, v ≠ 0 → ∃ s : ℝ, p + s • v ∉ S

/-- The Laplacian in `ℂⁿ = ℝ²ⁿ`. -/
noncomputable def lap (φ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ :=
  ∑ i, levi φ z (Pi.single i 1)

/-- `μ` is the Riesz measure `Δu` of `u` on the open set `Ω`, in the sense of distributions:
`u` is finite almost everywhere and locally integrable, `μ` is finite on compact subsets of `Ω`, and
`∫ φ dμ = ∫ u Δφ` for all test functions `φ`. -/
structure IsRieszMeasure (u : (Fin n → ℂ) → EReal) (Ω : Set (Fin n → ℂ))
    (μ : Measure (Fin n → ℂ)) : Prop where
  ae_ne_bot : ∀ᵐ z : Fin n → ℂ, z ∈ Ω → u z ≠ ⊥
  locallyIntegrable : LocallyIntegrableOn (fun z => (u z).toReal) Ω
  finite : ∀ L : Set (Fin n → ℂ), IsCompact L → L ⊆ Ω → μ L < ⊤
  integral_eq : ∀ φ : (Fin n → ℂ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ z, φ z ∂μ = ∫ z, (u z).toReal * lap φ z

/-- Berndtsson's class `P(K)`: plurisubharmonic functions `u ≢ -∞` in `T(K)` with
`u(z) ≤ A|z| + B` and `limsup_{x → 0} u(x + iy) ≤ 0` for all `y`. -/
structure ClassP (K : Set (Fin n → ℝ)) (u : (Fin n → ℂ) → EReal) : Prop where
  psh : PSH u (Tube K)
  ne_bot : ∃ z ∈ Tube K, u z ≠ ⊥
  growth : ∃ A B : ℝ, ∀ z ∈ Tube K, u z ≤ ((A * √(∑ i, ‖z i‖ ^ 2) + B : ℝ) : EReal)
  boundary : ∀ y : Fin n → ℝ, limsup (fun x => u (cpx x y)) (𝓝[K] 0) ≤ 0

/-- `log |F|`, with the value `-∞` at the zeros of `F`. -/
noncomputable def logAbs (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : EReal := ENNReal.log ‖F z‖ₑ

/-- The functions `t` of Theorem 1: positive and nondecreasing on `[1, ∞)`, with `t(r)/r → 0`
and `sup t(2r)/t(r) < ∞`. -/
structure Admissible (t : ℝ → ℝ) : Prop where
  pos : ∀ r, 1 ≤ r → 0 < t r
  mono : MonotoneOn t (Ici 1)
  tendsto : Tendsto (fun r => t r / r) atTop (𝓝 0)
  doubling : ∃ D : ℝ, ∀ r, 1 ≤ r → t (2 * r) ≤ D * t r

/-- The density `|x|⁻ⁿ t(|x|)⁻⁽ⁿ⁻¹⁾` in the integral (1). -/
noncomputable def weight (t : ℝ → ℝ) (z : Fin n → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((euc (reV z) ^ n * t (euc (reV z)) ^ (n - 1))⁻¹)

/-- The integral (1) of Berndtsson's condition. -/
noncomputable def convIntegral (μ : Measure (Fin n → ℂ)) (K' : Set (Fin n → ℝ)) (t : ℝ → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ z in {z | reV z ∈ K' ∧ 1 ≤ euc (reV z) ∧ euc (imV z) < t (euc (reV z))}, weight t z ∂μ

/-- The part `s_k` of the integral (1) with `2ᵏ ≤ |x| < 2ᵏ⁺¹`. -/
noncomputable def shell (μ : Measure (Fin n → ℂ)) (K' : Set (Fin n → ℝ)) (t : ℝ → ℝ) (k : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ z in {z | reV z ∈ K' ∧ 2 ^ k ≤ euc (reV z) ∧ euc (reV z) < 2 ^ (k + 1) ∧
    euc (imV z) < t (euc (reV z))}, weight t z ∂μ

/-! ### Elementary facts -/

lemma euc_nonneg (x : Fin n → ℝ) : 0 ≤ euc x := Real.sqrt_nonneg _

lemma norm_le_euc (x : Fin n → ℝ) : ‖x‖ ≤ euc x := by
  refine (pi_norm_le_iff_of_nonneg (euc_nonneg x)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma euc_le (x : Fin n → ℝ) : euc x ≤ √n * ‖x‖ := by
  rw [euc, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (x i)]; gcongr; exact norm_le_pi_norm x i
    _ = _ := by simp

lemma euc_smul (s : ℝ) (x : Fin n → ℝ) : euc (s • x) = |s| * euc x := by
  rw [euc, euc, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  simp [mul_pow]

lemma continuous_euc : Continuous (euc : (Fin n → ℝ) → ℝ) := by unfold euc; fun_prop

lemma continuous_reV : Continuous (reV : (Fin n → ℂ) → Fin n → ℝ) := by unfold reV; fun_prop

lemma continuous_imV : Continuous (imV : (Fin n → ℂ) → Fin n → ℝ) := by unfold imV; fun_prop

lemma isOpen_tube {K : Set (Fin n → ℝ)} (hK : IsOpen K) : IsOpen (Tube K) :=
  hK.preimage continuous_reV

lemma convex_tube {K : Set (Fin n → ℝ)} (hK : Convex ℝ K) : Convex ℝ (Tube K) := by
  intro z hz w hw a b ha hb hab
  have : reV (a • z + b • w) = a • reV z + b • reV w := by ext i; simp [reV]
  exact (show reV (a • z + b • w) ∈ K from this ▸ hK hz hw ha hb hab)

@[simp] lemma reV_cpx (x y : Fin n → ℝ) : reV (cpx x y) = x := rfl
@[simp] lemma imV_cpx (x y : Fin n → ℝ) : imV (cpx x y) = y := rfl
@[simp] lemma cpx_reV_imV (z : Fin n → ℂ) : cpx (reV z) (imV z) = z := rfl

end BerndtssonZeros
