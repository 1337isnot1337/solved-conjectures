import Conjectures.QuinticSquares.ModTwo
import Conjectures.QuinticSquares.Switch
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The lattice with multiplication by `i`

Section 1 of the written proof.  The lattice is written as `O ⊕ D⁻¹` with the trace of the
binary form `a x² + 2 b x y + c y²` of determinant one, which is the norm form of an ideal
of `O[i]`.
-/

namespace QuinticSquares

open Polynomial Module NumberField

section Codifferent

variable (K : Type*) [Field K] [NumberField K]

/-- The codifferent: elements whose trace against every integer of `K` is integral. -/
def codiff : Submodule ℤ K where
  carrier := {y | ∀ x : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (y * x) = n}
  add_mem' := by
    intro a b ha hb x
    obtain ⟨m, hm⟩ := ha x
    obtain ⟨n, hn⟩ := hb x
    exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; rfl⟩
  zero_mem' := by intro x; exact ⟨0, by simp⟩
  smul_mem' := by
    intro c y hy x
    obtain ⟨m, hm⟩ := hy x
    exact ⟨c * m, by
      rw [zsmul_eq_mul, mul_assoc, ← zsmul_eq_mul, map_zsmul, hm, zsmul_eq_mul]; push_cast; rfl⟩

variable {K}

theorem mul_mem_codiff {y : K} (hy : y ∈ codiff K) (b : 𝓞 K) : (b : K) * y ∈ codiff K := by
  intro x
  obtain ⟨n, hn⟩ := hy (b * x)
  exact ⟨n, by rw [← hn]; congr 1; push_cast; ring⟩

/-- A `ℚ`-valued form with integral values comes from a `ℤ`-valued form. -/
theorem exists_int_form {M N : Type*} [AddCommGroup M] [AddCommGroup N] (β : M →ₗ[ℤ] N →ₗ[ℤ] ℚ)
    (h : ∀ x y, ∃ n : ℤ, β x y = n) : ∃ B : M →ₗ[ℤ] N →ₗ[ℤ] ℤ, ∀ x y, (B x y : ℚ) = β x y := by
  choose g hg using h
  refine ⟨LinearMap.mk₂ ℤ g ?_ ?_ ?_ ?_, fun x y ↦ (hg x y).symm⟩
  · intro x y z
    have : ((g (x + y) z : ℤ) : ℚ) = ((g x z + g y z : ℤ) : ℚ) := by
      push_cast; rw [← hg, ← hg, ← hg, map_add, LinearMap.add_apply]
    exact_mod_cast this
  · intro c x z
    have : ((g (c • x) z : ℤ) : ℚ) = ((c • g x z : ℤ) : ℚ) := by
      rw [smul_eq_mul]; push_cast; rw [← hg, ← hg, map_smul, LinearMap.smul_apply, zsmul_eq_mul]
    exact_mod_cast this
  · intro x y z
    have : ((g x (y + z) : ℤ) : ℚ) = ((g x y + g x z : ℤ) : ℚ) := by
      push_cast; rw [← hg, ← hg, ← hg, map_add]
    exact_mod_cast this
  · intro c x z
    have : ((g x (c • z) : ℤ) : ℚ) = ((c • g x z : ℤ) : ℚ) := by
      rw [smul_eq_mul]; push_cast; rw [← hg, ← hg, map_smul, zsmul_eq_mul]
    exact_mod_cast this

/-- The trace pairing `D⁻¹ × O → ℚ`. -/
noncomputable def pairQ : codiff K →ₗ[ℤ] 𝓞 K →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun y x ↦ Algebra.trace ℚ K ((y : K) * x))
    (by intro a b x; simp [add_mul])
    (by intro c a x; simp only [Submodule.coe_smul, zsmul_eq_mul, mul_assoc];
        rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul])
    (by intro a b x; simp [mul_add])
    (by intro c a x; simp only [zsmul_eq_mul]; push_cast
        rw [show (a : K) * ((algebraMap (𝓞 K) K (c : 𝓞 K)) * x) = (c : K) * (a * x) by
          rw [map_intCast]; ring, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul])

/-- The trace pairing between the codifferent and the ring of integers is perfect. -/
theorem exists_pairing : ∃ P : codiff K ≃ₗ[ℤ] Dual ℤ (𝓞 K),
    ∀ (y : codiff K) (x : 𝓞 K), (P y x : ℚ) = Algebra.trace ℚ K ((y : K) * x) := by
  obtain ⟨P, hP⟩ := exists_int_form (pairQ (K := K)) (fun y x ↦ y.2 x)
  have hP' : ∀ (y : codiff K) (x : 𝓞 K), (P y x : ℚ) = Algebra.trace ℚ K ((y : K) * x) := hP
  refine ⟨LinearEquiv.ofBijective P ⟨?_, ?_⟩, hP'⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    apply Subtype.val_injective
    have h0 : Algebra.traceForm ℚ K (y : K) = 0 := by
      refine (integralBasis K).ext fun i ↦ ?_
      have := hP' y (RingOfIntegers.basis K i)
      rw [hy] at this
      rw [Algebra.traceForm_apply, integralBasis_apply]
      simpa using this.symm
    exact (traceForm_nondegenerate ℚ K).1 (y : K) fun w ↦ by rw [h0]; rfl
  · intro φ
    let ψ : Dual ℚ K := (integralBasis K).constr ℚ fun i ↦ (φ (RingOfIntegers.basis K i) : ℚ)
    obtain ⟨y, hy⟩ := ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).surjective ψ
    have key : ∀ x : 𝓞 K, Algebra.trace ℚ K (y * x) = φ x := by
      intro x
      have h1 : Algebra.trace ℚ K (y * x) = ψ x := by
        rw [← hy]; rfl
      rw [h1]
      let F : 𝓞 K →ₗ[ℤ] ℚ := (ψ.restrictScalars ℤ) ∘ₗ (Algebra.linearMap (𝓞 K) K).restrictScalars ℤ
      let G : 𝓞 K →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap ∘ₗ φ
      have : F = G := by
        refine (RingOfIntegers.basis K).ext fun i ↦ ?_
        change ψ (algebraMap (𝓞 K) K (RingOfIntegers.basis K i)) = _
        rw [← integralBasis_apply, Basis.constr_basis]; rfl
      exact LinearMap.congr_fun this x
    refine ⟨⟨y, fun x ↦ ⟨φ x, key x⟩⟩, ?_⟩
    ext x
    have := hP' ⟨y, fun x ↦ ⟨φ x, key x⟩⟩ x
    rw [key] at this
    exact_mod_cast this

/-- The codifferent is reflexive: integral functionals on it are traces against integers. -/
theorem exists_integer_of_functional (φ : codiff K →ₗ[ℤ] ℤ) :
    ∃ q : 𝓞 K, ∀ y : codiff K, (φ y : ℚ) = Algebra.trace ℚ K ((y : K) * q) := by
  obtain ⟨P, hP⟩ := exists_pairing (K := K)
  obtain ⟨q, hq⟩ := (Module.bijective_dual_eval ℤ (𝓞 K)).2 (φ ∘ₗ P.symm.toLinearMap)
  refine ⟨q, fun y ↦ ?_⟩
  rw [← hP]
  have := LinearMap.congr_fun hq (P y)
  simpa using congrArg (Int.cast : ℤ → ℚ) this.symm

/-- Totally positive elements of a number field. -/
def TotPos (a : K) : Prop := ∀ σ : K →+* ℂ, ∃ r : ℝ, 0 < r ∧ σ a = r

/-- The output of the class field argument: a totally positive `a` in the codifferent,
of odd index there, with a binary form of determinant one.  In the notation of the written
proof `a` generates `D⁻¹𝔞` for an odd integral ideal `𝔞` with `-1` a square modulo `𝔞`. -/
structure OddNorm (a : K) (b : 𝓞 K) (c : K) : Prop where
  pos : TotPos a
  mem : a ∈ codiff K
  dual : ∀ y ∈ codiff K, IsIntegral ℤ (c * y)
  det : a * c = 1 + (b : K) ^ 2
  odd : ∃ m : ℤ, Odd m ∧ ∀ y ∈ codiff K, ∃ x : 𝓞 K, (m : K) * y = a * x

end Codifferent

section Lattice

variable {K : Type*} [Field K] [NumberField K] {a c : K} {b : 𝓞 K}

/-- The rational form `Tr(a x x' + b (x y' + y x') + c y y')` on `O ⊕ D⁻¹`. -/
noncomputable def latQ (a : K) (b : 𝓞 K) (c : K) :
    (𝓞 K × codiff K) →ₗ[ℤ] (𝓞 K × codiff K) →ₗ[ℤ] ℚ :=
  let π₁ : 𝓞 K × codiff K →ₗ[ℤ] K :=
    (Algebra.linearMap (𝓞 K) K).restrictScalars ℤ ∘ₗ LinearMap.fst ℤ _ _
  let π₂ : 𝓞 K × codiff K →ₗ[ℤ] K := (codiff K).subtype ∘ₗ LinearMap.snd ℤ _ _
  let μ : K →ₗ[ℤ] K →ₗ[ℤ] K := LinearMap.mul ℤ K
  let m (t : K) : K →ₗ[ℤ] K := LinearMap.mulLeft ℤ t
  let β : (𝓞 K × codiff K) →ₗ[ℤ] (𝓞 K × codiff K) →ₗ[ℤ] K :=
    μ.compl₁₂ (m a ∘ₗ π₁) π₁ + μ.compl₁₂ (m b ∘ₗ π₁) π₂ + μ.compl₁₂ (m b ∘ₗ π₂) π₁ +
      μ.compl₁₂ (m c ∘ₗ π₂) π₂
  β.compr₂ ((Algebra.trace ℚ K).restrictScalars ℤ)

theorem latQ_apply (v w : 𝓞 K × codiff K) : latQ a b c v w =
    Algebra.trace ℚ K (a * v.1 * w.1 + b * v.1 * w.2 + b * v.2 * w.1 + c * v.2 * w.2) := rfl

/-- Every complex embedding is real. -/
def AllReal (K : Type*) [Field K] : Prop := ∀ (σ : K →+* ℂ) (x : K), ∃ r : ℝ, σ x = r

theorem trace_pos (x : K) (hx : TotPos x) : 0 < Algebra.trace ℚ K x := by
  have h1 := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
  choose r hr hr' using fun σ : K →ₐ[ℚ] ℂ ↦ hx σ.toRingHom
  have h2 : ((Algebra.trace ℚ K x : ℚ) : ℝ) = ∑ σ, r σ := by
    have h3 : (((Algebra.trace ℚ K x : ℚ) : ℝ) : ℂ) = ((∑ σ, r σ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      rw [show (((Algebra.trace ℚ K x : ℚ) : ℝ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ K x) by
        simp, h1]
      exact Finset.sum_congr rfl fun σ _ ↦ hr' σ
    exact_mod_cast h3
  have h4 : 0 < ∑ σ, r σ := by
    have : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    exact Finset.sum_pos (fun σ _ ↦ hr σ) Finset.univ_nonempty
  rw [← h2] at h4
  exact_mod_cast h4

theorem totPos_form (hK : AllReal K) (h : OddNorm a b c) {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0) :
    TotPos (a * x * x + b * x * y + b * y * x + c * y * y) := by
  intro σ
  obtain ⟨α, hα, hα'⟩ := h.pos σ
  obtain ⟨β, hβ⟩ := hK σ b
  obtain ⟨γ, hγ⟩ := hK σ c
  obtain ⟨ξ, hξ⟩ := hK σ x
  obtain ⟨η, hη⟩ := hK σ y
  have hdet : α * γ = 1 + β ^ 2 := by
    have := congrArg σ h.det
    rw [map_mul, map_add, map_one, map_pow, hα', hβ, hγ] at this
    exact_mod_cast this
  refine ⟨α * ξ * ξ + β * ξ * η + β * η * ξ + γ * η * η, ?_, by
    simp only [map_add, map_mul, hα', hβ, hγ, hξ, hη]; push_cast; rfl⟩
  have h1 : α * (α * ξ * ξ + β * ξ * η + β * η * ξ + γ * η * η) = (α * ξ + β * η) ^ 2 + η ^ 2 := by
    linear_combination η ^ 2 * hdet
  have h2 : 0 < (α * ξ + β * η) ^ 2 + η ^ 2 := by
    by_cases hη0 : η = 0
    · have : ξ ≠ 0 := by
        rintro rfl
        rcases hxy with h | h
        · exact h ((map_eq_zero σ).1 (by rw [hξ]; simp))
        · exact h ((map_eq_zero σ).1 (by rw [hη, hη0]; simp))
      rw [hη0, show (α * ξ + β * 0) ^ 2 + (0 : ℝ) ^ 2 = (α * ξ) ^ 2 by ring]
      exact sq_pos_of_ne_zero (mul_ne_zero hα.ne' this)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hη0)
  rw [← h1] at h2
  exact (mul_pos_iff_of_pos_left hα).1 h2

theorem exists_lattice (hK : AllReal K) (h : OddNorm a b c) :
    ∃ B : (𝓞 K × codiff K) →ₗ[ℤ] (𝓞 K × codiff K) →ₗ[ℤ] ℤ, IsUnimodularLattice B ∧
      ∀ v w, (B v w : ℚ) =
      Algebra.trace ℚ K (a * v.1 * w.1 + b * v.1 * w.2 + b * v.2 * w.1 + c * v.2 * w.2) := by
  obtain ⟨B, hB⟩ := exists_int_form (latQ a b c) (by
    intro v w
    rw [latQ_apply, map_add, map_add, map_add]
    obtain ⟨n₁, h₁⟩ := h.mem (v.1 * w.1)
    obtain ⟨n₂, h₂⟩ := w.2.2 (b * v.1)
    obtain ⟨n₃, h₃⟩ := v.2.2 (b * w.1)
    obtain ⟨n₄, h₄⟩ := w.2.2 ⟨_, h.dual v.2 v.2.2⟩
    refine ⟨n₁ + n₂ + n₃ + n₄, ?_⟩
    push_cast at h₁ h₂ h₃ h₄ ⊢
    rw [← h₁, ← h₂, ← h₃, ← h₄]
    congr 1
    · congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    · congr 1; change _ = _ * (c * _); ring)
  have hB' : ∀ v w, (B v w : ℚ) =
      Algebra.trace ℚ K (a * v.1 * w.1 + b * v.1 * w.2 + b * v.2 * w.1 + c * v.2 * w.2) := hB
  refine ⟨B, ⟨?_, ?_, ?_⟩, hB'⟩
  · intro v w
    have : (B v w : ℚ) = B w v := by rw [hB', hB']; congr 1; ring
    exact_mod_cast this
  · intro v hv
    have h1 : 0 < (B v v : ℚ) := by
      rw [hB']
      refine trace_pos _ (totPos_form hK h ?_)
      by_contra hcon
      push Not at hcon
      apply hv
      ext
      · simpa using hcon.1
      · simpa using hcon.2
    exact_mod_cast h1
  · intro φ
    obtain ⟨P, hP⟩ := exists_pairing (K := K)
    obtain ⟨p, hp⟩ := P.surjective (φ ∘ₗ LinearMap.inl ℤ _ _)
    obtain ⟨q, hq⟩ := exists_integer_of_functional (φ ∘ₗ LinearMap.inr ℤ _ _)
    let x : 𝓞 K := ⟨c * p, h.dual p p.2⟩ - b * q
    let y : codiff K := ⟨(q : K) * a - b * p,
      sub_mem (mul_mem_codiff h.mem q) (mul_mem_codiff p.2 b)⟩
    have hx : (x : K) = c * p - b * q := rfl
    have hy : (y : K) = q * a - b * p := rfl
    refine ⟨(x, y), fun w ↦ ?_⟩
    have h1 : φ w = (φ ∘ₗ LinearMap.inl ℤ _ _) w.1 + (φ ∘ₗ LinearMap.inr ℤ _ _) w.2 := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]; simp
    have : (B (x, y) w : ℚ) = φ w := by
      rw [h1, ← hp, hB', Int.cast_add, hP, hq, ← map_add]
      congr 1
      simp only [hx, hy]
      linear_combination (p * w.1 + q * w.2 : K) * h.det
    exact_mod_cast this

/-- Multiplication by `i` in the lattice. -/
def latJ (h : OddNorm a b c) : End ℤ (𝓞 K × codiff K) where
  toFun v := (-(b * v.1) - ⟨c * v.2, h.dual v.2 v.2.2⟩,
    ⟨v.1 * a + b * v.2, add_mem (mul_mem_codiff h.mem v.1) (mul_mem_codiff v.2.2 b)⟩)
  map_add' v w := by
    ext
    · change -((b : K) * ((v.1 + w.1 : 𝓞 K) : K)) - c * ((v.2 + w.2 : codiff K) : K) =
        (-((b : K) * v.1) - c * v.2) + (-((b : K) * w.1) - c * w.2)
      push_cast; ring
    · simp; ring
  map_smul' n v := by
    ext
    · change -((b : K) * ((n • v.1 : 𝓞 K) : K)) - c * ((n • v.2 : codiff K) : K) = _
      rw [RingHom.id_apply]
      have : (((n • (-(b * v.1) - ⟨c * v.2, h.dual v.2 v.2.2⟩ : 𝓞 K) : 𝓞 K)) : K) =
        n * (-((b : K) * v.1) - c * v.2) := by
        rw [zsmul_eq_mul]; exact (map_mul (algebraMap (𝓞 K) K) _ _).trans (by rw [map_intCast]; rfl)
      refine Eq.trans ?_ this.symm
      simp only [zsmul_eq_mul, Submodule.coe_smul, map_mul, map_intCast]; ring
    · simp; ring

theorem latJ_fst (h : OddNorm a b c) (v : 𝓞 K × codiff K) :
    ((latJ h v).1 : K) = -(b * v.1) - c * v.2 := rfl

theorem latJ_snd (h : OddNorm a b c) (v : 𝓞 K × codiff K) :
    ((latJ h v).2 : K) = v.1 * a + b * v.2 := rfl

/-- Multiplication by an integer `α` of `K` on the lattice. -/
def latA (α : 𝓞 K) : End ℤ (𝓞 K × codiff K) where
  toFun v := (α * v.1, ⟨α * v.2, mul_mem_codiff v.2.2 α⟩)
  map_add' v w := by
    ext
    · simp; ring
    · simp; ring
  map_smul' n v := by
    ext
    · simp; ring
    · simp; ring

theorem latA_fst (α : 𝓞 K) (v : 𝓞 K × codiff K) : (latA α v).1 = α * v.1 := rfl

theorem latA_snd (α : 𝓞 K) (v : 𝓞 K × codiff K) : ((latA α v).2 : K) = α * v.2 := rfl

theorem aeval_latA (α : 𝓞 K) (p : ℤ[X]) (v : 𝓞 K × codiff K) :
    aeval (latA α) p v = latA (aeval α p) v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, map_add]
    ext
    · simp [latA_fst]; ring
    · simp [latA_snd]; ring
  | monomial n m =>
    have : ∀ n : ℕ, ∀ v, ((latA α) ^ n) v = latA (α ^ n) v := by
      intro n
      induction n with
      | zero => intro v; ext <;> simp [latA_fst, latA_snd]
      | succ n ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, ih]
        ext
        · simp [latA_fst]; ring
        · simp [latA_snd]; ring
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, this,
      Module.algebraMap_end_apply]
    ext
    · simp [latA_fst, mul_assoc]
    · simp [latA_snd, mul_assoc]

theorem finrank_codiff : finrank ℤ (codiff K) = finrank ℚ K := by
  obtain ⟨P, -⟩ := exists_pairing (K := K)
  rw [P.finrank_eq, Module.finrank_linearMap_self, RingOfIntegers.rank]

end Lattice

section ModTwoVectors

variable {K : Type*} [Field K] [NumberField K] {a c : K} {b : 𝓞 K}

/-- Integers `z` and `d` of `K`: modulo two, `z` generates an isotropic module over the powers of
`α`, and it pairs oddly with `d`. They give the vectors `z` and `c` of `SwitchData`. -/
theorem exists_vectors (h : OddNorm a b c) (α : 𝓞 K) {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible f) (hα : aeval α f = 0) (hdeg : f.natDegree = finrank ℚ K)
    (hdisc : (2 : ℤ) ∣ f.discr) (G : 𝓞 K →ₗ[ℤ] 𝓞 K →ₗ[ℤ] ℤ)
    (hG : ∀ x y, (G x y : ℚ) = Algebra.trace ℚ K (a * x * y)) :
    ∃ z d : 𝓞 K, (∀ p : ℤ[X], (2 : ℤ) ∣ G (aeval α p * z) z) ∧ ¬ (2 : ℤ) ∣ G z d := by
  let A : End ℤ (𝓞 K) := LinearMap.mulLeft ℤ α
  have hA : ∀ (p : ℤ[X]) x, aeval A p x = aeval α p * x := by
    intro p x
    have : A = Algebra.lmul ℤ (𝓞 K) α := rfl
    rw [this, aeval_algHom_apply]; rfl
  obtain ⟨z, hz, hiso⟩ := exists_isotropic_lift G A
    (by
      intro x y
      have : (G x y : ℚ) = G y x := by rw [hG, hG]; congr 1; ring
      exact_mod_cast this)
    (by
      intro x y
      have : (G (α * x) y : ℚ) = G x (α * y) := by
        rw [hG, hG]; congr 1; push_cast; ring
      exact_mod_cast this)
    hf hirr (by ext x; rw [hA, hα, zero_mul]; rfl) (by rw [RingOfIntegers.rank, hdeg]) hdisc
  refine ⟨z, ?_⟩
  have h1 : ∀ p : ℤ[X], (2 : ℤ) ∣ G (aeval α p * z) z := fun p ↦ by rw [← hA]; exact hiso p
  by_contra hcon
  push Not at hcon
  have h2 : ∀ d, (2 : ℤ) ∣ G z d := fun d ↦ hcon d h1
  apply hz
  have h3 : a * z / 2 ∈ codiff K := by
    intro x
    obtain ⟨n, hn⟩ := h2 x
    refine ⟨n, ?_⟩
    have h4 : Algebra.trace ℚ K (a * z * x) = 2 * n := by rw [← hG, hn]; push_cast; rfl
    have h5 : a * (z : K) / 2 * x = (1 / 2 : ℚ) • (a * z * x) := by
      rw [Algebra.smul_def, map_div₀, map_one, map_ofNat]; ring
    rw [h5, map_smul, h4, smul_eq_mul]; ring
  obtain ⟨m, ⟨k, hk⟩, hm⟩ := h.odd
  obtain ⟨x, hx⟩ := hm _ h3
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    obtain ⟨r, hr, hr'⟩ := h.pos σ.toRingHom
    rw [map_zero] at hr'
    exact hr.ne (by exact_mod_cast hr')
  have h6 : (m : K) * z = 2 * x := by
    have : a * ((m : K) * z) = a * (2 * x) := by linear_combination 2 * hx
    exact mul_left_cancel₀ ha this
  refine ⟨x - (k : 𝓞 K) * z, ?_⟩
  · apply RingOfIntegers.coe_injective
    rw [hk] at h6
    push_cast at h6
    rw [zsmul_eq_mul, map_mul, map_sub, map_mul, map_intCast, map_intCast]
    push_cast
    linear_combination h6

end ModTwoVectors

section Assemble

universe u

variable {K : Type u} [Field K] [NumberField K] {a c : K} {b : 𝓞 K}

/-- The data of Section 3 on the lattice `O ⊕ D⁻¹`. -/
theorem switchData (h : OddNorm a b c) (α z d : 𝓞 K)
    {B : (𝓞 K × codiff K) →ₗ[ℤ] (𝓞 K × codiff K) →ₗ[ℤ] ℤ} (hB : IsUnimodularLattice B)
    (hB' : ∀ v w, (B v w : ℚ) =
      Algebra.trace ℚ K (a * v.1 * w.1 + b * v.1 * w.2 + b * v.2 * w.1 + c * v.2 * w.2))
    (hz : ∀ p : ℤ[X], (2 : ℤ) ∣ B (aeval α p * z, 0) (z, 0)) :
    SwitchData B (latA α) (latJ h) (z, 0) (d, 0) where
  lat := hB
  selfAdj v w := by
    have : (B (latA α v) w : ℚ) = B v (latA α w) := by
      rw [hB', hB']; congr 1
      simp only [latA_fst, latA_snd, map_mul]; ring
    exact_mod_cast this
  isom v w := by
    have : (B (latJ h v) (latJ h w) : ℚ) = B v w := by
      rw [hB', hB']; congr 1
      simp only [latJ_fst, latJ_snd]
      linear_combination (a * v.1 * w.1 + b * v.1 * w.2 + b * v.2 * w.1 + c * v.2 * w.2) * h.det
    exact_mod_cast this
  sq v := by
    ext
    · rw [latJ_fst, latJ_snd, latJ_fst, Prod.fst_neg]; push_cast
      linear_combination (-(v.1 : K)) * h.det
    · rw [latJ_snd, latJ_fst, latJ_snd, Prod.snd_neg, Submodule.coe_neg]
      linear_combination (-(v.2 : K)) * h.det
  comm v := by
    ext
    · rw [latJ_fst, latA_fst, latA_fst, latA_snd]; push_cast
      exact (congrArg (fun t : K ↦ (α : K) * t) (latJ_fst h v)).trans (by ring)
    · rw [latA_snd, latJ_snd, latJ_snd, latA_fst, latA_snd]; push_cast; ring
  iso p := by
    rw [aeval_latA]
    convert hz p using 2
    congr 1
    ext <;> simp [latA_fst, latA_snd]
  orth p := by
    have : (B (aeval (latA α) p (z, 0)) (latJ h (d, 0)) : ℚ) = (0 : ℤ) := by
      rw [hB', aeval_latA, Int.cast_zero, ← map_zero (Algebra.trace ℚ K)]
      congr 1
      rw [latJ_fst, latJ_snd, latA_fst, latA_snd]
      simp only [Submodule.coe_zero]
      ring
    exact_mod_cast this

/-- The theorem of the written proof, from the output of the class field argument and the
dichotomy for unimodular lattices of rank `2d`. -/
theorem exists_matrix_of_oddNorm (hK : AllReal K) (h : OddNorm a b c) (α : 𝓞 K) {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible f) (hα : aeval α f = 0)
    (hdeg : f.natDegree = finrank ℚ K) (hdisc : (2 : ℤ) ∣ f.discr) {n : ℕ}
    (hn : n = 2 * f.natDegree)
    (dichotomy : ∀ (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
      (F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ), finrank ℤ M = n → IsUnimodularLattice F →
      (∃ b : Basis (Fin n) ℤ M, ∀ i j, F (b i) (b j) = if i = j then 1 else 0) ∨
      ∃ w, IsCharacteristic F w ∧ F w w = 2) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm ∧ A.charpoly = f ^ 2 := by
  obtain ⟨B, hB, hB'⟩ := exists_lattice hK h
  let G : 𝓞 K →ₗ[ℤ] 𝓞 K →ₗ[ℤ] ℤ := B.compl₁₂ (LinearMap.inl ℤ _ _) (LinearMap.inl ℤ _ _)
  have hG' : ∀ x y, G x y = B (x, 0) (y, 0) := fun x y ↦ rfl
  obtain ⟨z, d, hz, hzd⟩ := exists_vectors h α hf hirr hα hdeg hdisc G (by
    intro x y
    rw [hG', hB']
    simp)
  have hfin : Module.Finite ℤ (codiff K) := by
    obtain ⟨P, -⟩ := exists_pairing (K := K)
    exact Module.Finite.equiv P.symm
  have hfree : Module.Free ℤ (codiff K) := by
    obtain ⟨P, -⟩ := exists_pairing (K := K)
    exact Module.Free.of_equiv P.symm
  have hrank : finrank ℤ (𝓞 K × codiff K) = n := by
    rw [finrank_prod, finrank_codiff, RingOfIntegers.rank, hn, hdeg, two_mul]
  obtain ⟨M, _, F, T, g, e, hg, hgT, hFT, he⟩ :=
    exists_stable_orthonormal (ι := Fin n) (switchData h α z 0 hB hB' hz)
      (switchData h α z d hB hB' hz) hzd (by rw [hrank]; exact dichotomy)
  have hTf : aeval T f = 0 := by
    ext x
    apply hg
    rw [aeval_intertwine g T (latA α) hgT, aeval_latA, hα, LinearMap.zero_apply, map_zero]
    ext <;> simp [latA_fst, latA_snd]
  have hrepr : ∀ i v, e.repr v i = F (e i) v := by
    intro i v
    have h1 : F (e i) v = F (e i) (∑ j, e.repr v j • e j) := by rw [e.sum_repr]
    rw [h1, map_sum]
    simp [he]
  have hsym : F = F.flip := by
    refine e.ext fun i ↦ e.ext fun j ↦ ?_
    rw [LinearMap.flip_apply, he, he]
    simp only [eq_comm]
  refine ⟨LinearMap.toMatrix e e T, ?_, ?_⟩
  · ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hrepr, hrepr,
      ← hFT]
    exact LinearMap.congr_fun (LinearMap.congr_fun hsym _) _
  · refine charpoly_eq_pow hf hirr 2 (by rw [Fintype.card_fin, hn]) _ ?_
    rw [show aeval (LinearMap.toMatrix e e T) f =
      (LinearMap.toMatrixAlgEquiv e) (aeval T f) from
        aeval_algHom_apply (LinearMap.toMatrixAlgEquiv e).toAlgHom T f, hTf, map_zero]

end Assemble

end QuinticSquares
