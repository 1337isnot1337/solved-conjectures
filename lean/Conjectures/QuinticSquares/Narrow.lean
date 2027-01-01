import Conjectures.QuinticSquares.Hecke
import Conjectures.QuinticSquares.EulerBound
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Generating the group of fractional ideals

In a totally real field of odd degree every fractional ideal is the product of a principal ideal
with totally positive generator, an integral ideal whose prime factors are odd and have `-1` as
a square in the residue field, and the square of a fractional ideal.  This takes the place of
the prime ideal in a given narrow class that the written proof obtains from Chebotarev's density
theorem and the narrow Hilbert class field.  The proof compares two characters and is completed
in `Characters`.
-/

namespace QuinticSquares

open Set NumberField NumberField.InfinitePlace Module Matrix nonZeroDivisors

set_option linter.unusedSectionVars false

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- All prime factors are odd and have `-1` as a square in the residue field. -/
def GoodIdeal (A : (Ideal (𝓞 K))⁰) : Prop :=
  ∀ p : (Ideal (𝓞 K))⁰, Prime (p : Ideal (𝓞 K)) → (p : Ideal (𝓞 K)) ∣ A → IsGood p

theorem GoodIdeal.mul {A B : (Ideal (𝓞 K))⁰} (hA : GoodIdeal A) (hB : GoodIdeal B) :
    GoodIdeal (A * B) := fun p hp h ↦ by
  rcases hp.dvd_or_dvd (show (p : Ideal (𝓞 K)) ∣ (A : Ideal (𝓞 K)) * B from h) with h | h
  · exact hA p hp h
  · exact hB p hp h

theorem goodIdeal_one : GoodIdeal (1 : (Ideal (𝓞 K))⁰) := fun _ hp h ↦
  absurd (isUnit_of_dvd_one h) hp.not_isUnit

theorem goodIdeal_prime {p : (Ideal (𝓞 K))⁰} (hp : IsGood p) : GoodIdeal p := by
  intro q hq h
  have h1 := (hq.dvd_prime_iff_associated hp.prime).1 h
  have h2 : q = p := Subtype.ext (associated_iff_eq.1 h1)
  rwa [h2]

variable [IsTotallyReal K]

/-- The fractional ideals covered by the representation. -/
noncomputable def goodGroup (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {g | ∃ t : Kˣ, (∀ w, 0 < sig w (t : K)) ∧ ∃ A, GoodIdeal A ∧
    ∃ c, g = toPrincipalIdeal (𝓞 K) K t * FractionalIdeal.mk0 K A * c ^ 2}
  one_mem' := ⟨1, fun w ↦ by simp, 1, goodIdeal_one, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨t, ht, A, hA, c, rfl⟩ ⟨t', ht', A', hA', c', rfl⟩
    refine ⟨t * t', fun w ↦ ?_, A * A', hA.mul hA', c * c', ?_⟩
    · rw [Units.val_mul, map_mul]; exact mul_pos (ht w) (ht' w)
    · rw [map_mul, map_mul, mul_pow]; exact mul_mul_mul_comm' _ _ _ _ _ _
  inv_mem' := by
    rintro _ ⟨t, ht, A, hA, c, rfl⟩
    refine ⟨t⁻¹, fun w ↦ ?_, A, hA, c⁻¹ * (FractionalIdeal.mk0 K A)⁻¹, ?_⟩
    · rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_pos.2 (ht w)
    · rw [map_inv]
      exact inv_form (G := Additive (FractionalIdeal (𝓞 K)⁰ K)ˣ) _ _ _
where
  mul_mul_mul_comm' {G : Type _} [CommGroup G] (a b c d e f : G) :
      a * b * c * (d * e * f) = a * d * (b * e) * (c * f) := by
    simp only [mul_left_comm, mul_comm]
  inv_form {G : Type _} [AddCommGroup G] (a b c : G) :
      -(a + b + 2 • c) = -a + b + 2 • (-c + -b) := by abel

/-- Elements with prescribed signs. -/
theorem exists_signs (s : InfinitePlace K → ℝ) (hs : ∀ w, s w ≠ 0) :
    ∃ x : K, ∀ w, 0 < sig w x * s w := by
  have hdet : IsUnit (conj K (om K)).det := isUnit_iff_ne_zero.2 (det_conj_om K)
  have h1 : DenseRange fun q : InfinitePlace K → ℚ ↦ fun i ↦ ((q i : ℚ) : ℝ) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  have h2 : Continuous fun v : InfinitePlace K → ℝ ↦ conj K (om K) *ᵥ v :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have h3 : Function.Surjective fun v : InfinitePlace K → ℝ ↦ conj K (om K) *ᵥ v := fun v ↦
    ⟨(conj K (om K))⁻¹ *ᵥ v, by simp only [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
  have h4 := h3.denseRange.comp h1 h2
  have hopen : IsOpen {v : InfinitePlace K → ℝ | ∀ w, 0 < v w * s w} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w ↦
      isOpen_lt continuous_const ((continuous_apply w).mul continuous_const)
  obtain ⟨q, hq⟩ := h4.exists_mem_open hopen ⟨s, fun w ↦ mul_self_pos.2 (hs w)⟩
  refine ⟨∑ i, (q i : K) * (om K i : K), fun w ↦ ?_⟩
  have h5 := hq w
  simp only [Function.comp, mulVec, dotProduct, conj, Matrix.of_apply] at h5
  rw [map_sum]
  simp_rw [map_mul, map_ratCast]
  convert h5 using 3
  exact mul_comm _ _

/-- A nontrivial quadratic character vanishing on a proper subgroup containing all squares. -/
theorem exists_character {G : Type*} [CommGroup G] (H : Subgroup G) (hsq : ∀ g, g ^ 2 ∈ H)
    (hH : H ≠ ⊤) : ∃ χ : G →* ℤˣ, (∀ g ∈ H, χ g = 1) ∧ ∃ g, χ g = -1 := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra h; push Not at h; exact hH ((Subgroup.eq_top_iff' H).2 h)
  let Q := Additive (G ⧸ H)
  have h2 : ∀ x : Q, 2 • x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective H (Additive.toMul x)
    apply Additive.toMul.injective
    rw [toMul_nsmul, ← hy, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (hsq y)
  let _ : Module (ZMod 2) Q := AddCommGroup.zmodModule h2
  let v : Q := Additive.ofMul (QuotientGroup.mk' H g)
  have hv : v ≠ 0 := fun h ↦ hg ((QuotientGroup.eq_one_iff g).1 h)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod 2) Q, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 h)
  have h3 : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  let χ : G →* ℤˣ :=
    { toFun := fun x ↦ if f (Additive.ofMul (QuotientGroup.mk' H x)) = 0 then 1 else -1
      map_one' := by rw [map_one, ofMul_one, map_zero, ite_eq_left rfl]
      map_mul' := fun x y ↦ by rw [map_mul, ofMul_mul, map_add, h3] }
  have hχ : ∀ x, χ x = if f (Additive.ofMul (QuotientGroup.mk' H x)) = 0 then 1 else -1 :=
    fun _ ↦ rfl
  refine ⟨χ, fun x hx ↦ ?_, g, ?_⟩
  · rw [hχ, show Additive.ofMul (QuotientGroup.mk' H x) = 0 from
      (QuotientGroup.eq_one_iff x).2 hx, map_zero, ite_eq_left rfl]
  · rw [hχ, ite_eq_right hf]

/-- The reduced norm form on an ideal is periodic modulo four. -/
theorem exists_norm_quot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : ∃ d : 𝓞 K → ℤ,
    (∀ x ∈ I, d x * Ideal.absNorm I = Algebra.norm ℤ x) ∧
    ∀ x ∈ I, ∀ y ∈ I,
      ((d (x + 4 * y) : ℤ) : ZMod 4) = (d x : ℤ) := by
  obtain ⟨β⟩ := exists_basis K hI
  let M : I → Matrix (InfinitePlace K) (InfinitePlace K) ℤ := fun x ↦
    Matrix.of fun i j ↦ β.repr (om K j • x) i
  have hMadd : ∀ x y : I, M (x + (4 : ℤ) • y) = M x + (4 : ℤ) • M y := by
    intro x y
    ext i j
    simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply]
    rw [smul_add, smul_comm (om K j) (4 : ℤ) y, map_add, map_smul β.repr (4 : ℤ)]; rfl
  have hM : ∀ x : I, Matrix.diagonal (sv ((x : 𝓞 K) : K)) * conj K (om K) =
      conj K (fun i ↦ (β i : 𝓞 K)) * (M x).map (Int.castRingHom ℝ) := by
    intro x
    ext w j
    rw [diagonal_mul, mul_apply]
    have h1 : ((om K j • x : I) : 𝓞 K) =
        ∑ i, β.repr (om K j • x) i • (β i : 𝓞 K) := by
      conv_lhs => rw [← β.sum_repr (om K j • x)]
      push_cast; rfl
    have h2 := congrArg ((sig w).comp (algebraMap (𝓞 K) K)) h1
    rw [map_sum] at h2
    change sig w ((x : 𝓞 K) : K) * sig w (om K j : K) = _
    have h3 : ((sig w).comp (algebraMap (𝓞 K) K)) ((om K j • x : I) : 𝓞 K) =
        sig w (om K j : K) * sig w ((x : 𝓞 K) : K) := by
      change ((sig w).comp (algebraMap (𝓞 K) K)) (om K j * (x : 𝓞 K)) = _
      rw [map_mul]; rfl
    rw [mul_comm, ← h3, h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_comm]; rfl
  set D := (conj K (om K)).det with hD
  have hD0 : D ≠ 0 := det_conj_om K
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, (conj K fun i ↦ (β i : 𝓞 K)).det =
      ε * (Ideal.absNorm I * D) := by
    have h1 := det_conj_ideal K I β
    rw [← Nat.abs_cast (Ideal.absNorm _), ← abs_mul] at h1
    rcases abs_eq_abs.1 h1 with h | h
    · exact ⟨1, by rw [h, hD]; push_cast; ring⟩
    · exact ⟨-1, by rw [h, hD]; push_cast; ring⟩
  have hdet : ∀ x : I,
      (ε * (M x).det) * Ideal.absNorm I = Algebra.norm ℤ (x : 𝓞 K) := by
    intro x
    have h1 := congrArg Matrix.det (hM x)
    rw [det_mul, det_mul, det_diagonal, hε, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h1
    have h2 : ((Algebra.norm ℤ (x : 𝓞 K) : ℤ) : ℝ) = ∏ w, sv ((x : 𝓞 K) : K) w := by
      have h3 := norm_eq ((x : 𝓞 K) : K)
      rw [← Algebra.coe_norm_int] at h3
      exact_mod_cast h3
    rw [← h2] at h1
    have h4 : ((Algebra.norm ℤ (x : 𝓞 K) : ℤ) : ℝ) =
        (ε * (M x).det) * Ideal.absNorm I := by
      apply mul_right_cancel₀ hD0
      rw [h1]; simp only [eq_intCast]; ring
    exact_mod_cast h4.symm
  refine ⟨fun x ↦ if hx : x ∈ I then ε * (M ⟨x, hx⟩).det else 0,
    fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simp only [dite_eq_left hx]; exact hdet ⟨x, hx⟩
  · have hxy : x + 4 * y ∈ I := add_mem hx (Ideal.mul_mem_left _ _ hy)
    simp only [dite_eq_left hx, dite_eq_left hxy]
    have h1 : (⟨x + 4 * y, hxy⟩ : I) = ⟨x, hx⟩ + (4 : ℤ) • ⟨y, hy⟩ :=
      Subtype.ext (by push_cast; rw [zsmul_eq_mul]; push_cast; rfl)
    rw [h1, hMadd, Int.cast_mul, Int.cast_mul]
    congr 1
    have h2 : ∀ N : Matrix (InfinitePlace K) (InfinitePlace K) ℤ,
        ((N.det : ℤ) : ZMod 4) = (N.map (Int.castRingHom (ZMod 4))).det := fun N ↦ by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [h2, h2]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, eq_intCast, smul_eq_mul]
    push_cast
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, add_zero]

end QuinticSquares
