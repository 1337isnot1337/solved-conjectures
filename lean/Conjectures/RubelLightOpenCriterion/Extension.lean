import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Smooth.Field

/-!
# Extension of derivations in characteristic zero

A derivation from a domain of characteristic zero into a field that contains it extends to the
field. A derivation that maps a subfield into itself also maps every algebraic element into the
field that this element generates.
-/

open Polynomial

namespace RubelLightOpenCriterion

lemma formallySmooth_of_charZero (F K : Type) [Field F] [Field K] [Algebra F K] [CharZero F] :
    Algebra.FormallySmooth F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  have hs' : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range ((↑) : s → K))) K :=
    hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

/-- A copy of the ring of dual numbers, without its usual algebra structures. -/
def Dual (K : Type) : Type := TrivSqZeroExt K K

noncomputable instance (K : Type) [Field K] : CommRing (Dual K) :=
  inferInstanceAs (CommRing (TrivSqZeroExt K K))

/-- Derivations into a field of characteristic zero extend from a subring. -/
theorem exists_derivation_extension {R K : Type} [CommRing R] [IsDomain R] [CharZero R] [Field K]
    [Algebra R K] [FaithfulSMul R K] (d : Derivation ℤ R K) :
    ∃ D : Derivation ℤ K K, ∀ r, D (algebraMap R K r) = d r := by
  let : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  have : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  have : CharZero (FractionRing R) := IsFractionRing.charZero_of_isFractionRing R
  have : Algebra.FormallySmooth (FractionRing R) K := formallySmooth_of_charZero _ _
  have : Algebra.FormallySmooth R (FractionRing R) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth R K := Algebra.FormallySmooth.comp R (FractionRing R) K
  let φ : R →+* Dual K :=
    { toFun := fun r ↦ (TrivSqZeroExt.inl (algebraMap R K r) + TrivSqZeroExt.inr (d r) :
        TrivSqZeroExt K K)
      map_one' := by
        apply TrivSqZeroExt.ext
        · change algebraMap R K 1 + 0 = 1; simp
        · change 0 + d 1 = 0; simp
      map_zero' := by
        apply TrivSqZeroExt.ext
        · change algebraMap R K 0 + 0 = 0; simp
        · change 0 + d 0 = 0; simp
      map_add' := fun a b ↦ by
        apply TrivSqZeroExt.ext
        · change algebraMap R K (a + b) + 0 = (algebraMap R K a + 0) + (algebraMap R K b + 0)
          simp
        · change 0 + d (a + b) = (0 + d a) + (0 + d b); simp
      map_mul' := fun a b ↦ by
        apply TrivSqZeroExt.ext
        · change algebraMap R K (a * b) + 0 = (algebraMap R K a + 0) * (algebraMap R K b + 0)
          simp
        · change 0 + d (a * b) =
            (algebraMap R K a + 0) * (0 + d b) + (0 + d a) * (algebraMap R K b + 0)
          simp [Algebra.smul_def, mul_comm] }
  let : Algebra R (Dual K) := φ.toAlgebra
  let π : Dual K →ₐ[R] K :=
    { toFun := fun x ↦ TrivSqZeroExt.fst (R := K) (M := K) x
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      commutes' := fun r ↦ by change algebraMap R K r + 0 = _; simp }
  have hπ : Function.Surjective π := fun a ↦ ⟨(TrivSqZeroExt.inl a : TrivSqZeroExt K K), rfl⟩
  have hker : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    have ha' : TrivSqZeroExt.fst (R := K) (M := K) a = 0 := ha
    have hb' : TrivSqZeroExt.fst (R := K) (M := K) b = 0 := hb
    rw [Ideal.mem_bot]
    apply TrivSqZeroExt.ext
    · change TrivSqZeroExt.fst (R := K) (M := K) a * TrivSqZeroExt.fst (R := K) (M := K) b = 0
      rw [ha', zero_mul]
    · change TrivSqZeroExt.fst (R := K) (M := K) a * TrivSqZeroExt.snd (R := K) (M := K) b +
        TrivSqZeroExt.snd (R := K) (M := K) a * TrivSqZeroExt.fst (R := K) (M := K) b = 0
      rw [ha', hb', zero_mul, mul_zero, zero_add]
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) π hπ hker
  have hL : ∀ a, TrivSqZeroExt.fst (R := K) (M := K) (L a) = a := fun a ↦
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R K) π hπ hker a
  let D : K →+ K :=
    { toFun := fun a ↦ TrivSqZeroExt.snd (R := K) (M := K) (L a)
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun a b ↦ by rw [map_add]; rfl }
  refine ⟨Derivation.mk' D.toIntLinearMap fun a b ↦ ?_, fun r ↦ ?_⟩
  · change TrivSqZeroExt.snd (R := K) (M := K) (L (a * b)) = _
    rw [map_mul]
    change TrivSqZeroExt.fst (R := K) (M := K) (L a) * TrivSqZeroExt.snd (R := K) (M := K) (L b) +
      TrivSqZeroExt.snd (R := K) (M := K) (L a) * TrivSqZeroExt.fst (R := K) (M := K) (L b) = _
    rw [hL, hL, mul_comm _ b]; rfl
  · change TrivSqZeroExt.snd (R := K) (M := K) (L (algebraMap R K r)) = _
    rw [AlgHom.commutes]
    change 0 + d r = d r
    simp

section Subfield

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- The value of a derivation at a root, in terms of its values at the coefficients. -/
lemma derivation_aeval (D : Derivation ℤ K K) (L : Subfield K) (p : L[X]) (b : K) :
    D (aeval b p) = (p.sum fun i c ↦ D c * b ^ i) + aeval b (derivative p) * D b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, derivative_add, map_add,
      Polynomial.sum_add_index p q _ (by simp) (by intros; simp [add_mul])]
    ring
  | monomial n a =>
    rw [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, Polynomial.sum_monomial_index
      _ _ (by simp), derivative_monomial, aeval_monomial]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    change (a : K) * _ + b ^ n * D (a : K) = _
    change _ = D (a : K) * b ^ n + (a : K) * n * b ^ (n - 1) * D b
    ring

/-- If a derivation preserves a subfield and `b` is algebraic over it, then the derivative of `b`
lies in every larger subfield that contains `b`. -/
lemma derivation_mem (D : Derivation ℤ K K) (L M : Subfield K) (hLM : L ≤ M)
    (hD : ∀ c ∈ L, D c ∈ L) {b : K} (hb : b ∈ M) (hbL : IsIntegral L b) : D b ∈ M := by
  have h1 := derivation_aeval D L (minpoly L b) b
  have hcz : CharZero L := inferInstance
  have h2 : aeval b (derivative (minpoly L b)) ≠ 0 :=
    (minpoly.irreducible hbL).separable.aeval_derivative_ne_zero (minpoly.aeval L b)
  have h4 : ∀ p : L[X], aeval b p ∈ M := by
    intro p
    rw [aeval_eq_sum_range]
    exact M.sum_mem fun i _ ↦ M.mul_mem (hLM (p.coeff i).2) (M.pow_mem hb i)
  rw [minpoly.aeval, map_zero] at h1
  have h3 : D b = -((minpoly L b).sum fun i c ↦ D c * b ^ i) /
      aeval b (derivative (minpoly L b)) := by
    rw [eq_div_iff h2]; linear_combination -h1
  rw [h3]
  refine M.div_mem (M.neg_mem (M.sum_mem fun i _ ↦ M.mul_mem (hLM (hD _ (Subtype.prop _)))
    (M.pow_mem hb i))) (h4 _)

omit [CharZero K] in
/-- If a derivation preserves a subfield and annihilates an algebraic element `b`, then it
annihilates the coefficients of the minimal polynomial of `b`. -/
lemma derivation_coeff_minpoly (D : Derivation ℤ K K) (L : Subfield K)
    (hD : ∀ c ∈ L, D c ∈ L) {b : K} (hbL : IsIntegral L b) (hDb : D b = 0) (i : ℕ) :
    D ((minpoly L b).coeff i) = 0 := by
  have h1 := derivation_aeval D L (minpoly L b) b
  rw [minpoly.aeval, map_zero, hDb, mul_zero, add_zero] at h1
  set P := minpoly L b
  let Q : L[X] := ∑ i ∈ Finset.range P.natDegree, C ⟨D (P.coeff i), hD _ (P.coeff i).2⟩ * X ^ i
  have hQc : ∀ i < P.natDegree, Q.coeff i = ⟨D (P.coeff i), hD _ (P.coeff i).2⟩ := by
    intro i hi
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) (by intro j _ hj; simp [hj.symm])]
    simp
  have hP : P.Monic := minpoly.monic hbL
  have hlead : D (P.coeff P.natDegree) = 0 := by
    have : P.coeff P.natDegree = 1 := hP
    rw [this]; change D (1 : K) = 0; simp
  have hQ0 : aeval b Q = 0 := by
    rw [Polynomial.sum_over_range _ (by simp), Finset.sum_range_succ, hlead, zero_mul, add_zero]
      at h1
    rw [h1]
    simp only [Q, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rfl
  have hdeg : Q.degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hj)
  have hQ : Q = 0 := by
    by_contra h
    exact absurd (minpoly.degree_le_of_ne_zero L b h hQ0) (not_le.2 hdeg)
  rcases lt_trichotomy i P.natDegree with hi | hi | hi
  · have h2 := hQc i hi
    rw [hQ, coeff_zero] at h2
    exact (congrArg Subtype.val h2).symm
  · rw [hi]; exact hlead
  · rw [coeff_eq_zero_of_natDegree_lt hi]; change D (0 : K) = 0; simp

end Subfield

end RubelLightOpenCriterion
