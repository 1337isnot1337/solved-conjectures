import Conjectures.GorensteinFourSI.GenericLine
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.Tactic.Algebraize
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Extension of derivations

In characteristic zero every derivation of a subfield extends to the whole field. Hence values of a
derivation on algebraically independent elements can be prescribed.
-/

namespace GorensteinFourSI

open MvPolynomial

/-- Lifting of a field of characteristic zero through a square-zero extension. -/
theorem exists_lift_of_square_zero {k E B : Type*} [Field k] [CharZero k] [Field E] [Algebra k E]
    [Algebra.EssFiniteType k E] [CommRing B] (h : k →+* B) (g : B →+* E)
    (hg : Function.Surjective g) (hgh : ∀ a, g (h a) = algebraMap k E a)
    (hker : ∀ a b, g a = 0 → g b = 0 → a * b = 0) :
    ∃ H : E →+* B, (∀ x, g (H x) = x) ∧ ∀ a, H (algebraMap k E a) = h a := by
  algebraize [h]
  let g' : B →ₐ[k] E := { g with commutes' := fun a => hgh a }
  have hn : IsNilpotent (RingHom.ker (g' : B →+* E)) := by
    refine ⟨2, ?_⟩
    rw [Submodule.zero_eq_bot, eq_bot_iff, sq, Ideal.mul_le]
    intro a ha b hb
    exact (Ideal.mem_bot).2 (hker a b ha hb)
  let H := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k E) g' hg hn
  exact ⟨H.toRingHom, fun x => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k E) g' hg
    hn x, fun a => H.commutes a⟩

/-- A derivation of a field of characteristic zero extends to every larger field. -/
theorem exists_derivation_extension {k E : Type*} [Field k] [CharZero k] [Field E] [Algebra k E]
    [Algebra.EssFiniteType k E]
    (h : k →+* TrivSqZeroExt E E) (hh : ∀ a, (h a).fst = algebraMap k E a) :
    ∃ D : Derivation ℤ E E, ∀ a, D (algebraMap k E a) = (h a).snd := by
  obtain ⟨H, h1, h2⟩ := exists_lift_of_square_zero h (TrivSqZeroExt.fstHom ℤ E E).toRingHom
    (fun x => ⟨TrivSqZeroExt.inl x, TrivSqZeroExt.fst_inl E x⟩) hh fun a b ha hb => by
      have ha' : a.fst = 0 := ha
      have hb' : b.fst = 0 := hb
      ext
      · rw [TrivSqZeroExt.fst_mul, ha', zero_mul, TrivSqZeroExt.fst_zero]
      · rw [TrivSqZeroExt.snd_mul, ha', hb']
        simp
  exact ⟨derivationOfHom H h1, fun a => congrArg TrivSqZeroExt.snd (h2 a)⟩

/-- **The values of a derivation on algebraically independent elements are arbitrary.** -/
theorem exists_derivation_of_independent {K E : Type*} [Field K] [CharZero K] [Field E]
    [Algebra K E] [Algebra.EssFiniteType K E] {n : ℕ} {Q : Fin n → E} (hQ : AlgebraicIndependent K Q) (v : Fin n → E) :
    ∃ D : Derivation ℤ E E, (∀ c : K, D (algebraMap K E c) = 0) ∧ ∀ i, D (Q i) = v i := by
  let A := MvPolynomial (Fin n) K
  let k := FractionRing A
  have hinj : Function.Injective (aeval Q : A →ₐ[K] E) := hQ
  let ι : k →+* E := IsFractionRing.lift (A := A) (K := k) (g := (aeval Q : A →ₐ[K] E).toRingHom) hinj
  algebraize [ι]
  have hι : ∀ a : A, algebraMap k E (algebraMap A k a) = aeval Q a := fun a =>
    IsFractionRing.lift_algebraMap (A := A) (K := k) hinj a
  let h₀ : A →+* TrivSqZeroExt E E := (aeval (R := K) fun i =>
    (TrivSqZeroExt.inl (Q i) + TrivSqZeroExt.inr (v i) : TrivSqZeroExt E E)).toRingHom
  have h₀f : ∀ a, (h₀ a).fst = aeval Q a := by
    intro a
    have h1 : (TrivSqZeroExt.fstHom K E E).comp (aeval (R := K) fun i =>
        (TrivSqZeroExt.inl (Q i) + TrivSqZeroExt.inr (v i) : TrivSqZeroExt E E)) = aeval Q := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      simp
    exact DFunLike.congr_fun h1 a
  have hu : ∀ y : nonZeroDivisors A, IsUnit (h₀ y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, h₀f, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.coe_ne_zero y)
  let h : k →+* TrivSqZeroExt E E := IsLocalization.lift (S := k) hu
  have hA : ∀ a, h (algebraMap A k a) = h₀ a := IsLocalization.lift_eq hu
  have hf : ∀ a, (h a).fst = algebraMap k E a := by
    have h1 : ((TrivSqZeroExt.fstHom ℤ E E).toRingHom.comp h) = algebraMap k E := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => ?_)
      change (h (algebraMap A k a)).fst = algebraMap k E (algebraMap A k a)
      rw [hA, h₀f, hι]
    exact fun a => RingHom.congr_fun h1 a
  have : IsScalarTower K k E := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K A k, hι, algebraMap_eq, aeval_C]
  have : Algebra.EssFiniteType k E := Algebra.EssFiniteType.of_comp K k E
  obtain ⟨D, hD⟩ := exists_derivation_extension h hf
  refine ⟨D, fun c => ?_, fun i => ?_⟩
  · have h1 := hD (algebraMap A k (C c))
    rw [hι, hA] at h1
    change D (aeval Q (C c)) = (aeval (R := K) (fun i =>
      (TrivSqZeroExt.inl (Q i) + TrivSqZeroExt.inr (v i) : TrivSqZeroExt E E)) (C c)).snd at h1
    rw [aeval_C, aeval_C] at h1
    rw [h1]
    exact TrivSqZeroExt.snd_inl E _
  · have h1 := hD (algebraMap A k (X i))
    rw [hι, hA] at h1
    change D (aeval Q (X i)) = (aeval (R := K) (fun i =>
      (TrivSqZeroExt.inl (Q i) + TrivSqZeroExt.inr (v i) : TrivSqZeroExt E E)) (X i)).snd at h1
    rw [aeval_X, aeval_X] at h1
    rw [h1]
    simp

end GorensteinFourSI
