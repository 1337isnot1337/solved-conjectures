import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial J-sets: definitions

`IsJpNat` and `IsJSetNat` are the notions of Goswami, Luperi Baglini and Patra for sets of positive
integers. `IsJp` is Zhang's notion for a semigroup `S` inside a commutative ring `D`.
-/

namespace PolynomialJSets

open Polynomial

/-- The `J_p` condition in a subset `S` of a commutative ring `D`, for tests whose polynomials are
taken from `Cf` and vanish at zero: for all finite nonempty families `F` of sequences in `S` and `Q`
of such polynomials there are one `a ∈ S` and one nonempty finite `H` with
`a + P (∑ h ∈ H, f h) ∈ A` for all `P ∈ Q` and `f ∈ F`. -/
def IsJpWith {D : Type*} [CommRing D] (S : Set D) (Cf : Set D[X]) (A : Set D) : Prop :=
  ∀ (F : Finset (ℕ → D)) (Q : Finset D[X]), F.Nonempty → Q.Nonempty →
    (∀ f ∈ F, ∀ n, f n ∈ S) → (∀ P ∈ Q, P ∈ Cf ∧ P.eval 0 = 0) →
    ∃ a ∈ S, ∃ H : Finset ℕ, H.Nonempty ∧ ∀ P ∈ Q, ∀ f ∈ F, a + P.eval (∑ h ∈ H, f h) ∈ A

/-- Zhang's `J_p`-sets: all polynomials over `D` with zero constant term are allowed. -/
def IsJp {D : Type*} [CommRing D] (S A : Set D) : Prop := IsJpWith S Set.univ A

/-- The `J_p`-sets of Goswami, Luperi Baglini and Patra: sequences of positive integers and
polynomials with nonnegative integer coefficients and zero constant term. -/
def IsJpNat (A : Set ℕ) : Prop :=
  ∀ (F : Finset (ℕ → ℕ)) (Q : Finset ℕ[X]), F.Nonempty → Q.Nonempty →
    (∀ f ∈ F, ∀ n, 0 < f n) → (∀ P ∈ Q, P.eval 0 = 0) →
    ∃ a, 0 < a ∧ ∃ H : Finset ℕ, H.Nonempty ∧ ∀ P ∈ Q, ∀ f ∈ F, a + P.eval (∑ h ∈ H, f h) ∈ A

/-- The J-sets of positive integers. -/
def IsJSetNat (A : Set ℕ) : Prop :=
  ∀ F : Finset (ℕ → ℕ), F.Nonempty → (∀ f ∈ F, ∀ n, 0 < f n) →
    ∃ a, 0 < a ∧ ∃ H : Finset ℕ, H.Nonempty ∧ ∀ f ∈ F, a + ∑ h ∈ H, f h ∈ A

/-- The positive integers as a subset of `ℤ`. -/
def posInts : Set ℤ := {z | 0 < z}

/-- The integer polynomials with nonnegative coefficients. -/
def nonnegPoly : Set ℤ[X] := {P | ∀ n, 0 ≤ P.coeff n}

theorem IsJpWith.mono_poly {D : Type*} [CommRing D] {S : Set D} {Cf Cf' : Set D[X]} {A : Set D}
    (h : Cf ⊆ Cf') (hA : IsJpWith S Cf' A) : IsJpWith S Cf A :=
  fun F Q h1 h2 h3 h4 => hA F Q h1 h2 h3 fun P hP => ⟨h (h4 P hP).1, (h4 P hP).2⟩

theorem IsJpWith.mono {D : Type*} [CommRing D] {S : Set D} {Cf : Set D[X]} {A A' : Set D}
    (h : A ⊆ A') (hA : IsJpWith S Cf A) : IsJpWith S Cf A' := by
  intro F Q h1 h2 h3 h4
  obtain ⟨a, ha, H, hH, h5⟩ := hA F Q h1 h2 h3 h4
  exact ⟨a, ha, H, hH, fun P hP f hf => h (h5 P hP f hf)⟩

/-- The two descriptions of the nonnegative-coefficient convention agree. -/
theorem isJpNat_iff (A : Set ℕ) :
    IsJpNat A ↔ IsJpWith posInts nonnegPoly ((fun n : ℕ => (n : ℤ)) '' A) := by
  classical
  constructor
  · intro hA F Q hF hQ hFS hQP
    obtain ⟨a, ha, H, hH, h⟩ := hA (F.image fun f n => (f n).toNat)
      (Q.image fun P => P.sum fun n c => monomial n c.toNat) (hF.image _) (hQ.image _)
      (by
        intro f hf n
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
        have : 0 < g n := hFS g hg n
        simp only; omega)
      (by
        intro P hP
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hP
        have h0 := (hQP R hR).2
        rw [← coeff_zero_eq_eval_zero] at h0 ⊢
        rw [Polynomial.sum, finsetSum_coeff]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [coeff_monomial]
        split_ifs with h1
        · rw [h1, h0]; rfl
        · rfl)
    refine ⟨a, by simpa [posInts] using ha, H, hH, fun P hP f hf => ?_⟩
    refine ⟨_, h _ (Finset.mem_image_of_mem _ hP) _ (Finset.mem_image_of_mem _ hf), ?_⟩
    have e1 : ((∑ h ∈ H, (f h).toNat : ℕ) : ℤ) = ∑ h ∈ H, f h := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have : 0 < f n := hFS f hf n
      omega
    have e2 : (P.sum fun n c => monomial n c.toNat).map (Nat.castRingHom ℤ) = P := by
      conv_rhs => rw [P.as_sum_support]
      rw [Polynomial.sum, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Polynomial.map_monomial]
      congr 1
      have := (hQP P hP).1 n
      simp only [eq_natCast]; omega
    simp only
    have e3 : ∀ (R : ℕ[X]) (s : ℕ),
        ((R.eval s : ℕ) : ℤ) = (R.map (Nat.castRingHom ℤ)).eval (s : ℤ) := by
      intro R s; rw [eval_natCast_map]; simp
    rw [Nat.cast_add, e3, e2, e1]
  · intro hA F Q hF hQ hFS hQP
    obtain ⟨a, ha, H, hH, h⟩ := hA (F.image fun f n => (f n : ℤ))
      (Q.image fun P => P.map (Nat.castRingHom ℤ)) (hF.image _) (hQ.image _)
      (by
        intro f hf n
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
        have := hFS g hg n
        simpa [posInts] using this)
      (by
        intro P hP
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hP
        refine ⟨fun n => by simp, ?_⟩
        have h0 := hQP R hR
        rw [← coeff_zero_eq_eval_zero] at h0 ⊢
        simp [h0])
    have ha' : 0 < a := ha
    refine ⟨a.toNat, by omega, H, hH, fun P hP f hf => ?_⟩
    obtain ⟨n, hn, h1⟩ := h _ (Finset.mem_image_of_mem _ hP) _ (Finset.mem_image_of_mem _ hf)
    simp only at h1
    rw [← Nat.cast_sum, eval_natCast_map] at h1
    simp only [eq_natCast, Nat.cast_id] at h1
    have : a.toNat + P.eval (∑ h ∈ H, f h) = n := by omega
    rwa [this]

end PolynomialJSets
