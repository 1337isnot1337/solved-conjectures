import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Hilbert series of weighted homogeneous ideals

For a homogeneous ideal `A` of a polynomial ring with positive weights, `hs x A` is the power
series whose coefficients are the dimensions of the graded pieces of `A`.
-/

namespace BbkNonnegativeNumerators

open MvPolynomial Module

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {σ : Type} (x : σ → ℕ)

/-- An ideal is homogeneous if it contains the weighted components of its elements. -/
def Hom (A : Ideal (MvPolynomial σ ℚ)) : Prop :=
  ∀ f ∈ A, ∀ d, weightedHomogeneousComponent x d f ∈ A

theorem hom_iff {A : Ideal (MvPolynomial σ ℚ)} :
    Hom x A ↔ A.IsHomogeneous (weightedHomogeneousSubmodule ℚ x) := by
  have h : ∀ f d, ((DirectSum.decompose (weightedHomogeneousSubmodule ℚ x) f d :
      weightedHomogeneousSubmodule ℚ x d) : MvPolynomial σ ℚ) =
        weightedHomogeneousComponent x d f :=
    fun f d => weightedDecomposition.decompose'_apply ℚ x f d
  constructor
  · intro H d f hf
    rw [h]
    exact H f hf d
  · intro H f hf d
    rw [← h]
    exact H d hf

variable {x}

theorem component_mul {z : MvPolynomial σ ℚ} {M : ℕ} (hz : IsWeightedHomogeneous x z M)
    (f : MvPolynomial σ ℚ) (d : ℕ) :
    weightedHomogeneousComponent x d (z * f) =
      if M ≤ d then z * weightedHomogeneousComponent x (d - M) f else 0 := by
  have h : ∀ f d, ((DirectSum.decompose (weightedHomogeneousSubmodule ℚ x) f d :
      weightedHomogeneousSubmodule ℚ x d) : MvPolynomial σ ℚ) =
        weightedHomogeneousComponent x d f :=
    fun f d => weightedDecomposition.decompose'_apply ℚ x f d
  rw [← h, ← h]
  exact DirectSum.coe_decompose_mul_of_left_mem (weightedHomogeneousSubmodule ℚ x) d hz

theorem hom_top : Hom x ⊤ := fun _ _ _ => trivial

theorem hom_bot : Hom x ⊥ := fun f hf d => by
  rw [Ideal.mem_bot.1 hf, map_zero]
  exact Ideal.zero_mem _

/-- `B + zA`. -/
noncomputable def cone (B : Ideal (MvPolynomial σ ℚ)) (z : MvPolynomial σ ℚ) (A : Ideal (MvPolynomial σ ℚ)) :
    Ideal (MvPolynomial σ ℚ) :=
  B ⊔ Ideal.span {z} * A

theorem mem_cone {B A : Ideal (MvPolynomial σ ℚ)} {z f : MvPolynomial σ ℚ} :
    f ∈ cone B z A ↔ ∃ b ∈ B, ∃ g ∈ A, f = b + z * g := by
  rw [cone, Submodule.mem_sup]
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    obtain ⟨g, hg, rfl⟩ := Ideal.mem_span_singleton_mul.1 hc
    exact ⟨b, hb, g, hg, rfl⟩
  · rintro ⟨b, hb, g, hg, rfl⟩
    exact ⟨b, hb, _, Ideal.mem_span_singleton_mul.2 ⟨g, hg, rfl⟩, rfl⟩

theorem hom_cone {B A : Ideal (MvPolynomial σ ℚ)} {z : MvPolynomial σ ℚ} {M : ℕ}
    (hz : IsWeightedHomogeneous x z M) (hB : Hom x B) (hA : Hom x A) : Hom x (cone B z A) := by
  intro f hf d
  obtain ⟨b, hb, g, hg, rfl⟩ := mem_cone.1 hf
  rw [map_add, component_mul hz]
  split_ifs
  · exact mem_cone.2 ⟨_, hB b hb d, _, hA g hg _, rfl⟩
  · exact mem_cone.2 ⟨_, hB b hb d, 0, Ideal.zero_mem _, by simp⟩

variable (x)

/-- The graded piece of degree `d` of an ideal. -/
noncomputable def gr (A : Ideal (MvPolynomial σ ℚ)) (d : ℕ) : Submodule ℚ (MvPolynomial σ ℚ) :=
  A.restrictScalars ℚ ⊓ weightedHomogeneousSubmodule ℚ x d

/-- The Hilbert series of an ideal. -/
noncomputable def hs (A : Ideal (MvPolynomial σ ℚ)) : PowerSeries ℤ :=
  PowerSeries.mk fun d => (finrank ℚ (gr x A d) : ℤ)

variable {x}

theorem finite_gr [Finite σ] (hx : ∀ i, x i ≠ 0) (A : Ideal (MvPolynomial σ ℚ)) (d : ℕ) :
    FiniteDimensional ℚ (gr x A d) := by
  have : FiniteDimensional ℚ (weightedHomogeneousSubmodule ℚ x d) :=
    Module.Finite.iff_fg.2 (weightedHomogeneousSubmodule_fg ℚ x hx d)
  exact Submodule.finiteDimensional_of_le inf_le_right

theorem gr_mono {A B : Ideal (MvPolynomial σ ℚ)} (h : B ≤ A) (d : ℕ) : gr x B d ≤ gr x A d :=
  fun _ hf => ⟨h hf.1, hf.2⟩

/-- If `z` is injective on `A ⧸ B`, the Hilbert series of `A ⧸ (B + zA)` is `1 - q ^ M` times that
of `A ⧸ B`. -/
theorem hs_cone [Finite σ] (hx : ∀ i, x i ≠ 0) {B A : Ideal (MvPolynomial σ ℚ)}
    {z : MvPolynomial σ ℚ} {M : ℕ} (hz : IsWeightedHomogeneous x z M) (hB : Hom x B)
    (hA : Hom x A) (hBA : B ≤ A) (hinj : ∀ f ∈ A, z * f ∈ B → f ∈ B) :
    hs x A - hs x (cone B z A) = (1 - PowerSeries.X ^ M) * (hs x A - hs x B) := by
  have key : hs x (cone B z A) - hs x B = PowerSeries.X ^ M * (hs x A - hs x B) := by
    ext d
    rw [PowerSeries.coeff_X_pow_mul', map_sub]
    simp only [hs, PowerSeries.coeff_mk, map_sub]
    split_ifs with hd
    · have := finite_gr hx A (d - M)
      have := finite_gr hx (cone B z A) d
      have := finite_gr hx B d
      let T : gr x A (d - M) →ₗ[ℚ] gr x (cone B z A) d :=
        ((LinearMap.mulLeft ℚ z).comp (gr x A (d - M)).subtype).codRestrict _ fun f =>
          ⟨mem_cone.2 ⟨0, Ideal.zero_mem _, f, f.2.1, by simp⟩, by
            have := hz.mul f.2.2
            rwa [Nat.add_sub_cancel' hd] at this⟩
      let S : Submodule ℚ (gr x (cone B z A) d) :=
        (gr x B d).comap (gr x (cone B z A) d).subtype
      have hSr : finrank ℚ S = finrank ℚ (gr x B d) :=
        (Submodule.comapSubtypeEquivOfLe (gr_mono (le_sup_left : B ≤ cone B z A) d)).finrank_eq
      let φ := S.mkQ.comp T
      have hker : LinearMap.ker φ = (gr x B (d - M)).comap (gr x A (d - M)).subtype := by
        ext f
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_comap]
        exact ⟨fun h => ⟨hinj f f.2.1 h.1, f.2.2⟩,
          fun h => ⟨Ideal.mul_mem_left _ _ h.1, (T f).2.2⟩⟩
      have hkr : finrank ℚ (LinearMap.ker φ) = finrank ℚ (gr x B (d - M)) := by
        rw [hker]
        exact (Submodule.comapSubtypeEquivOfLe (gr_mono hBA _)).finrank_eq
      have hsurj : LinearMap.range φ = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro c
        obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ c
        obtain ⟨b, hb, g, hg, h⟩ := mem_cone.1 hc.1
        have h2 : c = weightedHomogeneousComponent x d b +
            z * weightedHomogeneousComponent x (d - M) g := by
          have := (weightedHomogeneousComponent_eq_self (hc.2 : IsWeightedHomogeneous x c d)).symm
          rw [this]
          conv_lhs => rw [h, map_add, component_mul hz, ite_eq_left hd]
        refine ⟨⟨weightedHomogeneousComponent x (d - M) g, hA g hg _,
          weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩, ?_⟩
        rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        have h3 : z * weightedHomogeneousComponent x (d - M) g - c =
            -weightedHomogeneousComponent x d b := by rw [h2]; ring
        change z * weightedHomogeneousComponent x (d - M) g - c ∈ gr x B d
        rw [h3]
        exact neg_mem ⟨hB b hb d, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      rw [hsurj, finrank_top, hkr] at h1
      have h2 := Submodule.finrank_quotient_add_finrank S
      rw [hSr] at h2
      omega
    · have : gr x (cone B z A) d = gr x B d := by
        refine le_antisymm (fun c hc => ⟨?_, hc.2⟩) (gr_mono le_sup_left d)
        obtain ⟨b, hb, g, hg, h⟩ := mem_cone.1 hc.1
        have := (weightedHomogeneousComponent_eq_self (hc.2 : IsWeightedHomogeneous x c d)).symm
        rw [this, h, map_add, component_mul hz, ite_eq_right hd, add_zero]
        exact hB b hb d
      rw [this, sub_self]
  linear_combination -key

end BbkNonnegativeNumerators
